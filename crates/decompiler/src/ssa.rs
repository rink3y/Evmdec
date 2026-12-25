use crate::emit::{hashed_slot, MappingLayout, SlotSpace};
use crate::expr::{self, ExprId, Node};
use crate::lift::{self, Lifted, Stmt, Term};
use crate::opcode as op;
use crate::u256::U256;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    Key(ExprId),
    Index(ExprId),
    Offset(u64),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SlotPath {
    pub root: U256,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ShapeStep {
    Key,
    Index,
    Offset(u64),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Shape {
    pub root: U256,
    pub steps: Vec<ShapeStep>,
    pub space: SlotSpace,
}

impl SlotPath {
    pub fn shape(&self, space: SlotSpace) -> Shape {
        Shape {
            root: self.root,
            steps: self
                .steps
                .iter()
                .map(|s| match s {
                    Step::Key(_) => ShapeStep::Key,
                    Step::Index(_) => ShapeStep::Index,
                    Step::Offset(o) => ShapeStep::Offset(*o),
                })
                .collect(),
            space,
        }
    }
}

fn key_and_slot(words: &[ExprId], layout: MappingLayout) -> (ExprId, ExprId) {
    match layout {
        MappingLayout::Vyper => (words[1], words[0]),
        MappingLayout::Solidity => (words[0], words[1]),
    }
}

const MAX_PATH_DEPTH: u32 = 8;

pub fn slot_path(key: ExprId, layout: MappingLayout) -> Option<SlotPath> {
    slot_path_at(key, layout, 0)
}

fn precomputed_element(c: U256) -> Option<Option<(U256, u64)>> {
    match hashed_slot(c) {
        Some((root, k)) if k >= 0 => Some(Some((root, k as u64))),
        Some(_) => None,
        None => Some(None),
    }
}

fn slot_path_at(key: ExprId, layout: MappingLayout, depth: u32) -> Option<SlotPath> {
    if depth > MAX_PATH_DEPTH {
        return None;
    }
    if let Some(c) = expr::as_const(key) {
        return Some(match precomputed_element(c)? {
            Some((root, k)) => SlotPath {
                root,
                steps: vec![Step::Index(expr::konst_u64(k))],
            },
            None => SlotPath {
                root: c,
                steps: Vec::new(),
            },
        });
    }
    match expr::node(key) {
        Node::Keccak(words, 0) if words.len() == 2 => {
            let (k, slot) = key_and_slot(&words, layout);
            let mut p = slot_path_at(slot, layout, depth + 1)?;
            p.steps.push(Step::Key(k));
            Some(p)
        }
        Node::Keccak(words, 0) if words.len() == 1 => {
            let mut p = slot_path_at(words[0], layout, depth + 1)?;
            p.steps.push(Step::Index(expr::konst(U256::ZERO)));
            Some(p)
        }
        Node::Op(op::ADD, v) => {
            let valid_const_index = |e: ExprId| !expr::as_const(e).is_some_and(|c| !c.fits_u64());
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if !valid_const_index(b) {
                    continue;
                }
                if let Node::Keccak(w, 0) = expr::node(a) {
                    if w.len() == 1 {
                        if let Some(mut p) = slot_path_at(w[0], layout, depth + 1) {
                            p.steps.push(Step::Index(b));
                            return Some(p);
                        }
                    }
                }
                if let Some(Some((root, k))) = expr::as_const(a).and_then(precomputed_element) {
                    let idx = if k == 0 {
                        b
                    } else {
                        expr::op2(op::ADD, b, expr::konst_u64(k))
                    };
                    return Some(SlotPath {
                        root,
                        steps: vec![Step::Index(idx)],
                    });
                }
            }
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some(c) = expr::as_const(b) {
                    if c.fits_u64() && c.low_u64() < 1 << 16 {
                        if let Some(mut p) = slot_path_at(a, layout, depth + 1) {
                            if !p.steps.is_empty() {
                                let off = c.low_u64();
                                if off > 0 {
                                    match p.steps.last_mut() {
                                        Some(Step::Offset(prev)) => {
                                            let sum = prev.checked_add(off)?;
                                            if sum >= 1 << 16 {
                                                return None;
                                            }
                                            *prev = sum;
                                        }
                                        _ => p.steps.push(Step::Offset(off)),
                                    }
                                }
                                return Some(p);
                            }
                        }
                    }
                }
            }
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if expr::is_const(b) {
                    continue;
                }
                if let Some(mut p) = slot_path_at(a, layout, depth + 1) {
                    if !p.steps.is_empty() && slot_path_at(b, layout, depth + 1).is_none() {
                        match p.steps.last_mut() {
                            Some(Step::Index(prev)) => {
                                *prev = expr::op2(op::ADD, *prev, b);
                            }
                            _ => p.steps.push(Step::Index(b)),
                        }
                        return Some(p);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldRef {
    pub key: ExprId,
    pub bit_offset: u32,
    pub bits: u32,
    pub signed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldWrite {
    pub bit_offset: u32,
    pub bits: u32,
    pub value: ExprId,
}

fn shifted_slot(e: ExprId) -> Option<(ExprId, u32)> {
    match expr::node(e) {
        Node::SLoad(k, false, _) => Some((k, 0)),
        Node::Op(op::SHR, w) => {
            let s = expr::as_const(w[0])?;
            let Node::SLoad(k, false, _) = expr::node(w[1]) else {
                return None;
            };
            (s.fits_u64() && s.low_u64().is_multiple_of(8) && s.low_u64() < 256)
                .then(|| (k, s.low_u64() as u32))
        }
        Node::Op(op::DIV, w) => {
            let d = expr::as_const(w[1])?;
            let Node::SLoad(k, false, _) = expr::node(w[0]) else {
                return None;
            };
            (d.is_power_of_two() && d.trailing_zeros().is_multiple_of(8) && d.trailing_zeros() > 0)
                .then(|| (k, d.trailing_zeros()))
        }
        _ => None,
    }
}

pub fn field_read(e: ExprId) -> Option<FieldRef> {
    let field = |key, bit_offset, bits, signed| FieldRef {
        key,
        bit_offset,
        bits,
        signed,
    };
    match expr::node(e) {
        Node::Op(op::AND, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(x, m)| {
            let m = expr::as_const(m)?;
            if !m.is_low_mask() {
                return None;
            }
            let (k, s) = shifted_slot(x)?;
            (s + m.bits() <= 256 && (s > 0 || m.bits() < 256)).then(|| field(k, s, m.bits(), false))
        }),
        Node::Op(op::SIGNEXTEND, v) => {
            let nb = expr::as_const(v[0])?;
            if !nb.fits_u64() || nb.low_u64() >= 31 {
                return None;
            }
            let bits = 8 * (nb.low_u64() as u32 + 1);
            let (k, s) = shifted_slot(v[1]).or_else(|| {
                let Node::Op(op::AND, w) = expr::node(v[1]) else {
                    return None;
                };
                [(w[0], w[1]), (w[1], w[0])].into_iter().find_map(|(x, m)| {
                    let m = expr::as_const(m)?;
                    (m.is_low_mask() && m.bits() >= bits).then(|| shifted_slot(x))?
                })
            })?;
            (s + bits <= 256).then(|| field(k, s, bits, true))
        }
        Node::Op(op::SHR, _) | Node::Op(op::DIV, _) => {
            let (k, s) = shifted_slot(e)?;
            (s > 0).then(|| field(k, s, 256 - s, false))
        }
        _ => None,
    }
}

fn shifted_then_masked(e: ExprId) -> Option<FieldWrite> {
    let Node::Op(op::AND, w) = expr::node(e) else {
        return None;
    };
    [(w[0], w[1]), (w[1], w[0])].into_iter().find_map(|(m, x)| {
        let m = expr::as_const(m)?;
        let shift = m.trailing_zeros();
        let Node::Op(op::SHL, v) = expr::node(x) else {
            return None;
        };
        let moved = expr::as_const(v[0]).filter(|s| s.fits_u64())?.low_u64();
        (shift > 0 && shift < 256 && moved == u64::from(shift) && (m >> shift).is_low_mask()).then(
            || FieldWrite {
                bit_offset: shift,
                bits: m.count_ones(),
                value: v[1],
            },
        )
    })
}

pub fn field_writes(key: ExprId, val: ExprId) -> Vec<FieldWrite> {
    if let Some(w) = field_write(key, val) {
        return vec![w];
    }
    let mut leaves = Vec::new();
    let mut pending = vec![val];
    while let Some(e) = pending.pop() {
        match expr::node(e) {
            Node::Op(op::OR, v) if leaves.len() + pending.len() < 16 => pending.extend(v),
            _ => leaves.push(e),
        }
    }
    let kept = |e: ExprId| match expr::node(e) {
        Node::Op(op::AND, w) => [(w[0], w[1]), (w[1], w[0])].into_iter().find_map(|(a, b)| {
            matches!(expr::node(a), Node::SLoad(k, false, _) if k == key)
                .then(|| expr::as_const(b))
                .flatten()
        }),
        _ => None,
    };
    let mut keep_iter = leaves.iter().filter_map(|e| kept(*e));
    let Some(keep) = keep_iter.next() else {
        return Vec::new();
    };
    if keep_iter.next().is_some() {
        return Vec::new();
    }
    let cleared = !keep;
    if cleared.is_zero() || keep.is_zero() {
        return Vec::new();
    }
    let run_at = |shift: u32| (!(cleared >> shift)).trailing_zeros();
    let low_masked = |e: ExprId| match expr::node(e) {
        Node::Op(op::AND, w) => [(w[0], w[1]), (w[1], w[0])].into_iter().find_map(|(m, x)| {
            expr::as_const(m)
                .filter(|m| m.is_low_mask())
                .map(|m| (m.bits(), x))
        }),
        _ => None,
    };
    let non_low_mask_spills = |e: ExprId, shift: u32| match expr::node(e) {
        Node::Op(op::AND, w) => [(w[0], w[1]), (w[1], w[0])]
            .into_iter()
            .any(|(m, _)| expr::as_const(m).is_some_and(|m| !((m << shift) & !cleared).is_zero())),
        _ => false,
    };
    let mut out = Vec::new();
    let mut covered = U256::ZERO;
    for leaf in leaves.into_iter().filter(|e| kept(*e).is_none()) {
        let found = shifted_then_masked(leaf).or_else(|| {
            if let Some(c) = expr::as_const(leaf) {
                if c.is_zero() || !(c & !cleared).is_zero() {
                    return None;
                }
                let shift = (c.trailing_zeros() / 8) * 8;
                let bits = run_at(shift);
                let shifted = c >> shift;
                return (bits > 0 && bits < 256 && (shifted & !expr::mask_bits(bits)).is_zero())
                    .then(|| FieldWrite {
                        bit_offset: shift,
                        bits,
                        value: expr::konst(shifted),
                    });
            }
            match expr::node(leaf) {
                Node::Op(op::SHL, v) => {
                    let shift = expr::as_const(v[0]).filter(|s| s.fits_u64())?.low_u64();
                    let shift = u32::try_from(shift).ok().filter(|s| *s < 256)?;
                    let (bits, value) = match low_masked(v[1]) {
                        Some((mbits, x)) => (mbits, x),
                        None if non_low_mask_spills(v[1], shift) => return None,
                        None => (run_at(shift), v[1]),
                    };
                    Some(FieldWrite {
                        bit_offset: shift,
                        bits,
                        value,
                    })
                }
                _ => {
                    let (bits, value) = match low_masked(leaf) {
                        Some((mbits, x)) => (mbits, x),
                        None if non_low_mask_spills(leaf, 0) => return None,
                        None => (run_at(0), leaf),
                    };
                    Some(FieldWrite {
                        bit_offset: 0,
                        bits,
                        value,
                    })
                }
            }
        });
        let Some(mut w) = found else {
            return Vec::new();
        };
        if w.bits == 0
            || w.bits >= 256
            || w.bit_offset + w.bits > 256
            || run_at(w.bit_offset) < w.bits
        {
            return Vec::new();
        }
        let mut written = expr::mask_bits(w.bits) << w.bit_offset;
        if !(written & !cleared).is_zero() || !(covered & written).is_zero() {
            return Vec::new();
        }
        // A 1-bit boolean written at a byte-aligned offset whose containing byte is cleared
        // writes the full byte with its upper 7 bits zeroed.
        if w.bits == 1 && w.bit_offset.is_multiple_of(8) {
            let byte = expr::mask_bits(8) << w.bit_offset;
            if (byte & !cleared).is_zero() && (covered & byte).is_zero() {
                w.bits = 8;
                w.value = expr::op2(op::AND, w.value, expr::konst(U256::ONE));
                written = byte;
            }
        }
        covered = covered | written;
        out.push(w);
    }
    if covered != cleared {
        return Vec::new();
    }
    out
}

pub fn field_write(key: ExprId, val: ExprId) -> Option<FieldWrite> {
    if let Node::Op(op::AND, w) = expr::node(val) {
        for (a, b) in [(w[0], w[1]), (w[1], w[0])] {
            let (Node::SLoad(k, false, _), Some(keep)) = (expr::node(a), expr::as_const(b)) else {
                continue;
            };
            let field = !keep;
            let shift = field.trailing_zeros();
            if k == key && !field.is_zero() && !keep.is_zero() && (field >> shift).is_low_mask() {
                return Some(FieldWrite {
                    bit_offset: shift,
                    bits: (field >> shift).bits(),
                    value: expr::konst(U256::ZERO),
                });
            }
        }
        return None;
    }
    let Node::Op(op::OR, v) = expr::node(val) else {
        return None;
    };
    let cleared_mask = |e: ExprId| -> Option<U256> {
        let Node::Op(op::AND, w) = expr::node(e) else {
            return None;
        };
        for (a, b) in [(w[0], w[1]), (w[1], w[0])] {
            if let (Node::SLoad(k, false, _), Some(m)) = (expr::node(a), expr::as_const(b)) {
                if k == key {
                    return Some(!m);
                }
            }
        }
        None
    };
    for (old, new) in [(v[0], v[1]), (v[1], v[0])] {
        let Some(mask) = cleared_mask(old) else {
            continue;
        };
        let cleared = mask.count_ones();
        if cleared == 0 || cleared >= 256 {
            continue;
        }
        let at = mask.trailing_zeros();
        if !(mask >> at).is_low_mask() {
            continue;
        }
        if let Some(w) = shifted_then_masked(new) {
            let written = expr::mask_bits(w.bits) << w.bit_offset;
            if w.bit_offset == at && w.bits <= cleared && (written & !mask).is_zero() {
                let value = if w.bits == cleared {
                    w.value
                } else {
                    expr::op2(op::AND, w.value, expr::konst(expr::mask_bits(w.bits)))
                };
                return Some(FieldWrite {
                    bit_offset: at,
                    bits: cleared,
                    value,
                });
            }
            continue;
        }
        /* The bits the mask clears say which field is written. A constant put there is
        already in place, so it is the field's value once moved down. */
        if let Some(c) = expr::as_const(new) {
            let whole = (c & !mask).is_zero();
            return whole.then(|| FieldWrite {
                bit_offset: at,
                bits: cleared,
                value: expr::konst(c >> at),
            });
        }
        let (shift, inner) = match expr::node(new) {
            Node::Op(op::SHL, w) => match expr::as_const(w[0]) {
                Some(s) if s.fits_u64() && s.low_u64() < 256 => (s.low_u64() as u32, w[1]),
                _ => continue,
            },
            Node::Op(op::MUL, w) => match (expr::as_const(w[0]), expr::as_const(w[1])) {
                (Some(c), _) if c.is_power_of_two() && c.trailing_zeros() > 0 => {
                    (c.trailing_zeros(), w[1])
                }
                (_, Some(c)) if c.is_power_of_two() && c.trailing_zeros() > 0 => {
                    (c.trailing_zeros(), w[0])
                }
                _ => (0, new),
            },
            _ => (0, new),
        };
        if shift != at || shift + cleared > 256 {
            continue;
        }
        let value = match expr::node(inner) {
            Node::Op(op::AND, w) => match (expr::as_const(w[0]), expr::as_const(w[1])) {
                (_, Some(m)) if m.is_low_mask() => {
                    if m.bits() > cleared {
                        continue;
                    }
                    if m.bits() == cleared {
                        w[0]
                    } else {
                        inner
                    }
                }
                (Some(m), _) if m.is_low_mask() => {
                    if m.bits() > cleared {
                        continue;
                    }
                    if m.bits() == cleared {
                        w[1]
                    } else {
                        inner
                    }
                }
                (_, Some(m)) | (Some(m), _) => {
                    if !((m << shift) & !mask).is_zero() {
                        continue;
                    }
                    inner
                }
                _ => inner,
            },
            _ => inner,
        };
        return Some(FieldWrite {
            bit_offset: at,
            bits: cleared,
            value,
        });
    }
    None
}

pub fn phi_defs(l: &Lifted) -> HashMap<ExprId, Vec<ExprId>> {
    let mut defs: HashMap<ExprId, Vec<ExprId>> = HashMap::new();
    for assigns in l.edge_assigns.values() {
        for (var, val) in assigns {
            defs.entry(*var).or_default().push(*val);
        }
    }
    for nd in &l.nodes {
        for s in &nd.stmts {
            if let Stmt::Assign { var, value } = s {
                defs.entry(*var).or_default().push(*value);
            }
        }
    }
    defs
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallSite {
    pub callee: usize,
    pub seq: u32,
    pub args: Vec<(u32, ExprId)>,
    pub results: Vec<(u16, ExprId)>,
}

pub fn call_sites(l: &Lifted, arity: impl Fn(usize) -> Option<usize>) -> Vec<CallSite> {
    let mut out = Vec::new();
    for nd in &l.nodes {
        for s in &nd.stmts {
            let Stmt::Internal {
                seq,
                callee,
                args,
                results,
                ..
            } = s
            else {
                continue;
            };
            let Some(k) = arity(*callee) else { continue };
            out.push(CallSite {
                callee: *callee,
                seq: *seq,
                args: args
                    .iter()
                    .enumerate()
                    .filter(|_| args.len() == k)
                    .map(|(j, a)| (j as u32, *a))
                    .collect(),
                results: results
                    .iter()
                    .enumerate()
                    .map(|(j, r)| (j as u16, *r))
                    .collect(),
            });
        }
    }
    out
}

pub fn arity(l: &Lifted) -> usize {
    l.ret_slot.map_or(l.n_args, |k| k as usize)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    ret: Option<u32>,
    slots: Vec<u32>,
}

fn passed(count: usize, ret: Option<u32>) -> impl Iterator<Item = u32> {
    let total = match ret {
        Some(r) if r as usize <= count => count + 1,
        _ => count,
    };
    (0..total as u32).rev().filter(move |i| Some(*i) != ret)
}

fn slots_read(roots: impl IntoIterator<Item = ExprId>, out: &mut BTreeSet<u32>) {
    let mut pending: Vec<ExprId> = roots.into_iter().collect();
    let mut seen = HashSet::new();
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        if let Node::Arg(i) = expr::node(e) {
            out.insert(i);
        }
        pending.extend(expr::children(e));
    }
}

pub fn frames<'a>(units: impl IntoIterator<Item = (usize, &'a Lifted)>) -> HashMap<usize, Frame> {
    struct Reads {
        pc: usize,
        ret: u32,
        direct: BTreeSet<u32>,
        calls: Vec<(usize, Vec<BTreeSet<u32>>)>,
    }
    let mut frames: HashMap<usize, Frame> = HashMap::new();
    let mut reads: Vec<Reads> = Vec::new();
    for (pc, l) in units {
        frames.insert(
            pc,
            Frame {
                ret: l.ret_slot,
                slots: (0..arity(l) as u32).collect(),
            },
        );
        let Some(ret) = l.ret_slot else { continue };
        let mut direct = BTreeSet::new();
        let mut calls = Vec::new();
        for nd in &l.nodes {
            for s in &nd.stmts {
                match s {
                    Stmt::Internal { callee, args, .. } => calls.push((
                        *callee,
                        args.iter()
                            .map(|a| {
                                let mut slots = BTreeSet::new();
                                slots_read([*a], &mut slots);
                                slots
                            })
                            .collect(),
                    )),
                    _ => slots_read(lift::stmt_exprs(s), &mut direct),
                }
            }
            slots_read(lift::term_exprs(&nd.term), &mut direct);
        }
        slots_read(
            l.edge_assigns.values().flatten().map(|(_, val)| *val),
            &mut direct,
        );
        reads.push(Reads {
            pc,
            ret,
            direct,
            calls,
        });
    }
    loop {
        let mut grew = false;
        for r in &reads {
            let mut used = r.direct.clone();
            for (callee, args) in &r.calls {
                match frames.get(callee) {
                    Some(f) => {
                        for (slot, arg) in passed(args.len(), f.ret).zip(args) {
                            if f.slots.contains(&slot) {
                                used.extend(arg);
                            }
                        }
                    }
                    None => used.extend(args.iter().flatten()),
                }
            }
            let slots: Vec<u32> = (0..r.ret)
                .chain(used.into_iter().filter(|i| *i > r.ret))
                .collect();
            let frame = frames.get_mut(&r.pc).expect("every unit has a frame");
            if frame.slots != slots {
                frame.slots = slots;
                grew = true;
            }
        }
        if !grew {
            return frames;
        }
    }
}

pub fn align(l: &mut Lifted, frames: &HashMap<usize, Frame>, own: Option<&Frame>) {
    for nd in l.nodes.iter_mut() {
        for s in nd.stmts.iter_mut() {
            let Stmt::Internal { callee, args, .. } = s else {
                continue;
            };
            let Some(f) = frames.get(callee) else {
                continue;
            };
            let given: HashMap<u32, ExprId> = passed(args.len(), f.ret)
                .zip(args.iter().copied())
                .collect();
            *args = f
                .slots
                .iter()
                .rev()
                .map(|slot| match given.get(slot) {
                    Some(a) => *a,
                    None => expr::intern(Node::Unknown(expr::next_seq())),
                })
                .collect();
        }
    }
    let Some(own) = own else { return };
    let Some(ret) = own.ret else { return };
    let moved: HashMap<u32, u32> = own
        .slots
        .iter()
        .enumerate()
        .map(|(new, old)| (*old, new as u32))
        .chain([(ret, own.slots.len() as u32)])
        .collect();
    let memo = std::cell::RefCell::new(HashMap::new());
    /* A slot nothing reads still lies on the stack the nodes record. It keeps a number
    past every one given out here, or it would pass for a slot that was moved onto its
    old number. */
    let past = own.slots.len() as u32 + 1;
    let renumber = |e: ExprId| -> ExprId {
        expr::substitute(
            e,
            &|n| match n {
                Node::Arg(i) => Some(expr::arg(moved.get(i).copied().unwrap_or(past + *i))),
                _ => None,
            },
            &mut memo.borrow_mut(),
        )
    };
    let return_address = expr::arg(ret);
    for nd in l.nodes.iter_mut() {
        /* Old Vyper keeps the return address in memory. That store is the call itself
        and not something the helper does with a value it was given. */
        nd.stmts
            .retain(|s| !matches!(s, Stmt::MStore { val, .. } if *val == return_address));
        for s in nd.stmts.iter_mut() {
            *s = lift::map_stmt(s, &renumber);
        }
        nd.term = lift::map_term(&nd.term, &renumber);
        for e in nd.entry_stack.iter_mut().chain(nd.exit_stack.iter_mut()) {
            *e = renumber(*e);
        }
    }
    for assigns in l.edge_assigns.values_mut() {
        for (_, val) in assigns.iter_mut() {
            *val = renumber(*val);
        }
    }
    l.n_args = own.slots.len();
    l.ret_slot = Some(own.slots.len() as u32);
    l.frame = Some((own.slots.clone(), ret));
}

pub fn returns(l: &Lifted) -> Vec<&[ExprId]> {
    l.nodes
        .iter()
        .filter_map(|nd| match &nd.term {
            Term::InternalReturn(v) => Some(v.as_slice()),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn k(n: u64) -> ExprId {
        expr::konst_u64(n)
    }

    #[test]
    fn mapping_in_mapping_with_struct_member() {
        let key_j = expr::var(7);
        let key_k = expr::var(8);
        let inner = expr::intern(Node::Keccak(vec![key_j, k(5)], 0));
        let outer = expr::intern(Node::Keccak(vec![key_k, inner], 0));
        let member = expr::op2(op::ADD, outer, k(1));
        let p = slot_path(member, MappingLayout::Solidity).expect("path");
        assert_eq!(p.root, U256::from_u64(5));
        assert_eq!(
            p.steps,
            vec![Step::Key(key_j), Step::Key(key_k), Step::Offset(1)]
        );
        assert_eq!(
            p.shape(SlotSpace::Persistent).steps,
            vec![ShapeStep::Key, ShapeStep::Key, ShapeStep::Offset(1)]
        );
    }

    #[test]
    fn vyper_hashes_the_slot_first() {
        let key = expr::var(9);
        let e = expr::intern(Node::Keccak(vec![k(3), key], 0));
        let p = slot_path(e, MappingLayout::Vyper).expect("path");
        assert_eq!(p.root, U256::from_u64(3));
        assert_eq!(p.steps, vec![Step::Key(key)]);
        // Under Solidity layout, words[1] is the slot; a non-slot variable cannot be swapped with words[0].
        assert_eq!(slot_path(e, MappingLayout::Solidity), None);
    }

    #[test]
    fn solidity_small_key_does_not_swap_with_nested_or_large_slot() {
        let outer_key = expr::var(12);
        let inner = expr::intern(Node::Keccak(vec![outer_key, k(5)], 0));
        // m[outer_key][0] in Solidity: keccak256(0, keccak256(outer_key, 5))
        let nested = expr::intern(Node::Keccak(vec![k(0), inner], 0));
        let p = slot_path(nested, MappingLayout::Solidity).expect("nested path");
        assert_eq!(p.root, U256::from_u64(5));
        assert_eq!(p.steps, vec![Step::Key(outer_key), Step::Key(k(0))]);

        // ERC-7201 / large base slot with small constant key 1
        let big_slot = U256::from_u64(0x1234_5678);
        let namespaced = expr::intern(Node::Keccak(vec![k(1), expr::konst(big_slot)], 0));
        let p = slot_path(namespaced, MappingLayout::Solidity).expect("namespaced path");
        assert_eq!(p.root, big_slot);
        assert_eq!(p.steps, vec![Step::Key(k(1))]);
    }

    #[test]
    fn dynamic_array_element_and_precomputed_hash() {
        let i = expr::var(10);
        let data = expr::intern(Node::Keccak(vec![k(2)], 0));
        let e = expr::op2(op::ADD, data, i);
        let p = slot_path(e, MappingLayout::Solidity).expect("path");
        assert_eq!(p.root, U256::from_u64(2));
        assert_eq!(p.steps, vec![Step::Index(i)]);
        let h = U256::from_be_bytes(&crate::keccak::keccak256(&U256::from_u64(2).to_be_bytes()));
        let p = slot_path(
            expr::konst(h.wrapping_add(U256::from_u64(3))),
            MappingLayout::Solidity,
        )
        .expect("path");
        assert_eq!(p.root, U256::from_u64(2));
        assert_eq!(p.steps, vec![Step::Index(k(3))]);
        assert_eq!(
            slot_path(
                expr::konst(h.wrapping_sub(U256::from_u64(3))),
                MappingLayout::Solidity
            ),
            None
        );
    }

    #[test]
    fn slot_path_rejects_unsound_add_heuristics() {
        let x = expr::var(20);
        let y = expr::var(21);
        // x - 1, x + 0x10000, x + 1 must not invent a storage root
        assert_eq!(
            slot_path(
                expr::op2(op::ADD, x, expr::konst(U256::MAX)),
                MappingLayout::Solidity
            ),
            None
        );
        assert_eq!(
            slot_path(expr::op2(op::ADD, x, k(0x10000)), MappingLayout::Solidity),
            None
        );
        assert_eq!(
            slot_path(expr::op2(op::ADD, x, k(1)), MappingLayout::Solidity),
            None
        );
        // Negative constant offset from keccak slot must be rejected
        let map_slot = expr::intern(Node::Keccak(vec![x, k(5)], 0));
        assert_eq!(
            slot_path(
                expr::op2(op::ADD, map_slot, expr::konst(U256::MAX)),
                MappingLayout::Solidity
            ),
            None
        );
        let arr_base = expr::intern(Node::Keccak(vec![k(2)], 0));
        assert_eq!(
            slot_path(
                expr::op2(op::ADD, arr_base, expr::konst(U256::MAX)),
                MappingLayout::Solidity
            ),
            None
        );
        // Sum of two independent slot paths is ambiguous -> None
        let other_map = expr::intern(Node::Keccak(vec![y, k(6)], 0));
        assert_eq!(
            slot_path(
                expr::op2(op::ADD, map_slot, other_map),
                MappingLayout::Solidity
            ),
            None
        );
        // Valid: mapping => fixed array index
        let p = slot_path(expr::op2(op::ADD, map_slot, y), MappingLayout::Solidity).expect("path");
        assert_eq!(p.root, U256::from_u64(5));
        assert_eq!(p.steps, vec![Step::Key(x), Step::Index(y)]);
        // Valid: nested constant struct offsets coalesce
        let off1 = expr::op2(op::ADD, map_slot, k(1));
        let off3 = expr::op2(op::ADD, off1, k(2));
        let p = slot_path(off3, MappingLayout::Solidity).expect("coalesced offset");
        assert_eq!(p.steps, vec![Step::Key(x), Step::Offset(3)]);
        // Valid: (keccak(2) + x) + y merges into one Index step
        let sum_idx = expr::op2(op::ADD, expr::op2(op::ADD, arr_base, x), y);
        let p = slot_path(sum_idx, MappingLayout::Solidity).expect("merged index");
        assert_eq!(p.root, U256::from_u64(2));
        assert_eq!(p.steps, vec![Step::Index(expr::op2(op::ADD, x, y))]);
    }

    #[test]
    fn packed_field_read_and_write() {
        let slot = expr::intern(Node::SLoad(k(4), false, 0));
        let read = expr::op2(
            op::AND,
            expr::op2(op::SHR, k(160), slot),
            expr::konst(expr::mask_bits(32)),
        );
        assert_eq!(
            field_read(read),
            Some(FieldRef {
                key: k(4),
                bit_offset: 160,
                bits: 32,
                signed: false,
            })
        );
        let value = expr::var(11);
        let cleared = expr::op2(op::AND, slot, expr::konst(!(expr::mask_bits(32) << 160)));
        let placed = expr::op2(
            op::SHL,
            k(160),
            expr::op2(op::AND, value, expr::konst(expr::mask_bits(32))),
        );
        let written = expr::op2(op::OR, cleared, placed);
        assert_eq!(
            field_write(k(4), written),
            Some(FieldWrite {
                bit_offset: 160,
                bits: 32,
                value
            })
        );
    }

    #[test]
    fn field_read_preserves_signedness_on_signextend() {
        let slot = expr::intern(Node::SLoad(k(4), false, 0));
        let shifted = expr::op2(op::SHR, k(8), slot);
        let signed_read = expr::op2(op::SIGNEXTEND, k(0), shifted);
        assert_eq!(
            field_read(signed_read),
            Some(FieldRef {
                key: k(4),
                bit_offset: 8,
                bits: 8,
                signed: true,
            })
        );
        // SIGNEXTEND wrapping an AND mask wide enough to keep the sign bit
        let masked_16 = expr::op2(op::AND, slot, expr::konst(expr::mask_bits(16)));
        assert_eq!(
            field_read(expr::op2(op::SIGNEXTEND, k(1), masked_16)),
            Some(FieldRef {
                key: k(4),
                bit_offset: 0,
                bits: 16,
                signed: true,
            })
        );
        // Mask narrower than SIGNEXTEND width zeroes the sign bit -> not a signed 16-bit field read
        let masked_8 = expr::op2(op::AND, slot, expr::konst(expr::mask_bits(8)));
        assert_eq!(field_read(expr::op2(op::SIGNEXTEND, k(1), masked_8)), None);
    }

    #[test]
    fn field_write_checks_mask_bounds_and_exact_alignment() {
        let slot = expr::intern(Node::SLoad(k(4), false, 0));
        let val = expr::var(30);

        // shifted_then_masked writing outside the cleared mask must be rejected
        let cleared_8 = expr::op2(op::AND, slot, expr::konst(!(expr::mask_bits(8) << 8)));
        let stm_wrong_off = expr::op2(
            op::AND,
            expr::op2(op::SHL, k(16), val),
            expr::konst(expr::mask_bits(8) << 16),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_8, stm_wrong_off)),
            None
        );

        // shifted_then_masked wider than cleared mask must be rejected
        let stm_too_wide = expr::op2(
            op::AND,
            expr::op2(op::SHL, k(8), val),
            expr::konst(expr::mask_bits(16) << 8),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_8, stm_too_wide)),
            None
        );

        // shifted_then_masked matching cleared mask succeeds
        let stm_ok = expr::op2(
            op::AND,
            expr::op2(op::SHL, k(8), val),
            expr::konst(expr::mask_bits(8) << 8),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_8, stm_ok)),
            Some(FieldWrite {
                bit_offset: 8,
                bits: 8,
                value: val,
            })
        );

        // Misaligned SHL (cleared at bit 8, written at bit 16) must be rejected
        let shl_misaligned = expr::op2(
            op::SHL,
            k(16),
            expr::op2(op::AND, val, expr::konst(expr::mask_bits(8))),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_8, shl_misaligned)),
            None
        );

        // Cleared at bit 0, written at bit 8 must be rejected (shift != at)
        let cleared_0 = expr::op2(op::AND, slot, expr::konst(!expr::mask_bits(8)));
        let shl_at_8 = expr::op2(
            op::SHL,
            k(8),
            expr::op2(op::AND, val, expr::konst(expr::mask_bits(8))),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_0, shl_at_8)),
            None
        );

        // Inner mask wider than cleared mask must be rejected
        let too_wide = expr::op2(
            op::SHL,
            k(8),
            expr::op2(op::AND, val, expr::konst(expr::mask_bits(16))),
        );
        assert_eq!(
            field_write(k(4), expr::op2(op::OR, cleared_8, too_wide)),
            None
        );

        // Non-contiguous cleared mask in field_write must be rejected
        let non_contig_mask = (expr::mask_bits(8)) | (expr::mask_bits(8) << 16);
        let cleared_non_contig = expr::op2(op::AND, slot, expr::konst(!non_contig_mask));
        assert_eq!(
            field_write(
                k(4),
                expr::op2(
                    op::OR,
                    cleared_non_contig,
                    expr::op2(op::AND, val, expr::konst(expr::mask_bits(8)))
                )
            ),
            None
        );

        // field_writes rejects partial coverage that silently zeroes an uncovered cleared byte
        let val2 = expr::var(31);
        let cleared_24 = expr::op2(op::AND, slot, expr::konst(!expr::mask_bits(24)));
        let w0 = expr::op2(op::AND, val, expr::konst(expr::mask_bits(8)));
        let w2 = expr::op2(
            op::SHL,
            k(16),
            expr::op2(op::AND, val2, expr::konst(expr::mask_bits(8))),
        );
        assert!(field_writes(
            k(4),
            expr::op2(op::OR, expr::op2(op::OR, cleared_24, w0), w2)
        )
        .is_empty());

        // field_writes succeeds when all cleared bits are covered
        let both = field_writes(
            k(4),
            expr::op2(op::OR, expr::op2(op::OR, cleared_non_contig, w0), w2),
        );
        assert_eq!(both.len(), 2);
    }
}
