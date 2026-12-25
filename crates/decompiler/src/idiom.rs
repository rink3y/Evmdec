use crate::expr::{self, ExprId, Node};
use crate::lift::{CopyLoop, CopyShape, Lifted, Stmt, Term};
use crate::opcode as op;
use crate::u256::U256;
use std::collections::HashSet;

pub(crate) fn addends(e: ExprId) -> (Vec<ExprId>, U256) {
    let mut terms = Vec::new();
    let mut c = U256::ZERO;
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        match expr::node(x) {
            Node::Const(k) => c = c.wrapping_add(k),
            Node::Op(o, v) if o == op::ADD => {
                stack.push(v[0]);
                stack.push(v[1]);
            }
            _ => terms.push(x),
        }
    }
    terms.sort();
    (terms, c)
}

fn mload_addr(e: ExprId) -> Option<ExprId> {
    if let Node::MLoad(a, _) = expr::node(e) {
        Some(a)
    } else {
        None
    }
}

fn u(n: u64) -> U256 {
    U256::from_u64(n)
}

fn strip_low_mask(e: ExprId) -> ExprId {
    if let Node::Op(op::AND, v) = expr::node(e) {
        if expr::as_const(v[1]).is_some_and(|m| m.is_low_mask()) {
            return v[0];
        }
        if expr::as_const(v[0]).is_some_and(|m| m.is_low_mask()) {
            return v[1];
        }
    }
    e
}

fn is_len_load(e: ExprId, p: ExprId) -> bool {
    matches!(expr::node(e), Node::MLoad(pp, _) if pp == p)
}

fn unwrap_rounded_32(e: ExprId) -> Option<ExprId> {
    let strip_add_31 = |x: ExprId| -> Option<ExprId> {
        let (terms, c) = addends(x);
        (c == u(31) && terms.len() == 1).then(|| terms[0])
    };
    match expr::node(e) {
        Node::Op(op::AND, v) => [(v[0], v[1]), (v[1], v[0])]
            .into_iter()
            .find_map(|(x, m)| (expr::as_const(m) == Some(!u(31))).then(|| strip_add_31(x))?),
        Node::Op(op::SHL, v) if expr::as_const(v[0]) == Some(u(5)) => match expr::node(v[1]) {
            Node::Op(op::SHR, w) if expr::as_const(w[0]) == Some(u(5)) => strip_add_31(w[1]),
            _ => None,
        },
        Node::Op(op::MUL, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(x, c)| {
            if expr::as_const(c) != Some(u(32)) {
                return None;
            }
            match expr::node(x) {
                Node::Op(op::DIV, w) if expr::as_const(w[1]) == Some(u(32)) => strip_add_31(w[0]),
                _ => None,
            }
        }),
        _ => None,
    }
}

/// Returns `Some(true)` if `e` scales `mload(p)` by 32 bytes (word-counted array),
/// `Some(false)` if `e` is `mload(p)` directly or rounded up to a 32-byte boundary
/// (byte-counted `bytes`/`string`), or `None` if `e` is not a dynamic-return length
/// derived from `mload(p)`. Does not recurse into `p`, so an unrelated `MUL`/`SHL`
/// computing the pointer itself cannot trigger `words = true`.
fn dyn_len_mode(e: ExprId, p: ExprId) -> Option<bool> {
    let inner = unwrap_rounded_32(e).unwrap_or(e);
    if is_len_load(inner, p) {
        return Some(false);
    }
    match expr::node(inner) {
        Node::Op(op::SHL, v) if expr::as_const(v[0]) == Some(u(5)) => {
            is_len_load(strip_low_mask(v[1]), p).then_some(true)
        }
        Node::Op(op::MUL, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(x, c)| {
            (expr::as_const(c) == Some(u(32)) && is_len_load(strip_low_mask(x), p)).then_some(true)
        }),
        Node::Op(op::AND, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(x, m)| {
            expr::as_const(m)
                .filter(|m| m.is_low_mask())
                .and_then(|_| is_len_load(x, p).then_some(false))
        }),
        _ => None,
    }
}

fn loop_cond_len_mode(cond: ExprId, v: ExprId, p: ExprId, loop_on_true: bool) -> Option<bool> {
    let mut cur = cond;
    let mut negated = false;
    while let Node::Op(op::ISZERO, w) = expr::node(cur) {
        cur = w[0];
        negated = !negated;
    }
    let want_true = if negated { !loop_on_true } else { loop_on_true };
    match expr::node(cur) {
        Node::Op(op::LT, w) if want_true && w[0] == v => dyn_len_mode(w[1], p),
        Node::Op(op::GT, w) if want_true && w[1] == v => dyn_len_mode(w[0], p),
        Node::Op(op::EQ, w) if !want_true && w[0] == v => dyn_len_mode(w[1], p),
        Node::Op(op::EQ, w) if !want_true && w[1] == v => dyn_len_mode(w[0], p),
        _ => None,
    }
}

fn is_epilogue_padding_store(st: &Stmt) -> bool {
    let Stmt::MStore { off, val, .. } = st else {
        return false;
    };
    if expr::as_const(*val) == Some(U256::ZERO) {
        return true;
    }
    if expr::as_const(*off) == Some(u(0x40)) {
        return true;
    }
    if let Node::Op(op::AND, v) = expr::node(*val) {
        return [(v[0], v[1]), (v[1], v[0])]
            .into_iter()
            .any(|(x, _)| matches!(expr::node(x), Node::MLoad(a, _) if a == *off));
    }
    false
}

struct DynReturn {
    ptr: ExprId,
    // The length counts words, as an array's does, and not bytes.
    words: bool,
    dropped: usize,
    dead: Vec<usize>,
}

fn match_dynamic_return(l: &Lifted, s: usize) -> Option<DynReturn> {
    let sn = &l.nodes[s];
    let mut k = sn.stmts.len();
    while k > 0 && matches!(sn.stmts[k - 1], Stmt::Assign { .. }) {
        k -= 1;
    }
    let copy_form = k >= 3
        && matches!(
            sn.stmts[k - 1],
            Stmt::Copy {
                kind: op::MCOPY,
                ..
            }
        );
    let kk = if copy_form { k - 1 } else { k };
    if kk < 2 {
        return None;
    }
    let (
        Stmt::MStore {
            off: a,
            val: v32,
            width: 32,
            ..
        },
        Stmt::MStore {
            off: a32,
            val: lenv,
            width: 32,
            ..
        },
    ) = (&sn.stmts[kk - 2], &sn.stmts[kk - 1])
    else {
        return None;
    };
    if expr::as_const(*v32) != Some(u(32)) {
        return None;
    }
    let (ta, ca) = addends(*a);
    let (ta32, ca32) = addends(*a32);
    if ta != ta32 || ca32 != ca.wrapping_add(u(32)) {
        return None;
    }
    let p = mload_addr(*lenv)?;
    let (tp, cp) = addends(p);
    let mut dead: Vec<usize> = Vec::new();
    let region_start: Vec<usize>;
    let dropped;
    let words;
    if copy_form {
        let Stmt::Copy { dest, src, len, .. } = &sn.stmts[k - 1] else {
            return None;
        };
        words = dyn_len_mode(*len, p)?;
        let (td, cd) = addends(*dest);
        let (ts, cs) = addends(*src);
        if td != ta || cd != ca.wrapping_add(u(64)) || ts != tp || cs != cp.wrapping_add(u(32)) {
            return None;
        }
        region_start = sn.succs.clone();
        dropped = 3;
    } else {
        let Term::Jump(h) = sn.term else { return None };
        if h == s {
            return None;
        }
        let from_edge = l.edge_assigns.get(&(s, h)).and_then(|ea| {
            ea.iter()
                .find(|(_, val)| expr::as_const(*val) == Some(U256::ZERO))
                .map(|(var, _)| *var)
        });
        let from_stmt = sn.stmts[k..].iter().find_map(|st| {
            if let Stmt::Assign { var, value } = st {
                if expr::as_const(*value) == Some(U256::ZERO) {
                    Some(*var)
                } else {
                    None
                }
            } else {
                None
            }
        });
        let v = from_edge.or(from_stmt)?;
        if !matches!(expr::node(v), Node::Var(_)) {
            return None;
        }
        let hn = &l.nodes[h];
        if !hn.stmts.is_empty() {
            return None;
        }
        let Term::Branch {
            cond,
            t: Some(t),
            f,
        } = &hn.term
        else {
            return None;
        };
        let back = |x: usize| matches!(l.nodes[x].term, Term::Jump(y) if y == h);
        let (b, e, loop_on_true) = if back(*f) && !back(*t) {
            (*f, *t, false)
        } else if back(*t) && !back(*f) {
            (*t, *f, true)
        } else {
            return None;
        };
        if b == s || e == s {
            return None;
        }
        words = loop_cond_len_mode(*cond, v, p, loop_on_true)?;
        let bn = &l.nodes[b];
        if bn.stmts.len() != 1 {
            return None;
        }
        let Stmt::MStore {
            off: bo,
            val: bv,
            width: 32,
            ..
        } = &bn.stmts[0]
        else {
            return None;
        };
        let (tbo, cbo) = addends(*bo);
        let mut want = ta.clone();
        want.push(v);
        want.sort();
        if tbo != want || cbo != ca.wrapping_add(u(64)) {
            return None;
        }
        let src = mload_addr(*bv)?;
        let (tsv, csv) = addends(src);
        let mut wantp = tp.clone();
        wantp.push(v);
        wantp.sort();
        if tsv != wantp || csv != cp.wrapping_add(u(32)) {
            return None;
        }
        let inc = l.edge_assigns.get(&(b, h))?.iter().any(|(var, val)| {
            let (tv, cv) = addends(*val);
            *var == v && tv == vec![v] && cv == u(32)
        });
        if !inc {
            return None;
        }
        dead.push(h);
        dead.push(b);
        region_start = vec![e];
        dropped = 2;
    }
    let mut work = region_start;
    let mut seen = HashSet::new();
    let mut found = false;
    while let Some(x) = work.pop() {
        if x == s {
            return None;
        }
        if !seen.insert(x) {
            continue;
        }
        if seen.len() > 8 {
            return None;
        }
        let xn = &l.nodes[x];
        if !xn.stmts.iter().all(is_epilogue_padding_store) {
            return None;
        }
        match &xn.term {
            Term::Jump(y) => work.push(*y),
            Term::Branch { t: Some(t), f, .. } => {
                work.push(*t);
                work.push(*f);
            }
            Term::Return { off, len, data } => {
                let (to, co) = addends(*off);
                if to != ta || co != ca {
                    return None;
                }
                if expr::as_const(*len).is_some_and(|c| c < u(64)) {
                    return None;
                }
                if data.as_ref().is_some_and(|d| !d.is_empty()) {
                    return None;
                }
                found = true;
            }
            _ => return None,
        }
        dead.push(x);
    }
    if !found {
        return None;
    }
    for &d in &dead {
        if l.nodes[d]
            .preds
            .iter()
            .any(|pr| *pr != s && !dead.contains(pr))
        {
            return None;
        }
    }
    Some(DynReturn {
        ptr: p,
        words,
        dropped,
        dead,
    })
}

fn literal_return(stmts: &[Stmt], ptr: ExprId, words_mode: bool) -> Option<Term> {
    let (pt, pc) = addends(ptr);
    let free_ptr_disjoint = !pt.is_empty() || pc >= u(0x60);
    let mut len: Option<u64> = None;
    let mut words: Vec<(u64, ExprId)> = Vec::new();
    for st in stmts {
        match st {
            Stmt::MStore {
                off,
                val,
                width: 32,
                ..
            } => {
                if free_ptr_disjoint && expr::as_const(*off) == Some(u(0x40)) {
                    continue;
                }
                let (t, c) = addends(*off);
                if t != pt {
                    // A write through a different/potentially aliasing base invalidates
                    // previously recorded words at `ptr`.
                    len = None;
                    words.clear();
                    continue;
                }
                if c < pc {
                    if pc - c < u(32) {
                        len = None;
                    }
                    continue;
                }
                let diff = c - pc;
                if !diff.fits_u64() {
                    continue;
                }
                let rel = diff.low_u64();
                if rel == 0 {
                    len = expr::as_const(*val)
                        .filter(|l| l.fits_u64())
                        .map(|l| l.low_u64());
                } else if rel < 32 {
                    len = None;
                    words.retain(|(r, _)| *r != 32);
                } else if rel % 32 == 0 {
                    words.retain(|(r, _)| *r != rel);
                    words.push((rel, *val));
                } else {
                    let lo = (rel / 32) * 32;
                    words.retain(|(r, _)| *r != lo && *r != lo + 32);
                }
            }
            Stmt::MStore { .. } | Stmt::Copy { .. } | Stmt::Call { .. } | Stmt::Internal { .. } => {
                len = None;
                words.clear();
            }
            _ => {}
        }
    }
    let len = len?;
    let n = if words_mode {
        if len == 0 || len > 8 {
            return None;
        }
        len
    } else {
        if len == 0 || len > 8 * 32 {
            return None;
        }
        len.div_ceil(32)
    };
    let mut data = vec![
        expr::konst(U256::from_u64(32)),
        expr::konst(U256::from_u64(len)),
    ];
    for i in 0..n {
        let rel = 32 + 32 * i;
        data.push(words.iter().find(|(r, _)| *r == rel)?.1);
    }
    if !words_mode && len % 32 != 0 {
        let pad_bits = 8 * (32 - (len % 32) as u32);
        let last = *data.last()?;
        if !(expr::may_bits(last) & expr::mask_bits(pad_bits)).is_zero() {
            return None;
        }
    }
    Some(Term::Return {
        off: ptr,
        len: expr::konst(U256::from_u64(64 + 32 * n)),
        data: Some(data),
    })
}

pub fn fold(l: &mut Lifted) -> usize {
    let mut count = 0;
    for s in 0..l.nodes.len() {
        let Some(m) = match_dynamic_return(l, s) else {
            continue;
        };
        let mut k = l.nodes[s].stmts.len();
        while k > 0 && matches!(l.nodes[s].stmts[k - 1], Stmt::Assign { .. }) {
            k -= 1;
        }
        let tail: Vec<Stmt> = l.nodes[s].stmts.drain(k..).collect();
        l.nodes[s].stmts.truncate(k - m.dropped);
        l.nodes[s].stmts.extend(tail.into_iter().filter(|st| !matches!(st, Stmt::Assign { value, .. } if expr::as_const(*value) == Some(U256::ZERO))));
        let mut chain: Vec<Stmt> = Vec::new();
        let mut cur = s;
        let mut hops = 0;
        loop {
            let mut these = l.nodes[cur].stmts.clone();
            these.extend(chain);
            chain = these;
            if l.nodes[cur].preds.len() != 1 || hops >= 4 {
                break;
            }
            let p = l.nodes[cur].preds[0];
            if l.nodes[p].succs.len() != 1 || p == cur {
                break;
            }
            cur = p;
            hops += 1;
        }
        l.nodes[s].term = literal_return(&chain, m.ptr, m.words).unwrap_or(Term::ReturnDyn {
            ptr: m.ptr,
            words: m.words,
        });
        let old_succs = l.nodes[s].succs.clone();
        l.nodes[s].succs.clear();
        for os in old_succs {
            l.edge_assigns.remove(&(s, os));
        }
        for d in m.dead {
            let nd = &mut l.nodes[d];
            nd.stmts.clear();
            nd.term = Term::Infeasible;
            nd.succs.clear();
            nd.preds.clear();
        }
        count += 1;
    }
    count
}

fn is_storage_string_panic(data: Option<&[ExprId]>, byte_len: Option<usize>) -> bool {
    let Some(words) = data else {
        return false;
    };
    if words.len() < 2
        || crate::emit::leading_selector(words[0], byte_len) != Some(crate::emit::SEL_PANIC)
    {
        return false;
    }
    let len = byte_len.unwrap_or(4 + 32 * (words.len() - 1));
    matches!(
        expr::as_const(crate::emit::shifted_word_len(words, 0, Some(len))),
        Some(c) if c.fits_u64() && matches!(c.low_u64(), 0x22 | 0x41)
    )
}

fn is_slot_hash_expr(e: ExprId, slot: U256) -> bool {
    if let Some(c) = expr::as_const(e) {
        return matches!(crate::emit::hashed_slot(c), Some((root, off)) if root == slot && off >= 0);
    }
    match expr::node(e) {
        Node::Keccak(w, 0) if w.len() == 1 => expr::as_const(w[0]) == Some(slot),
        _ => crate::ssa::slot_path(e, crate::emit::MappingLayout::Solidity)
            .is_some_and(|p| p.root == slot && !p.steps.is_empty()),
    }
}

pub fn storage_string_loader(l: &Lifted) -> Option<U256> {
    let mut returns = 0;
    let mut and1: HashSet<U256> = HashSet::new();
    let mut halved: HashSet<U256> = HashSet::new();
    let mut hashed_roots: HashSet<U256> = HashSet::new();
    let mut sload_keys: Vec<ExprId> = Vec::new();
    let slot_of = |e: ExprId| -> Option<U256> {
        if let Node::SLoad(k, false, _) = expr::node(e) {
            expr::as_const(k)
        } else {
            None
        }
    };
    let mut check_expr = |root: ExprId| -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![root];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) || seen.len() > 5000 {
                continue;
            }
            match expr::node(x) {
                Node::Env(..) | Node::CallDataLoad(..) => return false,
                Node::CopiedWord(kind, ..) if kind != op::MCOPY => return false,
                Node::Arg(i) if Some(i) != l.ret_slot => return false,
                Node::SLoad(_, true, _) => return false,
                Node::SLoad(k, false, _) => {
                    sload_keys.push(k);
                    stack.push(k);
                }
                Node::Keccak(w, 0) if w.len() == 1 => {
                    if let Some(k) = expr::as_const(w[0]) {
                        hashed_roots.insert(k);
                    }
                    stack.extend(w);
                }
                Node::Const(c) => {
                    if let Some((k, off)) = crate::emit::hashed_slot(c) {
                        if off >= 0 {
                            hashed_roots.insert(k);
                        }
                    }
                }
                Node::Op(o, v) => {
                    if o == op::AND && v.len() == 2 {
                        for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                            if expr::as_const(b) == Some(U256::ONE) {
                                if let Some(k) = slot_of(a) {
                                    and1.insert(k);
                                }
                            }
                        }
                    }
                    let shifted = (o == op::SHR && expr::as_const(v[0]) == Some(U256::ONE))
                        || (o == op::DIV && expr::as_const(v[1]) == Some(u(2)));
                    if shifted {
                        let inner = if o == op::SHR { v[1] } else { v[0] };
                        let mut st2 = vec![inner];
                        let mut seen2 = HashSet::new();
                        while let Some(y) = st2.pop() {
                            if !seen2.insert(y) || seen2.len() > 500 {
                                continue;
                            }
                            if let Some(k) = slot_of(y) {
                                halved.insert(k);
                            }
                            st2.extend(expr::children(y));
                        }
                    }
                    stack.extend(v.iter().copied());
                }
                _ => {
                    stack.extend(expr::children(x));
                }
            }
        }
        true
    };
    for nd in &l.nodes {
        for st in &nd.stmts {
            match st {
                Stmt::SStore { .. }
                | Stmt::Log { .. }
                | Stmt::Call { .. }
                | Stmt::Create { .. }
                | Stmt::Internal { .. } => return None,
                Stmt::Copy { kind, .. } if *kind != op::MCOPY => return None,
                Stmt::Require { data, .. } if !is_storage_string_panic(data.as_deref(), None) => {
                    return None;
                }
                _ => {}
            }
        }
        match &nd.term {
            Term::InternalReturn(vals) => {
                if vals.len() != 1
                    || !matches!(expr::node(vals[0]), Node::MLoad(a, _) if expr::as_const(a) == Some(u(0x40)))
                {
                    return None;
                }
                returns += 1;
            }
            Term::Revert { len, data, .. } => {
                let byte_len = expr::as_const(*len)
                    .filter(|c| c.fits_u64())
                    .map(|c| c.low_u64() as usize);
                if !is_storage_string_panic(data.as_deref(), byte_len) {
                    return None;
                }
            }
            Term::Jump(_) | Term::Branch { .. } | Term::Infeasible => {}
            _ => return None,
        }
        for e in crate::lift::node_exprs(nd) {
            if !check_expr(e) {
                return None;
            }
        }
    }
    for assigns in l.edge_assigns.values() {
        for (_, val) in assigns {
            if !check_expr(*val) {
                return None;
            }
        }
    }
    if returns == 0 {
        return None;
    }
    let mut both: Vec<U256> = and1
        .intersection(&halved)
        .filter(|k| hashed_roots.contains(k))
        .copied()
        .collect();
    both.sort();
    if both.len() != 1 {
        return None;
    }
    let slot = both[0];
    let defs = crate::ssa::phi_defs(l);
    let is_slot_cursor = |var: ExprId| -> bool {
        let Some(vals) = defs.get(&var) else {
            return false;
        };
        let mut has_seed = false;
        for &val in vals {
            if is_slot_hash_expr(val, slot) {
                has_seed = true;
                continue;
            }
            let (terms, _) = addends(val);
            if terms == vec![var] {
                continue;
            }
            return false;
        }
        has_seed
    };
    for skey in sload_keys {
        if expr::as_const(skey) == Some(slot) || is_slot_hash_expr(skey, slot) {
            continue;
        }
        let (terms, _) = addends(skey);
        if terms.len() == 1
            && (is_slot_hash_expr(terms[0], slot)
                || (matches!(expr::node(terms[0]), Node::Var(_)) && is_slot_cursor(terms[0])))
        {
            continue;
        }
        return None;
    }
    Some(slot)
}

pub fn is_string_pointer(
    l: &Lifted,
    ptr: ExprId,
    loaders: &std::collections::HashMap<usize, U256>,
) -> Option<U256> {
    let Node::IntRet(seq, _) = expr::node(ptr) else {
        return None;
    };
    for nd in &l.nodes {
        for st in &nd.stmts {
            if let Stmt::Internal {
                seq: s2, callee, ..
            } = st
            {
                if *s2 == seq {
                    return loaders.get(callee).copied();
                }
            }
        }
    }
    None
}

pub fn copy_loops(l: &Lifted) -> Vec<CopyLoop> {
    let mut inv: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    for (u, ln) in &l.node_map {
        inv.insert(*ln, *u);
    }
    let mut out = Vec::new();
    let step32 = |assigns: &Vec<(ExprId, ExprId)>, var: ExprId| -> bool {
        assigns.iter().any(|(v, val)| {
            *v == var && {
                let (tv, cv) = addends(*val);
                tv == vec![var] && cv == u(32)
            }
        })
    };
    let step = |assigns: &Vec<(ExprId, ExprId)>, var: ExprId| -> Option<(bool, U256)> {
        assigns
            .iter()
            .find(|(v, _)| *v == var)
            .and_then(|(_, val)| match expr::node(*val) {
                Node::Op(o, v) if (o == op::ADD || o == op::SUB) && v[0] == var => {
                    expr::as_const(v[1]).map(|c| (o == op::ADD, c))
                }
                Node::Op(o, v) if o == op::ADD && v[1] == var => {
                    expr::as_const(v[0]).map(|c| (true, c))
                }
                _ => None,
            })
    };
    for xn in &l.nodes {
        let x = xn.id;
        let Term::Branch {
            cond,
            t: Some(t),
            f,
        } = &xn.term
        else {
            continue;
        };
        if !xn.stmts.is_empty() && !(*t == x || *f == x) {
            continue;
        }
        let is_body = |b: usize| {
            l.nodes[b].stmts.len() == 1
                && (b == x || matches!(l.nodes[b].term, Term::Jump(y) if y == x))
        };
        let (b, e) = if is_body(*f) && !is_body(*t) {
            (*f, *t)
        } else if is_body(*t) && !is_body(*f) {
            (*t, *f)
        } else {
            continue;
        };
        let Stmt::MStore {
            off: bo,
            val: bv,
            width: 32,
            ..
        } = &l.nodes[b].stmts[0]
        else {
            continue;
        };
        let Some(bs) = mload_addr(*bv) else { continue };
        let (Some(&xu), Some(&bu), Some(&eu)) = (inv.get(&x), inv.get(&b), inv.get(&e)) else {
            continue;
        };
        if b != x {
            if let (Node::Var(_), Node::Var(_), Some(assigns)) =
                (expr::node(*bo), expr::node(bs), l.edge_assigns.get(&(b, x)))
            {
                let (d, sv) = (*bo, bs);
                if let Some(nv) = assigns
                    .iter()
                    .find(|(v, _)| *v != d && *v != sv)
                    .map(|(v, _)| *v)
                {
                    let ok_steps = step(assigns, d) == Some((true, u(32)))
                        && step(assigns, sv) == Some((true, u(32)))
                        && step(assigns, nv) == Some((false, u(32)));
                    let lt32 = |c: ExprId| matches!(expr::node(c), Node::Op(op::LT, ref v) if v[0] == nv && expr::as_const(v[1]) == Some(u(32)));
                    let cond_ok = (lt32(*cond) && *t == e)
                        || (matches!(expr::node(*cond), Node::Op(op::ISZERO, ref v) if lt32(v[0]))
                            && *t == b);
                    let slot_of = |var: ExprId| {
                        xn.entry_stack
                            .iter()
                            .rposition(|y| *y == var)
                            .map(|k| xn.entry_stack.len() - 1 - k)
                    };
                    if ok_steps && cond_ok && assigns.len() == 3 {
                        if let (Some(n), Some(dslot), Some(sslot)) =
                            (slot_of(nv), slot_of(d), slot_of(sv))
                        {
                            out.push(CopyLoop {
                                entry: xu,
                                latch: xu,
                                body: bu,
                                exit: eu,
                                shape: CopyShape::Countdown {
                                    n,
                                    d: dslot,
                                    s: sslot,
                                },
                            });
                            continue;
                        }
                    }
                }
            }
        }
        let (tbo, _) = addends(*bo);
        let (tbs, _) = addends(bs);
        let shared: Vec<ExprId> = tbo
            .iter()
            .copied()
            .filter(|v| matches!(expr::node(*v), Node::Var(_)) && tbs.contains(v))
            .collect();
        let Some(iv) = shared.first().copied() else {
            continue;
        };
        let (phi_node, rotated) = if b == x {
            (b, true)
        } else if l.edge_assigns.get(&(b, x)).is_some_and(|a| step32(a, iv))
            && l.nodes[x].entry_stack.contains(&iv)
        {
            (x, false)
        } else if l.edge_assigns.get(&(x, b)).is_some_and(|a| step32(a, iv))
            && l.nodes[b].entry_stack.contains(&iv)
        {
            (b, true)
        } else {
            continue;
        };
        if b == x && !l.edge_assigns.get(&(b, b)).is_some_and(|a| step32(a, iv)) {
            continue;
        }
        let counter_term = |c: ExprId| -> bool {
            let (ta, ca) = addends(c);
            ta == vec![iv] && ca == if rotated { u(32) } else { U256::ZERO }
        };
        let continues_on_true = match expr::node(*cond) {
            Node::Op(op::LT, v) if counter_term(v[0]) => Some(true),
            Node::Op(op::GT, v) if counter_term(v[1]) => Some(true),
            Node::Op(op::ISZERO, v) => match expr::node(v[0]) {
                Node::Op(op::LT, w) if counter_term(w[0]) => Some(false),
                Node::Op(op::GT, w) if counter_term(w[1]) => Some(false),
                _ => None,
            },
            _ => None,
        };
        let Some(on_true) = continues_on_true else {
            continue;
        };
        if (on_true && *t != b) || (!on_true && *f != b) {
            continue;
        }
        let pn = &l.nodes[phi_node];
        let Some(slot) = pn
            .entry_stack
            .iter()
            .rposition(|y| *y == iv)
            .map(|k| pn.entry_stack.len() - 1 - k)
        else {
            continue;
        };
        let entry = if rotated { bu } else { xu };
        out.push(CopyLoop {
            entry,
            latch: xu,
            body: bu,
            exit: eu,
            shape: CopyShape::Index { slot, rotated },
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::LNode;
    use std::collections::HashMap;

    fn node(
        id: usize,
        stmts: Vec<Stmt>,
        term: Term,
        preds: Vec<usize>,
        succs: Vec<usize>,
    ) -> LNode {
        LNode {
            id,
            block: id,
            pc: id * 16,
            stmts,
            term,
            preds,
            succs,
            entry_stack: Vec::new(),
            exit_stack: Vec::new(),
            sgen: 0,
            mgen: 0,
        }
    }

    fn lifted(
        nodes: Vec<LNode>,
        edge_assigns: HashMap<(usize, usize), Vec<(ExprId, ExprId)>>,
        ret_slot: Option<u32>,
    ) -> Lifted {
        Lifted {
            nodes,
            entry: 0,
            edge_assigns,
            n_args: 0,
            reprocess_count: 0,
            ret_slot,
            entry_states: Vec::new(),
            node_map: HashMap::new(),
            entry_loads: Default::default(),
            mem_writes: Default::default(),
            loose: HashMap::new(),
            frame: None,
        }
    }

    fn mstore(off: ExprId, val: ExprId) -> Stmt {
        Stmt::MStore {
            off,
            val,
            width: 32,
            gen: 1,
        }
    }

    #[test]
    fn a_sum_is_split_into_its_terms_and_one_constant() {
        let word = |at: u64| expr::calldataload(expr::konst_u64(at));
        let (a, b) = (word(4), word(36));
        let left = expr::op2(op::ADD, a, expr::konst_u64(3));
        let right = expr::op2(op::ADD, expr::konst_u64(4), b);
        let (terms, constant) = addends(expr::op2(op::ADD, left, right));
        let mut wanted = vec![a, b];
        wanted.sort();
        assert_eq!(terms, wanted);
        assert_eq!(constant, U256::from_u64(7));
    }

    #[test]
    fn addends_preserves_memory_and_storage_versions() {
        let m1 = expr::intern(Node::MLoad(expr::konst_u64(0x40), 1));
        let m2 = expr::intern(Node::MLoad(expr::konst_u64(0x40), 2));
        assert_ne!(addends(m1), addends(m2));
        let s1 = expr::intern(Node::SLoad(expr::konst_u64(0), false, 1));
        let s2 = expr::intern(Node::SLoad(expr::konst_u64(0), false, 2));
        assert_ne!(addends(s1), addends(s2));
    }

    #[test]
    fn dynamic_return_words_not_triggered_by_mul_or_shl_inside_pointer() {
        let a = expr::intern(Node::MLoad(expr::konst_u64(0x40), 1));
        let idx = expr::var(100);
        // Pointer itself contains SHL(5, idx), but the length is byte-counted `mload(p)`!
        let p = expr::op2(
            op::ADD,
            expr::konst_u64(0x100),
            expr::op2(op::SHL, expr::konst_u64(5), idx),
        );
        let lenv = expr::intern(Node::MLoad(p, 1));
        let s0 = node(
            0,
            vec![
                mstore(a, expr::konst_u64(32)),
                mstore(expr::op2(op::ADD, a, expr::konst_u64(32)), lenv),
                Stmt::Copy {
                    kind: op::MCOPY,
                    dest: expr::op2(op::ADD, a, expr::konst_u64(64)),
                    src: expr::op2(op::ADD, p, expr::konst_u64(32)),
                    len: lenv,
                    addr: None,
                    gen: 2,
                },
            ],
            Term::Jump(1),
            vec![],
            vec![1],
        );
        let s1 = node(
            1,
            vec![mstore(
                expr::op2(op::ADD, expr::op2(op::ADD, a, expr::konst_u64(64)), lenv),
                expr::konst(U256::ZERO),
            )],
            Term::Return {
                off: a,
                len: expr::op2(op::ADD, lenv, expr::konst_u64(64)),
                data: None,
            },
            vec![0],
            vec![],
        );
        let mut l = lifted(vec![s0, s1], HashMap::new(), None);
        assert_eq!(fold(&mut l), 1);
        assert_eq!(
            l.nodes[0].term,
            Term::ReturnDyn {
                ptr: p,
                words: false,
            }
        );

        // Word-counted SHL(5, mload(p)) MUST set words = true
        let word_len = expr::op2(op::SHL, expr::konst_u64(5), lenv);
        let w0 = node(
            0,
            vec![
                mstore(a, expr::konst_u64(32)),
                mstore(expr::op2(op::ADD, a, expr::konst_u64(32)), lenv),
                Stmt::Copy {
                    kind: op::MCOPY,
                    dest: expr::op2(op::ADD, a, expr::konst_u64(64)),
                    src: expr::op2(op::ADD, p, expr::konst_u64(32)),
                    len: word_len,
                    addr: None,
                    gen: 2,
                },
            ],
            Term::Jump(1),
            vec![],
            vec![1],
        );
        let w1 = node(
            1,
            vec![],
            Term::Return {
                off: a,
                len: expr::op2(op::ADD, word_len, expr::konst_u64(64)),
                data: None,
            },
            vec![0],
            vec![],
        );
        let mut lw = lifted(vec![w0, w1], HashMap::new(), None);
        assert_eq!(fold(&mut lw), 1);
        assert_eq!(
            lw.nodes[0].term,
            Term::ReturnDyn {
                ptr: p,
                words: true,
            }
        );

        // Solc 0.6.6 rounds word-scaled length up to 32 bytes: ((mload(p) * 32) + 31) & ~31
        let mul32 = expr::op2(op::MUL, lenv, expr::konst_u64(32));
        let rounded_mul32 = expr::op2(
            op::AND,
            expr::op2(op::ADD, mul32, expr::konst_u64(31)),
            expr::konst(!u(31)),
        );
        assert_eq!(dyn_len_mode(rounded_mul32, p), Some(true));
        let rounded_shl5 = expr::op2(
            op::AND,
            expr::op2(op::ADD, word_len, expr::konst_u64(31)),
            expr::konst(!u(31)),
        );
        assert_eq!(dyn_len_mode(rounded_shl5, p), Some(true));
        // Rounded byte-counted length with SHL inside pointer stays false
        let rounded_bytes = expr::op2(
            op::AND,
            expr::op2(op::ADD, lenv, expr::konst_u64(31)),
            expr::konst(!u(31)),
        );
        assert_eq!(dyn_len_mode(rounded_bytes, p), Some(false));
    }

    #[test]
    fn dynamic_return_rejects_live_non_padding_epilogue_store() {
        let a = expr::intern(Node::MLoad(expr::konst_u64(0x40), 1));
        let p = expr::konst_u64(0x200);
        let lenv = expr::intern(Node::MLoad(p, 1));
        let s0 = node(
            0,
            vec![
                mstore(a, expr::konst_u64(32)),
                mstore(expr::op2(op::ADD, a, expr::konst_u64(32)), lenv),
                Stmt::Copy {
                    kind: op::MCOPY,
                    dest: expr::op2(op::ADD, a, expr::konst_u64(64)),
                    src: expr::op2(op::ADD, p, expr::konst_u64(32)),
                    len: lenv,
                    addr: None,
                    gen: 2,
                },
            ],
            Term::Jump(1),
            vec![],
            vec![1],
        );
        // Live non-zero write overwriting the buffer before RETURN must NOT be deleted!
        let s1 = node(
            1,
            vec![mstore(
                expr::op2(op::ADD, a, expr::konst_u64(32)),
                expr::konst_u64(999),
            )],
            Term::Return {
                off: a,
                len: expr::op2(op::ADD, lenv, expr::konst_u64(64)),
                data: None,
            },
            vec![0],
            vec![],
        );
        let mut l = lifted(vec![s0, s1], HashMap::new(), None);
        assert_eq!(fold(&mut l), 0);
        assert!(!matches!(l.nodes[1].term, Term::Infeasible));
    }

    #[test]
    fn literal_return_respects_words_mode_versions_and_clobbers() {
        let p1 = expr::intern(Node::MLoad(expr::konst_u64(0x40), 1));
        let p2 = expr::intern(Node::MLoad(expr::konst_u64(0x40), 2));
        let elem0 = expr::konst_u64(11);
        let elem1 = expr::konst_u64(22);

        // Word-counted array of 2 elements must return all 2 elements (len = 64 + 64 = 128)
        let stmts = vec![
            mstore(p1, expr::konst_u64(2)),
            mstore(expr::op2(op::ADD, p1, expr::konst_u64(32)), elem0),
            mstore(expr::op2(op::ADD, p1, expr::konst_u64(64)), elem1),
        ];
        assert_eq!(
            literal_return(&stmts, p1, true),
            Some(Term::Return {
                off: p1,
                len: expr::konst_u64(128),
                data: Some(vec![expr::konst_u64(32), expr::konst_u64(2), elem0, elem1,]),
            })
        );

        // Different memory version p2 must NOT read writes made through p1
        assert_eq!(literal_return(&stmts, p2, true), None);

        // Intervening MSTORE8 clobber invalidates earlier words
        let mut clobbered = stmts.clone();
        clobbered.push(Stmt::MStore {
            off: expr::op2(op::ADD, p1, expr::konst_u64(32)),
            val: expr::konst_u64(0xff),
            width: 1,
            gen: 2,
        });
        assert_eq!(literal_return(&clobbered, p1, true), None);

        // Intervening aliasing MStore through unknown pointer invalidates earlier words
        let mut aliased = stmts.clone();
        aliased.push(mstore(expr::var(55), expr::konst_u64(0)));
        assert_eq!(literal_return(&aliased, p1, true), None);

        // Byte-counted literal with dirty low padding bytes is rejected
        let dirty_word = expr::konst(U256::from_u64(0xdead));
        let dirty_stmts = vec![
            mstore(p1, expr::konst_u64(5)),
            mstore(expr::op2(op::ADD, p1, expr::konst_u64(32)), dirty_word),
        ];
        assert_eq!(literal_return(&dirty_stmts, p1, false), None);
    }

    #[test]
    fn storage_string_loader_rejects_unrelated_reads_and_side_conditions() {
        let slot = U256::from_u64(5);
        let raw = expr::intern(Node::SLoad(expr::konst(slot), false, 0));
        let bit0 = expr::op2(op::AND, raw, expr::konst(U256::ONE));
        let half = expr::op2(op::SHR, expr::konst(U256::ONE), raw);
        let data_slot = expr::intern(Node::Keccak(vec![expr::konst(slot)], 0));
        let data_word = expr::intern(Node::SLoad(data_slot, false, 0));
        let ret_ptr = expr::intern(Node::MLoad(expr::konst_u64(0x40), 0));

        // Valid minimal storage string loader for slot 5
        let valid = lifted(
            vec![
                node(
                    0,
                    vec![
                        mstore(ret_ptr, half),
                        mstore(expr::op2(op::ADD, ret_ptr, expr::konst_u64(32)), data_word),
                    ],
                    Term::Branch {
                        cond: bit0,
                        t: Some(1),
                        f: 1,
                    },
                    vec![],
                    vec![1],
                ),
                node(
                    1,
                    vec![],
                    Term::InternalReturn(vec![ret_ptr]),
                    vec![0],
                    vec![],
                ),
            ],
            HashMap::new(),
            Some(0),
        );
        assert_eq!(storage_string_loader(&valid), Some(slot));

        // Reading an unrelated storage slot (slot 6) must NOT match
        let other = expr::intern(Node::SLoad(expr::konst_u64(6), false, 0));
        let mut with_other_slot = valid.clone();
        with_other_slot.nodes[0].stmts.push(mstore(
            expr::op2(op::ADD, ret_ptr, expr::konst_u64(64)),
            other,
        ));
        assert_eq!(storage_string_loader(&with_other_slot), None);

        // Reading msg.sender (Node::Env) must NOT match
        let mut with_env = valid.clone();
        with_env.nodes[0].stmts.push(mstore(
            expr::op2(op::ADD, ret_ptr, expr::konst_u64(64)),
            expr::env(op::CALLER),
        ));
        assert_eq!(storage_string_loader(&with_env), None);

        // Reading a non-return-address argument must NOT match
        let mut with_arg = valid.clone();
        with_arg.nodes[0].stmts.push(mstore(
            expr::op2(op::ADD, ret_ptr, expr::konst_u64(64)),
            expr::arg(1),
        ));
        assert_eq!(storage_string_loader(&with_arg), None);

        // Missing keccak(slot) (ordinary packed bit-flag + shift) must NOT match
        let no_hash = lifted(
            vec![node(
                0,
                vec![mstore(ret_ptr, expr::op2(op::ADD, bit0, half))],
                Term::InternalReturn(vec![ret_ptr]),
                vec![],
                vec![],
            )],
            HashMap::new(),
            Some(0),
        );
        assert_eq!(storage_string_loader(&no_hash), None);

        // Non-panic revert (e.g. empty revert / custom error) must NOT match
        let mut with_revert = valid.clone();
        with_revert.nodes.push(node(
            2,
            vec![],
            Term::Revert {
                off: expr::konst(U256::ZERO),
                len: expr::konst(U256::ZERO),
                data: None,
            },
            vec![0],
            vec![],
        ));
        assert_eq!(storage_string_loader(&with_revert), None);
    }
}
