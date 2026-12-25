use crate::disasm::{self, Instruction};
use crate::opcode as op;
use crate::u256::U256;
use serde::Serialize;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

#[derive(Clone, Debug, Serialize)]
pub struct Block {
    pub id: usize,
    pub start: usize,
    pub end: usize,
    pub first: usize,
    pub last: usize,
    pub terminator: u8,
    pub is_jumpdest: bool,
}

#[derive(Debug)]
pub struct Program {
    pub code: Vec<u8>,
    pub insns: Vec<Instruction>,
    pub blocks: Vec<Block>,
    pub block_at_pc: BTreeMap<usize, usize>,
    pub jumpdests: HashSet<usize>,
    pub computed_jumps: HashMap<usize, Vec<usize>>,
}

impl Program {
    pub fn new(code: Vec<u8>) -> Program {
        let insns = disasm::disassemble(&code);
        let jumpdests: HashSet<usize> = disasm::jumpdests(&code).into_iter().collect();
        let mut blocks = Vec::new();
        let mut block_at_pc = BTreeMap::new();
        let mut i = 0;
        while i < insns.len() {
            let first = i;
            let mut j = i;
            loop {
                let o = insns[j].opcode;
                if op::is_terminator(o)
                    || j + 1 >= insns.len()
                    || insns[j + 1].opcode == op::JUMPDEST
                {
                    break;
                }
                j += 1;
            }
            let id = blocks.len();
            let b = Block {
                id,
                start: insns[first].pc,
                end: insns[j].pc + insns[j].size,
                first,
                last: j,
                terminator: insns[j].opcode,
                is_jumpdest: insns[first].opcode == op::JUMPDEST,
            };
            block_at_pc.insert(b.start, id);
            blocks.push(b);
            i = j + 1;
        }
        Program {
            code,
            insns,
            blocks,
            block_at_pc,
            jumpdests,
            computed_jumps: HashMap::new(),
        }
    }

    pub fn is_potential_code(&self, b: usize) -> bool {
        let blk = &self.blocks[b];
        blk.start == 0
            || blk.is_jumpdest
            || (b > 0 && self.blocks[b - 1].terminator == op::JUMPI)
            || (b > 0 && !op::is_terminator(self.blocks[b - 1].terminator))
    }

    pub fn block_insns(&self, b: &Block) -> &[Instruction] {
        &self.insns[b.first..=b.last]
    }

    pub fn target_block(&self, pc: usize) -> Option<usize> {
        if self.jumpdests.contains(&pc) {
            self.block_at_pc.get(&pc).copied()
        } else {
            None
        }
    }

    pub fn next_block(&self, b: usize) -> Option<usize> {
        if b + 1 < self.blocks.len() {
            Some(b + 1)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AVal {
    Const(U256),
    Pc(U256),
    Slot(u16),
    Mem(u32),
    Table,
    Unk,
}

impl AVal {
    pub fn konst(&self) -> Option<U256> {
        match self {
            AVal::Const(c) | AVal::Pc(c) => Some(*c),
            _ => None,
        }
    }
    fn is_token(&self) -> bool {
        matches!(self, AVal::Slot(_) | AVal::Mem(_))
    }
    pub fn passes_through(&self) -> bool {
        matches!(self, AVal::Slot(_))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AByte {
    Untouched,
    Byte(u8),
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Loaded {
    Val(AVal),
    Unknown,
    Untouched,
}

#[derive(Clone)]
struct AMem {
    words: Rc<BTreeMap<u32, AVal>>,
    bytes: Rc<Vec<AByte>>,
    regions: Rc<Vec<(usize, usize, usize)>>,
    unknown: Rc<Vec<(usize, usize)>>,
    clobbered: bool,
}

const MAX_AMEM: usize = 1 << 16;
// The words both compilers keep for themselves: scratch space, the start of free memory
// and the word of zeros. Code writes them only at their own addresses.
const RESERVED: u32 = 0x80;
const MAX_UNKNOWN_RANGES: usize = 32;
const MAX_REGIONS: usize = 64;
const MAX_TSTORAGE: usize = 64;
const MAX_VARIANTS: usize = 8;

impl AMem {
    fn new() -> AMem {
        AMem {
            words: Rc::new(BTreeMap::new()),
            bytes: Rc::new(Vec::new()),
            regions: Rc::new(Vec::new()),
            unknown: Rc::new(Vec::new()),
            clobbered: false,
        }
    }

    // Memory that was never written reads as zero. A range written with bytes that are
    // not known must not, or a jump through it is taken to go to address zero.
    fn forget(&mut self, off: usize, len: usize) {
        if len == 0 {
            return;
        }
        // Past the limit one range that covers everything stands for the rest.
        let range = match self.unknown.len() >= MAX_UNKNOWN_RANGES {
            true => (0, usize::MAX),
            false => (off, off.saturating_add(len)),
        };
        if !self.unknown.contains(&range) {
            Rc::make_mut(&mut self.unknown).push(range);
        }
    }

    /* A write to a place that is not known may have gone anywhere above the reserved words.
    A code address from PC or a caller token is still kept, while plain constants above
    RESERVED are dropped along with raw bytes and regions so an overwritten constant that
    happens to match a JUMPDEST cannot misresolve a jump. */
    fn overwritten(&mut self) {
        self.clobbered = true;
        let kept = |at: &u32, v: &AVal| !matches!(v, AVal::Const(_) if *at >= RESERVED);
        if self.words.iter().any(|(at, v)| !kept(at, v)) {
            Rc::make_mut(&mut self.words).retain(|at, v| kept(at, v));
        }
        if self.bytes.len() > RESERVED as usize {
            Rc::make_mut(&mut self.bytes).truncate(RESERVED as usize);
        }
        if self
            .regions
            .iter()
            .any(|(d, _, l)| d.saturating_add(*l) > RESERVED as usize)
        {
            Rc::make_mut(&mut self.regions)
                .retain(|(d, _, l)| d.saturating_add(*l) <= RESERVED as usize);
        }
    }

    fn forgotten(&self, off: usize) -> bool {
        let end = off.saturating_add(32);
        self.unknown.iter().any(|(lo, hi)| *lo < end && off < *hi)
    }

    fn region_overlaps(&self, off: usize, len: usize) -> bool {
        let end = off.saturating_add(len);
        self.regions
            .iter()
            .any(|(d, _, l)| *d < end && off < d.saturating_add(*l))
    }

    fn drop_overlapping_regions(&mut self, off: usize, len: usize) {
        if self.regions.is_empty() || len == 0 {
            return;
        }
        let end = off.saturating_add(len);
        if self
            .regions
            .iter()
            .any(|(d, _, l)| *d < end && off < d.saturating_add(*l))
        {
            Rc::make_mut(&mut self.regions)
                .retain(|(d, _, l)| !(*d < end && off < d.saturating_add(*l)));
        }
    }

    fn add_region(&mut self, dest: usize, src: usize, len: usize) {
        let entry = (dest, src, len);
        if self.regions.contains(&entry) {
            return;
        }
        let regions = Rc::make_mut(&mut self.regions);
        if regions.len() >= MAX_REGIONS {
            regions.remove(0);
        }
        regions.push(entry);
    }

    fn write_bytes(&mut self, off: usize, data: &[AByte]) {
        if off >= MAX_AMEM || data.is_empty() {
            return;
        }
        let end = off.saturating_add(data.len()).min(MAX_AMEM);
        let v = Rc::make_mut(&mut self.bytes);
        if v.len() < end {
            v.resize(end, AByte::Untouched);
        }
        for (i, b) in data.iter().enumerate() {
            if off + i < end {
                v[off + i] = *b;
            }
        }
    }
    fn store_word(&mut self, off: usize, val: AVal) {
        if off.checked_add(32).is_none_or(|end| end > MAX_AMEM) {
            return;
        }
        self.drop_overlapping_regions(off, 32);
        let w = Rc::make_mut(&mut self.words);
        let lo = off.saturating_sub(31) as u32;
        let keys: Vec<u32> = w.range(lo..=(off as u32 + 31)).map(|(k, _)| *k).collect();
        for k in keys {
            w.remove(&k);
        }
        w.insert(off as u32, val);
        match val.konst() {
            Some(c) => {
                let b = c.to_be_bytes();
                let mut data = [AByte::Untouched; 32];
                for (dst, src) in data.iter_mut().zip(b.iter()) {
                    *dst = AByte::Byte(*src);
                }
                self.write_bytes(off, &data);
            }
            None => self.write_bytes(off, &[AByte::Unknown; 32]),
        }
    }
    fn store_byte(&mut self, off: usize, val: Option<u8>) {
        if off >= MAX_AMEM {
            return;
        }
        self.drop_overlapping_regions(off, 1);
        let w = Rc::make_mut(&mut self.words);
        let lo = off.saturating_sub(31) as u32;
        let keys: Vec<u32> = w.range(lo..=(off as u32)).map(|(k, _)| *k).collect();
        for k in keys {
            w.remove(&k);
        }
        let b = val.map_or(AByte::Unknown, AByte::Byte);
        self.write_bytes(off, &[b]);
    }
    fn clear(&mut self, off: usize, len: usize) {
        if off >= MAX_AMEM || len == 0 {
            return;
        }
        self.forget(off, len);
        let end = off.saturating_add(len).min(MAX_AMEM);
        self.drop_overlapping_regions(off, end - off);
        let w = Rc::make_mut(&mut self.words);
        let lo = off.saturating_sub(31) as u32;
        let keys: Vec<u32> = w.range(lo..end as u32).map(|(k, _)| *k).collect();
        for k in keys {
            w.remove(&k);
        }
        let v = Rc::make_mut(&mut self.bytes);
        let limit = end.min(v.len());
        for item in &mut v[off.min(limit)..limit] {
            *item = AByte::Unknown;
        }
    }
    fn load_word(&self, off: usize, zero_unwritten: bool) -> Loaded {
        if off.checked_add(32).is_none_or(|end| end > MAX_AMEM) {
            return Loaded::Unknown;
        }
        if let Some(v) = self.words.get(&(off as u32)) {
            return Loaded::Val(*v);
        }
        let mut buf = [0u8; 32];
        let mut all_known = true;
        let mut any_known = false;
        let mut any_unknown = false;
        for (i, out) in buf.iter_mut().enumerate() {
            match self.bytes.get(off + i).copied().unwrap_or(AByte::Untouched) {
                AByte::Byte(b) => {
                    *out = b;
                    any_known = true;
                }
                AByte::Unknown => {
                    all_known = false;
                    any_unknown = true;
                }
                AByte::Untouched => {
                    all_known = false;
                }
            }
        }
        if all_known {
            return Loaded::Val(AVal::Const(U256::from_be_bytes(&buf)));
        }
        if any_unknown || self.forgotten(off) {
            return Loaded::Unknown;
        }
        if any_known {
            return if zero_unwritten {
                Loaded::Val(AVal::Const(U256::from_be_bytes(&buf)))
            } else {
                Loaded::Unknown
            };
        }
        Loaded::Untouched
    }
}

#[derive(Clone)]
pub struct AState {
    pub stack: Vec<AVal>,
    pub consumed: u16,
    mem: AMem,
    tstorage: Rc<BTreeMap<U256, AVal>>,
    pub root: bool,
}

impl Default for AState {
    fn default() -> Self {
        Self::new()
    }
}

impl AState {
    pub fn new() -> AState {
        AState {
            stack: Vec::new(),
            consumed: 0,
            mem: AMem::new(),
            tstorage: Rc::new(BTreeMap::new()),
            root: false,
        }
    }
    pub fn root() -> AState {
        AState {
            stack: Vec::new(),
            consumed: 0,
            mem: AMem::new(),
            tstorage: Rc::new(BTreeMap::new()),
            root: true,
        }
    }
    pub fn underflowed(&self) -> bool {
        self.root && self.consumed > 0
    }
    fn pop(&mut self) -> AVal {
        match self.stack.pop() {
            Some(v) => v,
            None => {
                if self.consumed >= 1023 {
                    return AVal::Unk;
                }
                let v = AVal::Slot(self.consumed);
                self.consumed += 1;
                v
            }
        }
    }
    fn peek(&mut self, n: usize) -> AVal {
        while self.stack.len() < n {
            if self.consumed >= 1023 {
                return AVal::Unk;
            }
            self.stack.insert(0, AVal::Slot(self.consumed));
            self.consumed += 1;
        }
        self.stack[self.stack.len() - n]
    }
    fn push(&mut self, v: AVal) {
        if self.stack.len() < 1024 {
            self.stack.push(v);
        }
    }
    pub fn at(&mut self, i: usize) -> AVal {
        self.peek(i + 1)
    }

    fn sig(&self, prog: &Program) -> Sig {
        let mut items = Vec::new();
        for (i, v) in self.stack.iter().rev().enumerate() {
            match v {
                AVal::Const(c) | AVal::Pc(c) => {
                    if let Some(pc) = c.as_usize() {
                        if prog.jumpdests.contains(&pc) {
                            items.push((i as u16, SigVal::Jd(pc as u32)));
                        }
                    }
                }
                AVal::Slot(s) => items.push((i as u16, SigVal::Slot(*s))),
                AVal::Mem(m) => items.push((i as u16, SigVal::Mem(*m))),
                _ => {}
            }
        }
        let mut mem = Vec::new();
        for (o, v) in self.mem.words.iter() {
            match v {
                AVal::Const(c) | AVal::Pc(c) => {
                    if let Some(pc) = c.as_usize() {
                        if prog.jumpdests.contains(&pc) && matches!(v, AVal::Pc(_)) {
                            mem.push((*o, SigVal::Jd(pc as u32)));
                        }
                    }
                }
                AVal::Slot(s) => mem.push((*o, SigVal::Slot(*s))),
                AVal::Mem(m) => mem.push((*o, SigVal::Mem(*m))),
                _ => {}
            }
        }
        Sig { items, mem }
    }
}

impl std::fmt::Debug for AState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "AState(stack={:?}, consumed={})",
            self.stack, self.consumed
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum SigVal {
    Jd(u32),
    Slot(u16),
    Mem(u32),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Sig {
    items: Vec<(u16, SigVal)>,
    mem: Vec<(u32, SigVal)>,
}

impl Sig {
    fn same_code_shape(&self, other: &Sig, loose: bool) -> bool {
        let code = |s: &Sig| -> Vec<(u16, SigVal)> {
            s.items
                .iter()
                .filter(|(_, v)| !matches!(v, SigVal::Slot(_)))
                .copied()
                .collect()
        };
        let mem = |s: &Sig| -> Vec<(u32, SigVal)> {
            s.mem
                .iter()
                .filter(|(_, v)| !matches!(v, SigVal::Slot(_)))
                .filter(|(_, v)| !(loose && matches!(v, SigVal::Mem(_))))
                .copied()
                .collect()
        };
        mem(self) == mem(other) && code(self) == code(other)
    }
}

#[derive(Clone, Debug)]
pub enum Flow {
    Jump(Vec<usize>),
    Branch {
        targets: Vec<usize>,
        fallthrough: Option<usize>,
    },
    Return(AVal),
    Fallthrough(usize),
    Halt,
    BranchUnresolved {
        fallthrough: Option<usize>,
    },
}

// Orphan units ignore computed jumps.
// Otherwise each unreachable handler of a jump table re-explores the whole program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComputedJumps {
    Follow,
    Ignore,
}

#[derive(Debug)]
pub struct BlockExit {
    pub state: AState,
    pub flow: Flow,
    pub mem_written: Vec<u32>,
    pub mem_clobbered: bool,
    tstorage_clobbered: bool,
}

fn record_written(mem_written: &mut Vec<u32>, mem_clobbered: &mut bool, off: usize, len: usize) {
    if len == 0 || off >= MAX_AMEM {
        return;
    }
    let end = off.saturating_add(len).min(MAX_AMEM);
    if end - off > 256 {
        *mem_clobbered = true;
        return;
    }
    let mut at = off & !31;
    let last = (end - 1) & !31;
    while at <= last {
        mem_written.push(at as u32);
        at += 32;
    }
}

fn fold_const2(o: u8, a: U256, b: U256) -> Option<U256> {
    Some(match o {
        op::AND => a & b,
        op::OR => a | b,
        op::XOR => a ^ b,
        op::SHL => {
            if a >= U256::from_u64(256) {
                U256::ZERO
            } else {
                b << a.low_u64() as u32
            }
        }
        op::SHR => {
            if a >= U256::from_u64(256) {
                U256::ZERO
            } else {
                b >> a.low_u64() as u32
            }
        }
        op::BYTE => U256::byte(a, b),
        op::DIV if b.is_power_of_two() => a / b,
        op::MUL if b.is_power_of_two() || a.is_power_of_two() => a.wrapping_mul(b),
        op::EXP if a == U256::from_u64(2) => a.pow(b),
        _ => return None,
    })
}

fn to_usize(v: AVal) -> Option<usize> {
    v.konst().and_then(|c| c.as_usize())
}

/* A block is walked with every branch taken, whatever its test, and with only those
numbers kept that could be a place to jump to. That is wrong for one kind of loop: one
that pushes a value each time round and counts in memory how often, which is how old
Vyper hands back a fixed array. Taken both ways each time, it ends with every number of
values on the stack. A block marked as counted keeps its sums and follows a test whose
outcome it knows, so such a loop ends once, where it does. */
pub fn exec_block(prog: &Program, b: &Block, state: &AState, counted: bool) -> BlockExit {
    let mut st = state.clone();
    let mut mem_written = Vec::new();
    let mut mem_clobbered = false;
    let mut tstorage_clobbered = false;
    let mut flow: Option<Flow> = None;
    let insns = prog.block_insns(b);
    for ins in insns {
        let o = op::read(ins.opcode);
        match o {
            _ if op::is_push(o) => st.push(AVal::Const(ins.imm.unwrap_or(U256::ZERO))),
            _ if op::is_dup(o) => {
                let n = (o - 0x7f) as usize;
                let v = st.peek(n);
                st.push(v);
            }
            _ if op::is_swap(o) => {
                let n = (o - 0x8f) as usize;
                st.peek(n + 1);
                let l = st.stack.len();
                // peek stops filling a stack that has already taken its limit of unknowns.
                if l > n {
                    st.stack.swap(l - 1, l - 1 - n);
                }
            }
            op::POP => {
                st.pop();
            }
            op::JUMPDEST => {}
            op::PC => st.push(AVal::Pc(U256::from(ins.pc))),
            op::JUMP => {
                let t = st.pop();
                flow = Some(match t {
                    AVal::Const(c) | AVal::Pc(c) => {
                        match c.as_usize().and_then(|pc| prog.target_block(pc)) {
                            Some(target) => Flow::Jump(vec![target]),
                            None => Flow::Halt,
                        }
                    }
                    AVal::Table => Flow::Jump(
                        table_targets(prog, &st.mem)
                            .into_iter()
                            .filter_map(|pc| prog.target_block(pc))
                            .collect(),
                    ),
                    AVal::Unk if prog.computed_jumps.contains_key(&b.id) => {
                        Flow::Jump(prog.computed_jumps[&b.id].clone())
                    }
                    v => Flow::Return(v),
                });
                break;
            }
            op::JUMPI => {
                let t = st.pop();
                let cond = st.pop();
                let fallthrough = prog.next_block(b.id);
                let known = cond.konst().filter(|_| counted).map(|c| !c.is_zero());
                let target = t.konst().and_then(|c| c.as_usize());
                if let (Some(taken), Some(pc)) = (known, target) {
                    let targets = prog.target_block(pc).filter(|_| taken);
                    flow = Some(Flow::Branch {
                        targets: targets.into_iter().collect(),
                        fallthrough: fallthrough.filter(|_| !taken),
                    });
                    break;
                }
                flow = Some(match t {
                    AVal::Const(c) | AVal::Pc(c) => Flow::Branch {
                        targets: c
                            .as_usize()
                            .and_then(|pc| prog.target_block(pc))
                            .into_iter()
                            .collect(),
                        fallthrough,
                    },
                    AVal::Table => Flow::Branch {
                        targets: table_targets(prog, &st.mem)
                            .into_iter()
                            .filter_map(|pc| prog.target_block(pc))
                            .collect(),
                        fallthrough,
                    },
                    AVal::Unk if prog.computed_jumps.contains_key(&b.id) => Flow::Branch {
                        targets: prog.computed_jumps[&b.id].clone(),
                        fallthrough,
                    },
                    _ => Flow::BranchUnresolved { fallthrough },
                });
                break;
            }
            op::MLOAD => {
                let off = st.pop();
                let zero_unwritten = st.root && !st.mem.clobbered;
                let v = match to_usize(off) {
                    Some(o) if o.checked_add(32).is_some_and(|end| end <= MAX_AMEM) => {
                        match st.mem.load_word(o, zero_unwritten) {
                            Loaded::Val(v) => v,
                            Loaded::Unknown => {
                                if st.mem.region_overlaps(o, 32) {
                                    AVal::Table
                                } else {
                                    AVal::Unk
                                }
                            }
                            Loaded::Untouched => {
                                if st.mem.region_overlaps(o, 32) {
                                    AVal::Table
                                } else if zero_unwritten {
                                    AVal::Const(U256::ZERO)
                                } else if !st.root && o % 32 == 0 {
                                    AVal::Mem(o as u32)
                                } else {
                                    AVal::Unk
                                }
                            }
                        }
                    }
                    Some(o) => {
                        if st.mem.region_overlaps(o, 32) {
                            AVal::Table
                        } else {
                            AVal::Unk
                        }
                    }
                    None => {
                        if st.mem.regions.is_empty() {
                            AVal::Unk
                        } else {
                            AVal::Table
                        }
                    }
                };
                st.push(v);
            }
            op::MSTORE | op::MSTORE8 => {
                let off = st.pop();
                let val = st.pop();
                match to_usize(off) {
                    Some(o) => {
                        if ins.opcode == op::MSTORE {
                            if o.checked_add(32).is_some_and(|end| end <= MAX_AMEM) {
                                st.mem.store_word(o, val);
                                record_written(&mut mem_written, &mut mem_clobbered, o, 32);
                            } else if o < MAX_AMEM {
                                st.mem.clear(o, 32);
                                record_written(&mut mem_written, &mut mem_clobbered, o, 32);
                            }
                        } else if o < MAX_AMEM {
                            st.mem
                                .store_byte(o, val.konst().map(|c| c.to_be_bytes()[31]));
                            record_written(&mut mem_written, &mut mem_clobbered, o, 1);
                        }
                    }
                    None => {
                        st.mem.overwritten();
                        mem_clobbered = true;
                    }
                }
            }
            op::TLOAD => {
                let key = st.pop();
                let v = key
                    .konst()
                    .and_then(|k| st.tstorage.get(&k).copied())
                    .unwrap_or(AVal::Unk);
                st.push(v);
            }
            op::TSTORE => {
                let key = st.pop();
                let val = st.pop();
                tstorage_clobbered = true;
                match key.konst() {
                    Some(k) => {
                        let ts = Rc::make_mut(&mut st.tstorage);
                        if ts.len() >= MAX_TSTORAGE && !ts.contains_key(&k) {
                            ts.clear();
                        }
                        ts.insert(k, val);
                    }
                    None => {
                        if !st.tstorage.is_empty() {
                            Rc::make_mut(&mut st.tstorage).clear();
                        }
                    }
                }
            }
            op::CODECOPY => {
                let dest = st.pop();
                let src = st.pop();
                let len = st.pop();
                match (to_usize(dest), to_usize(src), to_usize(len)) {
                    (Some(d), Some(s), Some(l)) if d < MAX_AMEM && l <= MAX_AMEM => {
                        let data: Vec<AByte> = (0..l)
                            .map(|i| {
                                AByte::Byte(
                                    s.checked_add(i)
                                        .and_then(|p| prog.code.get(p).copied())
                                        .unwrap_or(0),
                                )
                            })
                            .collect();
                        st.mem.clear(d, l);
                        st.mem.write_bytes(d, &data);
                        if s < prog.code.len() && l >= 2 {
                            st.mem.add_region(d, s, l);
                        }
                        record_written(&mut mem_written, &mut mem_clobbered, d, l);
                    }
                    (Some(d), _, Some(l)) => {
                        st.mem.clear(d, l);
                        record_written(&mut mem_written, &mut mem_clobbered, d, l);
                    }
                    _ => {
                        st.mem.overwritten();
                        mem_clobbered = true;
                    }
                }
            }
            op::CALLDATACOPY | op::RETURNDATACOPY | op::MCOPY | op::EXTCODECOPY => {
                if o == op::EXTCODECOPY {
                    st.pop();
                }
                let dest = st.pop();
                let _src = st.pop();
                let len = st.pop();
                match (to_usize(dest), to_usize(len)) {
                    (Some(d), Some(l)) => {
                        st.mem.clear(d, l);
                        record_written(&mut mem_written, &mut mem_clobbered, d, l);
                    }
                    _ => {
                        st.mem.overwritten();
                        mem_clobbered = true;
                    }
                }
            }
            op::CALL | op::CALLCODE | op::DELEGATECALL | op::STATICCALL | op::CALLTOKEN => {
                let n = match o {
                    op::CALLTOKEN => 8,
                    op::CALL | op::CALLCODE => 7,
                    _ => 6,
                };
                let mut args = Vec::new();
                for _ in 0..n {
                    args.push(st.pop());
                }
                let out_off = args[n - 2];
                let out_len = args[n - 1];
                match (to_usize(out_off), to_usize(out_len)) {
                    (Some(d), Some(l)) => {
                        st.mem.clear(d, l);
                        record_written(&mut mem_written, &mut mem_clobbered, d, l);
                    }
                    _ => {
                        st.mem.overwritten();
                        mem_clobbered = true;
                    }
                }
                if o != op::STATICCALL {
                    if !st.tstorage.is_empty() {
                        Rc::make_mut(&mut st.tstorage).clear();
                    }
                    tstorage_clobbered = true;
                }
                st.push(AVal::Unk);
            }
            _ => {
                let info = op::info(o);
                let (pops, pushes) = info
                    .map(|i| (i.pops as usize, i.pushes as usize))
                    .unwrap_or((0, 0));
                let mut args = Vec::with_capacity(pops);
                for _ in 0..pops {
                    args.push(st.pop());
                }
                if matches!(o, op::CREATE | op::CREATE2) {
                    if !st.tstorage.is_empty() {
                        Rc::make_mut(&mut st.tstorage).clear();
                    }
                    tstorage_clobbered = true;
                }
                if pushes == 1 {
                    let v = match (pops, o) {
                        (2, _) => match (args[0], args[1]) {
                            (AVal::Pc(a), AVal::Const(b))
                            | (AVal::Const(a), AVal::Pc(b))
                            | (AVal::Pc(a), AVal::Pc(b))
                                if matches!(o, op::ADD | op::SUB) =>
                            {
                                AVal::Pc(if o == op::ADD {
                                    a.wrapping_add(b)
                                } else {
                                    a.wrapping_sub(b)
                                })
                            }
                            (AVal::Const(a), AVal::Const(b))
                                if counted && matches!(o, op::GT | op::LT | op::EQ) =>
                            {
                                let holds = match o {
                                    op::GT => a > b,
                                    op::LT => a < b,
                                    _ => a == b,
                                };
                                AVal::Const(U256::from_u64(u64::from(holds)))
                            }
                            (AVal::Const(a), AVal::Const(b)) if matches!(o, op::ADD | op::SUB) => {
                                let r = if o == op::ADD {
                                    a.wrapping_add(b)
                                } else {
                                    a.wrapping_sub(b)
                                };
                                if counted
                                    || r.as_usize().is_some_and(|pc| prog.jumpdests.contains(&pc))
                                {
                                    AVal::Const(r)
                                } else {
                                    AVal::Unk
                                }
                            }
                            (AVal::Const(a), AVal::Const(b)) => {
                                fold_const2(o, a, b).map(AVal::Const).unwrap_or(AVal::Unk)
                            }
                            (AVal::Table, _) | (_, AVal::Table)
                                if matches!(
                                    o,
                                    op::AND
                                        | op::OR
                                        | op::XOR
                                        | op::SHL
                                        | op::SHR
                                        | op::SAR
                                        | op::BYTE
                                        | op::DIV
                                        | op::MOD
                                        | op::ADD
                                        | op::SUB
                                        | op::MUL
                                ) =>
                            {
                                AVal::Table
                            }
                            _ => AVal::Unk,
                        },
                        (1, op::CLZ) => match args[0] {
                            AVal::Const(a) => {
                                AVal::Const(U256::from_u64(u64::from(a.leading_zeros())))
                            }
                            _ => AVal::Unk,
                        },
                        (1, op::ISZERO) => match args[0] {
                            AVal::Const(a) if counted => {
                                AVal::Const(U256::from_u64(u64::from(a.is_zero())))
                            }
                            _ => AVal::Unk,
                        },
                        (1, op::NOT) => match args[0] {
                            AVal::Const(a) => AVal::Const(!a),
                            AVal::Table => AVal::Table,
                            _ => AVal::Unk,
                        },
                        _ => AVal::Unk,
                    };
                    st.push(v);
                }
                if op::is_halt(o) {
                    flow = Some(Flow::Halt);
                    break;
                }
            }
        }
    }
    let flow = flow.unwrap_or_else(|| match prog.next_block(b.id) {
        Some(nb) => Flow::Fallthrough(nb),
        None => Flow::Halt,
    });
    BlockExit {
        state: st,
        flow,
        mem_written,
        mem_clobbered,
        tstorage_clobbered,
    }
}

fn table_targets(prog: &Program, mem: &AMem) -> Vec<usize> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for &(_, src, len) in mem.regions.iter() {
        let end = src.saturating_add(len).min(prog.code.len());
        if end.saturating_sub(src) < 2 {
            continue;
        }
        for i in src..end - 1 {
            let pc = ((prog.code[i] as usize) << 8) | prog.code[i + 1] as usize;
            if prog.jumpdests.contains(&pc) && seen.insert(pc) {
                out.push(pc);
            }
        }
        if out.len() > 4096 {
            break;
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Exit {
    pub via: AVal,
    pub consumed: u16,
    pub pushed: Vec<AVal>,
}

#[derive(Clone, Debug, Default)]
pub struct Summary {
    pub exits: Vec<Exit>,
    pub may_halt: bool,
    pub unresolved: bool,
    pub mem_written: Vec<u32>,
    pub mem_clobbered: bool,
    pub blocks: Vec<usize>,
    tstorage_clobbered: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Memo {
    Pending,
    Provisional(u32),
    Complete,
}

pub struct Analysis<'a> {
    pub prog: &'a Program,
    summaries: RefCell<Vec<Summary>>,
    memo: RefCell<Vec<Option<Memo>>>,
    stack_depth: RefCell<usize>,
    pub call_targets: RefCell<HashSet<usize>>,
    pub steps: RefCell<usize>,
    pub budget_exhausted: RefCell<bool>,
    abandoned: RefCell<HashSet<usize>>,
    // Blocks of a loop that changes how much is on the stack, walked by count.
    counted: RefCell<HashSet<usize>>,
    // The blocks being walked on their own, outermost first, each with the height of
    // stack it was reached at, and that height for the next one asked for.
    chain: RefCell<Vec<(usize, i64, Vec<usize>)>>,
    level: Cell<i64>,
    // The blocks walked on the way to the next one asked for.
    way: RefCell<Vec<usize>>,
    // A summary that waits on another is worked out again only once one has changed.
    // In cells because summary() takes &self and calls itself while these are read.
    changes: Cell<u64>,
    worked_out_at: RefCell<Vec<u64>>,
}

const MAX_EXITS: usize = 24;
const MAX_ORPHAN_NODES: usize = 60_000;
// Loops that push or pop a stack entry per iteration would make a node per iteration.
// How much a counted block has taken from under the stack, and the numbers in memory
// and on the stack, which tell one round of its loop from the next.
type Round = (u16, Vec<(u32, U256)>, Vec<Option<U256>>);
const MAX_BLOCK_CONTEXTS: usize = 12;
// shortcut: a counted loop is followed for this many rounds, raise it for longer arrays
const MAX_COUNTED_ROUNDS: usize = 512;
const MAX_REWALKS: usize = 8;
const MAX_WALK_NODES: usize = 6000;
const MAX_STEPS: usize = 3_000_000;
// A summary frame is large in a debug build. This depth has to fit a 2 MiB thread stack.
const MAX_RECURSION: usize = 200;
const MAX_PROVISIONAL_RECOMPUTES: u32 = 6;

fn resolve(v: AVal, st: &mut AState) -> AVal {
    match v {
        AVal::Slot(i) => st.at(i as usize),
        AVal::Mem(o) => {
            let zero_unwritten = st.root && !st.mem.clobbered;
            match st.mem.load_word(o as usize, zero_unwritten) {
                Loaded::Val(x) => x,
                Loaded::Unknown => AVal::Unk,
                Loaded::Untouched => {
                    if zero_unwritten {
                        AVal::Const(U256::ZERO)
                    } else if !st.root {
                        AVal::Mem(o)
                    } else {
                        AVal::Unk
                    }
                }
            }
        }
        other => other,
    }
}

fn apply_exit(ex: &Exit, st: &mut AState) {
    let mut pre = st.clone();
    let resolved: Vec<AVal> = ex.pushed.iter().map(|v| resolve(*v, &mut pre)).collect();
    *st = pre;
    for _ in 0..ex.consumed {
        st.pop();
    }
    for v in resolved {
        st.push(v);
    }
}

fn join_vals(a: AVal, b: AVal) -> AVal {
    if a == b {
        a
    } else {
        AVal::Unk
    }
}

fn add_exit(exits: &mut Vec<Exit>, ex: Exit) -> bool {
    for e in exits.iter_mut() {
        if e.via == ex.via && e.consumed == ex.consumed && e.pushed.len() == ex.pushed.len() {
            let mut changed = false;
            for (x, y) in e.pushed.iter_mut().zip(&ex.pushed) {
                let j = join_vals(*x, *y);
                if j != *x {
                    *x = j;
                    changed = true;
                }
            }
            return changed;
        }
    }
    if exits.len() >= MAX_EXITS {
        return false;
    }
    exits.push(ex);
    true
}

impl<'a> Analysis<'a> {
    pub fn new(prog: &'a Program) -> Analysis<'a> {
        Analysis {
            prog,
            summaries: RefCell::new(vec![Summary::default(); prog.blocks.len()]),
            memo: RefCell::new(vec![None; prog.blocks.len()]),
            stack_depth: RefCell::new(0),
            call_targets: RefCell::new(HashSet::new()),
            steps: RefCell::new(0),
            budget_exhausted: RefCell::new(false),
            abandoned: RefCell::default(),
            counted: RefCell::default(),
            chain: RefCell::default(),
            level: Cell::new(0),
            way: RefCell::default(),
            changes: Cell::new(0),
            worked_out_at: RefCell::new(vec![0; prog.blocks.len()]),
        }
    }

    fn round(&self, block: usize, st: &AState) -> Round {
        // The numbers on the stack and in memory are what a counted block decides its
        // tests by, so two states that differ in one are two rounds.
        let number = |(at, v): (&u32, &AVal)| Some((*at, v.konst()?));
        match self.counted.borrow().contains(&block) {
            true => {
                let held = st.mem.words.iter().filter_map(number).collect();
                (
                    st.consumed,
                    held,
                    st.stack.iter().map(AVal::konst).collect(),
                )
            }
            false => (0, Vec::new(), Vec::new()),
        }
    }

    pub fn summary(&self, b: usize) -> Summary {
        let m = self.memo.borrow()[b];
        match m {
            Some(Memo::Complete) | Some(Memo::Pending) => {
                return self.summaries.borrow()[b].clone()
            }
            Some(Memo::Provisional(n)) if n >= MAX_PROVISIONAL_RECOMPUTES => {
                return self.summaries.borrow()[b].clone()
            }
            /* A summary that waited on another is worked out again once something has
            changed. Asked again before anything has, it would come out the same and use
            up one of its few tries: an inner loop asked for by every block of its body
            ran out of them before the outer loop it waits on had its first exit. */
            Some(Memo::Provisional(_)) if self.worked_out_at.borrow()[b] == self.changes.get() => {
                return self.summaries.borrow()[b].clone()
            }
            _ => {}
        }
        if *self.stack_depth.borrow() > MAX_RECURSION || *self.steps.borrow() > MAX_STEPS {
            *self.budget_exhausted.borrow_mut() = true;
            return self.summaries.borrow()[b].clone();
        }
        let prev_memo = m;
        self.memo.borrow_mut()[b] = Some(Memo::Pending);
        let way = self.way.take();
        self.chain
            .borrow_mut()
            .push((b, self.level.replace(0), way));
        *self.stack_depth.borrow_mut() += 1;
        let mut iterations = 0;
        let mut depends_on_pending = false;
        loop {
            iterations += 1;
            let (summary, dep) = self.walk_summary(b);
            depends_on_pending |= dep;
            let changed = {
                let mut s = self.summaries.borrow_mut();
                let old = &s[b];
                let changed = old.exits != summary.exits
                    || old.may_halt != summary.may_halt
                    || old.unresolved != summary.unresolved
                    || old.mem_clobbered != summary.mem_clobbered
                    || old.mem_written != summary.mem_written
                    || old.blocks != summary.blocks
                    || old.tstorage_clobbered != summary.tstorage_clobbered;
                s[b] = summary;
                changed
            };
            if changed {
                self.changes.set(self.changes.get() + 1);
            }
            if !changed || !dep || iterations >= 8 {
                break;
            }
        }
        *self.stack_depth.borrow_mut() -= 1;
        self.chain.borrow_mut().pop();
        let new_memo = if depends_on_pending {
            let n = match prev_memo {
                Some(Memo::Provisional(n)) => n + 1,
                _ => 0,
            };
            Memo::Provisional(n)
        } else {
            Memo::Complete
        };
        self.memo.borrow_mut()[b] = Some(new_memo);
        self.worked_out_at.borrow_mut()[b] = self.changes.get();
        self.summaries.borrow()[b].clone()
    }

    fn is_pending(&self, b: usize) -> bool {
        matches!(self.memo.borrow()[b], Some(Memo::Pending))
    }

    /* A loop marked on a walk was walked the old way before it was. What holds it is
    walked again, now with the loop as part of it. Each further walk needs a block newly
    marked, and hostile code is not given more than a few. */
    fn walk_summary(&self, b: usize) -> (Summary, bool) {
        let mut walked = self.walk_once(b);
        for _ in 0..MAX_REWALKS {
            let counted = self.counted.borrow().len();
            if counted == walked.2 {
                break;
            }
            walked = self.walk_once(b);
        }
        (walked.0, walked.1)
    }

    fn walk_once(&self, b: usize) -> (Summary, bool, usize) {
        let prog = self.prog;
        let mut summary = Summary::default();
        let mut depends_on_pending = false;
        let mut seen: HashMap<(usize, Sig, Round), ()> = HashMap::new();
        let mut blocks_seen: HashSet<usize> = HashSet::new();
        let mut per_block: HashMap<usize, usize> = HashMap::new();
        let mut work: VecDeque<(usize, AState)> = VecDeque::new();
        work.push_back((b, AState::new()));
        let mut mem_written: HashSet<u32> = HashSet::new();
        let counted_before = self.counted.borrow().len();
        let base = self.chain.borrow().last().map_or(0, |(_, level, _)| *level);
        // The block each block of this walk was reached from.
        let mut reached: HashMap<usize, usize> = HashMap::new();
        while let Some((blk, st)) = work.pop_front() {
            *self.steps.borrow_mut() += 1;
            crate::clock::check();
            if seen.len() > MAX_WALK_NODES || *self.steps.borrow() > MAX_STEPS {
                *self.budget_exhausted.borrow_mut() = true;
                summary.unresolved = true;
                break;
            }
            let key = (blk, st.sig(prog), self.round(blk, &st));
            if seen.contains_key(&key) {
                continue;
            }
            let cnt = per_block.entry(blk).or_insert(0);
            let rounds = match self.counted.borrow().contains(&blk) {
                true => MAX_COUNTED_ROUNDS,
                false => MAX_BLOCK_CONTEXTS,
            };
            if *cnt >= rounds {
                continue;
            }
            *cnt += 1;
            seen.insert(key, ());
            blocks_seen.insert(blk);
            let counted = self.counted.borrow().contains(&blk);
            let exit = exec_block(prog, &prog.blocks[blk], &st, counted);
            mem_written.extend(exit.mem_written.iter().copied());
            summary.mem_clobbered |= exit.mem_clobbered;
            summary.tstorage_clobbered |= exit.tstorage_clobbered;
            let st = exit.state;
            let follow_consts = |targets: &[usize],
                                 st: &AState,
                                 work: &mut VecDeque<(usize, AState)>,
                                 summary: &mut Summary,
                                 depends: &mut bool,
                                 mem_written: &mut HashSet<u32>| {
                for &t in targets {
                    if self.counted.borrow().contains(&t) {
                        work.push_back((t, st.clone()));
                        continue;
                    }
                    /* A jump back to a block this walk came through closes a loop. Where
                    the stack is then higher or lower than it was there, the loop pushes
                    or pops each time round, and its blocks are marked. A function that
                    calls itself also comes back higher, with the place to return to
                    among what it pushed, and is left alone. */
                    let now = base + st.stack.len() as i64 - i64::from(st.consumed);
                    let before = self
                        .chain
                        .borrow()
                        .iter()
                        .rposition(|(blk, _, _)| *blk == t);
                    let mut way = vec![blk];
                    while let Some(from) = reached
                        .get(way.last().unwrap_or(&b))
                        .filter(|_| way.len() < 64)
                    {
                        way.push(*from);
                    }
                    if let Some(at) = before {
                        let was = self.chain.borrow()[at].1;
                        let pushed = st.stack.iter().rev().take((now - was).max(0) as usize);
                        let place = |v: &AVal| {
                            let pc = v.konst().and_then(|c| c.as_usize());
                            pc.is_some_and(|pc| prog.jumpdests.contains(&pc))
                        };
                        if now != was && !pushed.clone().any(place) {
                            let chain = self.chain.borrow();
                            let mut counted = self.counted.borrow_mut();
                            counted.extend(chain[at..].iter().map(|(blk, _, _)| *blk));
                            counted
                                .extend(chain[at + 1..].iter().flat_map(|(_, _, way)| way.clone()));
                            counted.extend(way.iter().copied());
                        }
                    }
                    *self.way.borrow_mut() = way;
                    self.level.set(now);
                    if t == b {
                        *depends = true;
                        let cur = self.summaries.borrow()[b].clone();
                        for ex in &cur.exits {
                            let mut s2 = st.clone();
                            let via = resolve(ex.via, &mut s2);
                            apply_exit(ex, &mut s2);
                            self.record_exit(summary, via, &s2, work);
                        }
                        summary.may_halt |= cur.may_halt;
                        continue;
                    }
                    if self.is_pending(t) {
                        *depends = true;
                    }
                    let sub = self.summary(t);
                    if matches!(
                        self.memo.borrow()[t],
                        Some(Memo::Pending) | Some(Memo::Provisional(_))
                    ) {
                        *depends = true;
                    }
                    summary.may_halt |= sub.may_halt;
                    summary.unresolved |= sub.unresolved;
                    summary.mem_clobbered |= sub.mem_clobbered;
                    summary.tstorage_clobbered |= sub.tstorage_clobbered;
                    mem_written.extend(sub.mem_written.iter().copied());
                    for ex in &sub.exits {
                        let mut s2 = st.clone();
                        let via = resolve(ex.via, &mut s2);
                        apply_exit(ex, &mut s2);
                        for &o in &sub.mem_written {
                            s2.mem.clear(o as usize, 32);
                        }
                        if sub.mem_clobbered {
                            s2.mem.overwritten();
                        }
                        if sub.tstorage_clobbered && !s2.tstorage.is_empty() {
                            Rc::make_mut(&mut s2.tstorage).clear();
                        }
                        if let Some(pc) = to_usize(via) {
                            if let Some(cb) = prog.target_block(pc) {
                                self.call_targets.borrow_mut().insert(t);
                                work.push_back((cb, s2));
                            }
                        } else {
                            self.record_exit(summary, via, &s2, work);
                        }
                    }
                }
            };
            let queued = work.len();
            match exit.flow {
                Flow::Jump(ref targets) => follow_consts(
                    targets,
                    &st,
                    &mut work,
                    &mut summary,
                    &mut depends_on_pending,
                    &mut mem_written,
                ),
                Flow::Branch {
                    ref targets,
                    fallthrough,
                } => {
                    follow_consts(
                        targets,
                        &st,
                        &mut work,
                        &mut summary,
                        &mut depends_on_pending,
                        &mut mem_written,
                    );
                    if let Some(f) = fallthrough {
                        work.push_back((f, st.clone()));
                    }
                }
                Flow::Fallthrough(f) => work.push_back((f, st.clone())),
                Flow::Return(v) => {
                    self.record_exit(&mut summary, v, &st, &mut work);
                }
                Flow::BranchUnresolved { fallthrough, .. } => {
                    summary.unresolved = true;
                    if let Some(f) = fallthrough {
                        work.push_back((f, st.clone()));
                    }
                }
                Flow::Halt => summary.may_halt = true,
            }
            for (next, _) in work.iter().skip(queued) {
                reached.entry(*next).or_insert(blk);
            }
        }
        summary.blocks = blocks_seen.into_iter().collect();
        summary.blocks.sort_unstable();
        summary.mem_written = mem_written.into_iter().collect();
        summary.mem_written.sort_unstable();
        (summary, depends_on_pending, counted_before)
    }

    fn record_exit(
        &self,
        summary: &mut Summary,
        via: AVal,
        st: &AState,
        work: &mut VecDeque<(usize, AState)>,
    ) {
        if let Some(pc) = to_usize(via) {
            if let Some(cb) = self.prog.target_block(pc) {
                work.push_back((cb, st.clone()));
            }
            return;
        }
        if via.is_token() {
            /* A word read from memory stands for what the caller left there. After a
            write to a place that is not known, it may be something else. As a place to
            return to it is still trusted. As a value handed back it is not. */
            let held = |v: &AVal| match v {
                AVal::Mem(at) if st.mem.clobbered && *at >= RESERVED => AVal::Unk,
                v => *v,
            };
            add_exit(
                &mut summary.exits,
                Exit {
                    via,
                    consumed: st.consumed,
                    pushed: st.stack.iter().map(held).collect(),
                },
            );
        } else {
            summary.unresolved = true;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Edge {
    Fallthrough,
    Jump,
    True,
    False,
    Return,
}

#[derive(Clone, Debug)]
pub struct CallInfo {
    pub callee: usize,
    pub consumed: u16,
    pub pushed: Vec<AVal>,
    pub ret_slot: Option<u16>,
}

#[derive(Clone, Debug)]
pub struct UNode {
    pub id: usize,
    pub block: usize,
    pub entry: AState,
    pub succs: Vec<(usize, Edge)>,
    pub preds: Vec<usize>,
    pub call: Option<CallInfo>,
    pub returns_via: Option<AVal>,
    pub unresolved: bool,
    pub infeasible: bool,
    pub computed_cut: bool,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub entry_block: usize,
    pub nodes: Vec<UNode>,
    pub entry: usize,
    pub budget_exhausted: bool,
    pub exits: Vec<Exit>,
}

impl Unit {
    // One block alone, with nothing known of where it goes.
    pub fn of_block(block: usize) -> Unit {
        Unit {
            entry_block: block,
            nodes: vec![UNode {
                id: 0,
                block,
                entry: AState::new(),
                succs: vec![],
                preds: vec![],
                call: None,
                returns_via: None,
                unresolved: true,
                infeasible: false,
                computed_cut: false,
            }],
            entry: 0,
            budget_exhausted: false,
            exits: Vec::new(),
        }
    }
}

impl<'a> Analysis<'a> {
    pub fn build_unit(&self, entry_block: usize, entry_state: AState) -> Unit {
        self.build_unit_opts(
            entry_block,
            entry_state,
            ComputedJumps::Follow,
            MAX_WALK_NODES * 4,
        )
    }

    /* A word read from memory the unit did not write stands for what the caller left there.
    Where copies of it sit splits a block into one node per layout, though only a return
    through such a word needs that. Without one, the layouts share a node. */
    pub fn build_unit_opts(
        &self,
        entry_block: usize,
        entry_state: AState,
        computed: ComputedJumps,
        max_nodes: usize,
    ) -> Unit {
        let unit = self.build_unit_shaped(entry_block, &entry_state, computed, max_nodes, true);
        let through = |n: &UNode| matches!(n.returns_via, Some(AVal::Mem(_)));
        match unit.nodes.iter().any(through) {
            true => self.build_unit_shaped(entry_block, &entry_state, computed, max_nodes, false),
            false => unit,
        }
    }

    fn build_unit_shaped(
        &self,
        entry_block: usize,
        entry_state: &AState,
        computed: ComputedJumps,
        max_nodes: usize,
        loose: bool,
    ) -> Unit {
        let follow_computed = computed == ComputedJumps::Follow;
        let prog = self.prog;
        let mut nodes: Vec<UNode> = Vec::new();
        let mut index: HashMap<(usize, Sig, Round), usize> = HashMap::new();
        let mut work: VecDeque<usize> = VecDeque::new();
        let mut budget_exhausted = false;
        let mut per_block: HashMap<usize, Vec<usize>> = HashMap::new();
        let rerun = Cell::new(false);
        let variants: RefCell<HashMap<usize, Vec<AState>>> = RefCell::new(HashMap::new());
        // A node stands for every state that reaches it. A constant the first state held
        // and a later one does not is no longer a constant there, and the node is run
        // again without it. Keeping it sent a computed jump only where the first path led.
        // The states themselves are kept, so such a jump can still be followed for each.
        let join = |id: usize, st: &AState, nodes: &mut Vec<UNode>, work: &mut VecDeque<usize>| {
            let entry = &mut nodes[id].entry;
            let first = entry.clone();
            let shared = entry.stack.len().min(st.stack.len());
            let mut changed = false;
            for depth in 1..=shared {
                let (mine, theirs) = (entry.stack.len() - depth, st.stack.len() - depth);
                let AVal::Const(c) = entry.stack[mine] else {
                    continue;
                };
                let target = c.as_usize().is_some_and(|pc| prog.jumpdests.contains(&pc));
                if !target && !matches!(st.stack[theirs], AVal::Const(other) if other == c) {
                    entry.stack[mine] = AVal::Unk;
                    changed = true;
                }
            }
            if !entry.tstorage.is_empty() {
                let drop_any = entry
                    .tstorage
                    .iter()
                    .any(|(k, v)| st.tstorage.get(k) != Some(v));
                if drop_any {
                    Rc::make_mut(&mut entry.tstorage).retain(|k, v| st.tstorage.get(k) == Some(v));
                    changed = true;
                }
            }
            let mut variants = variants.borrow_mut();
            if changed || variants.contains_key(&id) {
                let kept = variants.entry(id).or_insert_with(|| vec![first]);
                if kept.len() <= MAX_VARIANTS
                    && !kept
                        .iter()
                        .any(|v| v.stack == st.stack && v.tstorage == st.tstorage)
                {
                    kept.push(st.clone());
                    changed = true;
                }
            }
            if changed {
                rerun.set(true);
                if !work.contains(&id) {
                    work.push_back(id);
                }
            }
            id
        };
        let mut intern = |blk: usize,
                          st: &AState,
                          nodes: &mut Vec<UNode>,
                          index: &mut HashMap<(usize, Sig, Round), usize>,
                          work: &mut VecDeque<usize>|
         -> usize {
            let key = (blk, st.sig(prog), self.round(blk, st));
            if let Some(&id) = index.get(&key) {
                return join(id, st, nodes, work);
            }
            let list = per_block.entry(blk).or_default();
            let height = |a: &AState| a.stack.len() as isize - a.consumed as isize;
            if let Some(&id) = list.iter().find(|id| {
                let existing = &nodes[**id].entry;
                height(existing) == height(st) && existing.sig(prog).same_code_shape(&key.1, loose)
            }) {
                return join(id, st, nodes, work);
            }
            let rounds = match self.counted.borrow().contains(&blk) {
                true => MAX_COUNTED_ROUNDS,
                false => MAX_BLOCK_CONTEXTS,
            };
            if list.len() >= rounds {
                return list[0];
            }
            let id = nodes.len();
            list.push(id);
            nodes.push(UNode {
                id,
                block: blk,
                entry: st.clone(),
                succs: vec![],
                preds: vec![],
                call: None,
                returns_via: None,
                unresolved: false,
                infeasible: false,
                computed_cut: false,
            });
            index.insert(key, id);
            work.push_back(id);
            id
        };
        let entry = intern(entry_block, entry_state, &mut nodes, &mut index, &mut work);
        while let Some(n) = work.pop_front() {
            crate::clock::check();
            if nodes.len() > max_nodes {
                budget_exhausted = true;
                break;
            }
            for (s, _) in std::mem::take(&mut nodes[n].succs) {
                nodes[s].preds.retain(|p| *p != n);
            }
            nodes[n].unresolved = false;
            nodes[n].infeasible = false;
            nodes[n].returns_via = None;
            let blk = nodes[n].block;
            let st = nodes[n].entry.clone();
            let counted = self.counted.borrow().contains(&blk);
            let mut exit = exec_block(prog, &prog.blocks[blk], &st, counted);
            let open = match exit.flow {
                Flow::Return(via) => !via.is_token(),
                Flow::BranchUnresolved { .. } => true,
                _ => false,
            };
            let kept = variants.borrow().get(&n).cloned().unwrap_or_default();
            if open && !kept.is_empty() && kept.len() <= MAX_VARIANTS {
                let flows: Vec<Flow> = kept
                    .iter()
                    .map(|v| exec_block(prog, &prog.blocks[blk], v, counted).flow)
                    .collect();
                let mut all: Vec<usize> = Vec::new();
                let mut after: Option<Option<usize>> = None;
                let mut jumps = 0;
                let mut branches = 0;
                for flow in &flows {
                    match flow {
                        Flow::Jump(targets) => {
                            jumps += 1;
                            all.extend(targets);
                        }
                        Flow::Branch {
                            targets,
                            fallthrough,
                        } => {
                            branches += 1;
                            all.extend(targets);
                            after = Some(*fallthrough);
                        }
                        _ => {}
                    }
                }
                all.sort_unstable();
                all.dedup();
                if jumps == flows.len() {
                    exit.flow = Flow::Jump(all);
                } else if let (true, Some(fallthrough)) = (branches == flows.len(), after) {
                    exit.flow = Flow::Branch {
                        targets: all,
                        fallthrough,
                    };
                }
            }
            let mut cut = false;
            if !follow_computed && prog.computed_jumps.contains_key(&blk) {
                match exit.flow {
                    Flow::Jump(_) => {
                        exit.flow = Flow::Halt;
                        cut = true;
                    }
                    Flow::Branch { fallthrough, .. } => {
                        exit.flow = Flow::Branch {
                            targets: vec![],
                            fallthrough,
                        };
                        cut = true;
                    }
                    _ => {}
                }
            }
            nodes[n].computed_cut = cut;
            let st = exit.state;
            if st.underflowed() {
                nodes[n].infeasible = true;
                continue;
            }
            let mut succs: Vec<(usize, Edge)> = Vec::new();
            let mut resolve_targets =
                |targets: &[usize],
                 kind: Edge,
                 st: &AState,
                 nodes: &mut Vec<UNode>,
                 index: &mut HashMap<(usize, Sig, Round), usize>,
                 work: &mut VecDeque<usize>,
                 succs: &mut Vec<(usize, Edge)>,
                 call: &mut Option<CallInfo>| {
                    for &t in targets {
                        // A counted block is part of what reaches it, never a call.
                        if kind == Edge::Jump && !self.counted.borrow().contains(&t) {
                            let sub = self.summary(t);
                            let mut call_conts: Vec<(usize, Exit, AVal)> = Vec::new();
                            for ex in &sub.exits {
                                let mut s2 = st.clone();
                                let via = resolve(ex.via, &mut s2);
                                if let Some(pc) = to_usize(via) {
                                    if let Some(cb) = prog.target_block(pc) {
                                        call_conts.push((cb, ex.clone(), ex.via));
                                    }
                                }
                            }
                            if !call_conts.is_empty() {
                                let ex0 = &call_conts[0].1;
                                let ret_slot = match call_conts[0].2 {
                                    AVal::Slot(i) => Some(i),
                                    _ => None,
                                };
                                *call = Some(CallInfo {
                                    callee: t,
                                    consumed: ex0.consumed,
                                    pushed: ex0.pushed.clone(),
                                    ret_slot,
                                });
                                for (cb, ex, _) in &call_conts {
                                    let mut s2 = st.clone();
                                    apply_exit(ex, &mut s2);
                                    for &o in &sub.mem_written {
                                        s2.mem.clear(o as usize, 32);
                                    }
                                    if sub.mem_clobbered {
                                        s2.mem.overwritten();
                                    }
                                    if sub.tstorage_clobbered && !s2.tstorage.is_empty() {
                                        Rc::make_mut(&mut s2.tstorage).clear();
                                    }
                                    let id = intern(*cb, &s2, nodes, index, work);
                                    if !succs.contains(&(id, Edge::Return)) {
                                        succs.push((id, Edge::Return));
                                    }
                                }
                                continue;
                            }
                        }
                        let id = intern(t, st, nodes, index, work);
                        if !succs.contains(&(id, kind)) {
                            succs.push((id, kind));
                        }
                    }
                };
            let mut call = None;
            match exit.flow {
                Flow::Jump(ref targets) => {
                    if targets.is_empty() {
                        nodes[n].unresolved = true;
                    }
                    resolve_targets(
                        targets,
                        Edge::Jump,
                        &st,
                        &mut nodes,
                        &mut index,
                        &mut work,
                        &mut succs,
                        &mut call,
                    )
                }
                Flow::Branch {
                    ref targets,
                    fallthrough,
                } => {
                    resolve_targets(
                        targets,
                        Edge::True,
                        &st,
                        &mut nodes,
                        &mut index,
                        &mut work,
                        &mut succs,
                        &mut call,
                    );
                    if let Some(f) = fallthrough {
                        let id = intern(f, &st, &mut nodes, &mut index, &mut work);
                        succs.push((id, Edge::False));
                    }
                }
                Flow::Fallthrough(f) => {
                    let id = intern(f, &st, &mut nodes, &mut index, &mut work);
                    succs.push((id, Edge::Fallthrough));
                }
                Flow::Return(via) => {
                    if let Some(pc) = to_usize(via) {
                        if let Some(cb) = prog.target_block(pc) {
                            let id = intern(cb, &st, &mut nodes, &mut index, &mut work);
                            succs.push((id, Edge::Jump));
                        } else {
                            nodes[n].unresolved = true;
                        }
                    } else if via.is_token() {
                        nodes[n].returns_via = Some(via);
                    } else {
                        nodes[n].unresolved = true;
                    }
                }
                Flow::BranchUnresolved { fallthrough, .. } => {
                    nodes[n].unresolved = true;
                    if let Some(f) = fallthrough {
                        let id = intern(f, &st, &mut nodes, &mut index, &mut work);
                        succs.push((id, Edge::False));
                    }
                }
                /* Where the code stops, the addresses still on the stack are the places it
                would have gone back to. No jump is left to take them. */
                Flow::Halt => {
                    let places = st.stack.iter().filter_map(|v| {
                        let pc = to_usize(*v).filter(|pc| prog.jumpdests.contains(pc))?;
                        prog.target_block(pc)
                    });
                    self.abandoned.borrow_mut().extend(places);
                }
            }
            nodes[n].call = call;
            for (s, _) in &succs {
                if !nodes[*s].preds.contains(&n) {
                    nodes[*s].preds.push(n);
                }
            }
            nodes[n].succs = succs;
        }
        let unit = Unit {
            entry_block,
            nodes,
            entry,
            budget_exhausted,
            exits: Vec::new(),
        };
        // A node that was run again may have left nodes behind that nothing leads to now.
        match rerun.get() {
            true => unit.slice(entry).0,
            false => unit,
        }
    }
}

impl Unit {
    pub fn slice(&self, entry: usize) -> (Unit, HashMap<usize, usize>) {
        let mut order = Vec::new();
        let mut seen = HashSet::new();
        let mut q = VecDeque::new();
        q.push_back(entry);
        while let Some(x) = q.pop_front() {
            if !seen.insert(x) {
                continue;
            }
            order.push(x);
            for (s, _) in &self.nodes[x].succs {
                q.push_back(*s);
            }
        }
        let map: HashMap<usize, usize> = order.iter().enumerate().map(|(i, n)| (*n, i)).collect();
        let mut nodes = Vec::new();
        for &old in &order {
            let mut nd = self.nodes[old].clone();
            nd.id = map[&old];
            nd.succs = nd.succs.iter().map(|(s, k)| (map[s], *k)).collect();
            nd.preds = nd
                .preds
                .iter()
                .filter_map(|p| map.get(p).copied())
                .collect();
            nodes.push(nd);
        }
        (
            Unit {
                entry_block: self.nodes[entry].block,
                nodes,
                entry: 0,
                budget_exhausted: self.budget_exhausted,
                exits: self.exits.clone(),
            },
            map,
        )
    }
}

#[derive(Debug)]
pub struct Recovered {
    pub main: Unit,
    pub functions: BTreeMap<usize, Unit>,
    pub orphans: BTreeMap<usize, Unit>,
    pub dead_returns: BTreeSet<usize>,
    pub unresolved_jumps: Vec<usize>,
    pub budget_exhausted: bool,
}

pub fn recover(prog: &Program, code_end: usize) -> Recovered {
    let an = Analysis::new(prog);
    if prog.blocks.is_empty() {
        return Recovered {
            main: Unit {
                entry_block: 0,
                nodes: vec![],
                entry: 0,
                budget_exhausted: false,
                exits: Vec::new(),
            },
            functions: BTreeMap::new(),
            orphans: BTreeMap::new(),
            dead_returns: BTreeSet::new(),
            unresolved_jumps: vec![],
            budget_exhausted: false,
        };
    }
    let _ = an.summary(0);
    let main = an.build_unit(0, AState::root());
    let mut functions = BTreeMap::new();
    let mut pending: Vec<usize> = an.call_targets.borrow().iter().copied().collect();
    pending.sort_unstable();
    let mut done: HashSet<usize> = HashSet::new();
    while let Some(f) = pending.pop() {
        if !done.insert(f) {
            continue;
        }
        crate::clock::check();
        let unit = an.build_unit(f, AState::new());
        for n in &unit.nodes {
            if let Some(c) = &n.call {
                if !done.contains(&c.callee) {
                    pending.push(c.callee);
                }
            }
        }
        functions.insert(f, unit);
    }
    for n in &main.nodes {
        if let Some(c) = &n.call {
            if !done.contains(&c.callee) {
                done.insert(c.callee);
                let unit = an.build_unit(c.callee, AState::new());
                functions.insert(c.callee, unit);
            }
        }
    }
    for (f, unit) in functions.iter_mut() {
        unit.exits = an.summaries.borrow()[*f].exits.clone();
    }
    let mut covered: HashSet<usize> = HashSet::new();
    for n in &main.nodes {
        covered.insert(n.block);
    }
    for u in functions.values() {
        for n in &u.nodes {
            covered.insert(n.block);
        }
    }
    let mut orphans = BTreeMap::new();
    let mut dead_returns = BTreeSet::new();
    let mut unresolved = Vec::new();
    let mut orphan_nodes = 0usize;
    for b in &prog.blocks {
        if b.start >= code_end {
            break;
        }
        if !covered.contains(&b.id) && b.is_jumpdest {
            if orphan_nodes > MAX_ORPHAN_NODES {
                break;
            }
            let unit =
                an.build_unit_opts(b.id, AState::new(), ComputedJumps::Ignore, MAX_WALK_NODES);
            orphan_nodes += unit.nodes.len();
            /* A helper that never returns leaves the address it was to return to unused.
            Where the code only reached from there does nothing that is seen from outside,
            the rest is code that is reached another way and printed there. */
            let acts = |n: &UNode| {
                let seen = |i: &crate::disasm::Instruction| {
                    matches!(
                        i.opcode,
                        op::SSTORE | op::TSTORE | op::LOG0
                            ..=op::LOG4
                                | op::CALL
                                | op::CALLCODE
                                | op::DELEGATECALL
                                | op::STATICCALL
                                | op::CREATE
                                | op::CREATE2
                                | op::SELFDESTRUCT
                                | op::RETURN
                                | op::REVERT
                    )
                };
                !covered.contains(&n.block)
                    && prog.block_insns(&prog.blocks[n.block]).iter().any(seen)
            };
            if an.abandoned.borrow().contains(&b.id) && !unit.nodes.iter().any(acts) {
                dead_returns.insert(b.id);
            }
            for n in &unit.nodes {
                covered.insert(n.block);
            }
            orphans.insert(b.id, unit);
        }
    }
    for u in std::iter::once(&main)
        .chain(functions.values())
        .chain(orphans.values())
    {
        for n in &u.nodes {
            if n.unresolved {
                unresolved.push(prog.blocks[n.block].end);
            }
        }
    }
    unresolved.sort_unstable();
    unresolved.dedup();
    let budget = *an.budget_exhausted.borrow()
        || main.budget_exhausted
        || functions.values().any(|u| u.budget_exhausted);
    Recovered {
        main,
        functions,
        orphans,
        dead_returns,
        unresolved_jumps: unresolved,
        budget_exhausted: budget,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blocks_end_at_a_branch_and_start_at_a_destination() {
        let code = crate::hex::decode("6001600757005b6002005b00").expect("hex");
        let prog = Program::new(code);
        let starts: Vec<usize> = prog.blocks.iter().map(|b| b.start).collect();
        assert_eq!(starts, vec![0, 5, 6, 10]);
        assert!(prog.blocks[2].is_jumpdest && !prog.blocks[1].is_jumpdest);
        assert_eq!(prog.block_at_pc.get(&6), Some(&2));
    }

    #[test]
    fn tload_tstore_tracking_and_clobbering() {
        // Unwritten TLOAD must not assume zero (transaction-scoped).
        // PUSH1 0; TLOAD; STOP
        let prog = Program::new(crate::hex::decode("60005c00").expect("hex"));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert_eq!(ex.state.stack, vec![AVal::Unk]);

        // Constant-key TSTORE then TLOAD resolves a jump target:
        // pc 0: PUSH1 0x09; PUSH1 0x00; TSTORE; PUSH1 0x00; TLOAD; JUMP (len 9)
        // pc 9: JUMPDEST; STOP
        let prog = Program::new(crate::hex::decode("600960005d60005c565b00").expect("hex"));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert!(matches!(ex.flow, Flow::Jump(ref t) if t == &vec![1]));

        // Dynamic-key TSTORE clears previously cached constant-key transient slots:
        // PUSH1 0x42; PUSH1 0x00; TSTORE; PUSH1 0x01; PUSH1 0x00; CALLDATALOAD; TSTORE; PUSH1 0x00; TLOAD; STOP
        let prog = Program::new(crate::hex::decode("604260005d60016000355d60005c00").expect("hex"));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert_eq!(ex.state.stack, vec![AVal::Unk]);

        // Non-static CALL clears transient storage (reentrancy), while STATICCALL preserves it.
        // STATICCALL (6 args: gas, addr, inOff, inLen, outOff, outLen)
        let static_prog = Program::new(
            crate::hex::decode("604260005d600060006000600060015afa5060005c00").expect("hex"),
        );
        let static_ex = exec_block(&static_prog, &static_prog.blocks[0], &AState::root(), false);
        assert_eq!(
            static_ex.state.stack,
            vec![AVal::Const(U256::from_u64(0x42))]
        );

        // CALL (7 args: gas, addr, val, inOff, inLen, outOff, outLen)
        let call_prog = Program::new(
            crate::hex::decode("604260005d6000600060006000600060015af15060005c00").expect("hex"),
        );
        let call_ex = exec_block(&call_prog, &call_prog.blocks[0], &AState::root(), false);
        assert_eq!(call_ex.state.stack, vec![AVal::Unk]);
    }

    #[test]
    fn overwritten_drops_const_jumpdest_above_reserved_and_raw_bytes() {
        // pc 0: PUSH1 0x0f; PUSH1 0x80; MSTORE (stores JUMPDEST 0x0f at 0x80)
        // pc 5: PUSH1 0x00; PUSH1 0x00; CALLDATALOAD; MSTORE (unknown-offset write -> overwritten)
        // pc 11: PUSH1 0x80; MLOAD; JUMP (must NOT resolve to 0x0f!)
        // pc 15 (0x0f): JUMPDEST; STOP
        let prog =
            Program::new(crate::hex::decode("600f608052600060003552608051565b00").expect("hex"));
        assert!(prog.jumpdests.contains(&0x0f));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert!(matches!(ex.flow, Flow::Return(AVal::Unk)));
    }

    #[test]
    fn unknown_byte_or_unaligned_word_does_not_read_as_zero() {
        // MSTORE8(0x80, calldataload(0)); MLOAD(0x80) -> must be Unk, not Const(0).
        let prog = Program::new(crate::hex::decode("60003560805360805100").expect("hex"));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert_eq!(ex.state.stack, vec![AVal::Unk]);

        // MSTORE(0x80, calldataload(0)); MLOAD(0x81) -> must be Unk, not Const(0).
        let prog2 = Program::new(crate::hex::decode("60003560805260815100").expect("hex"));
        let ex2 = exec_block(&prog2, &prog2.blocks[0], &AState::root(), false);
        assert_eq!(ex2.state.stack, vec![AVal::Unk]);

        // MSTORE(0x80, 0x1122); MLOAD(0x81) on fresh root memory -> exact shifted bytes, not 0.
        let prog3 = Program::new(crate::hex::decode("61112260805260815100").expect("hex"));
        let ex3 = exec_block(&prog3, &prog3.blocks[0], &AState::root(), false);
        assert_eq!(
            ex3.state.stack,
            vec![AVal::Const(U256::from_u64(0x1122) << 8)]
        );
    }

    #[test]
    fn disjoint_mload_after_codecopy_is_not_table_and_table_targets_no_overflow() {
        // CODECOPY(0x200, 0, 4); MLOAD(0x00) -> 0x00 is disjoint from 0x200..0x204 -> Const(0)
        let prog = Program::new(crate::hex::decode("600460006102003960005100").expect("hex"));
        let ex = exec_block(&prog, &prog.blocks[0], &AState::root(), false);
        assert_eq!(ex.state.stack, vec![AVal::Const(U256::ZERO)]);

        // table_targets with wrapping src+len must not panic.
        let mut mem = AMem::new();
        mem.add_region(0, usize::MAX - 1, 16);
        assert!(table_targets(&prog, &mem).is_empty());
    }
}
