use crate::cfg::{Program, Unit};
use crate::expr::{self, ExprId, Node};
use crate::interp::{Host, Machine, Outcome, Rng};
use crate::keccak;
use crate::lift::{Lifter, Stmt, Term};
use crate::opcode as op;
use crate::u256::U256;
use serde::Serialize;
use std::collections::HashMap;

#[derive(Clone, Debug, Default, Serialize)]
pub struct VerifyStats {
    pub blocks: usize,
    pub runs: usize,
    pub agree: usize,
    pub mismatch: usize,
    pub inconclusive: usize,
    pub instructions_total: usize,
    pub instructions_verified: usize,
    pub blocks_verified: usize,
    pub blocks_mismatched: usize,
    pub blocks_inconclusive: usize,
    pub inconclusive_reasons: HashMap<String, usize>,
    pub mismatches: Vec<String>,
}

#[derive(Default)]
struct Accesses {
    // (symbolic base, start, end, is_write)
    ranges: Vec<(Option<ExprId>, u64, u64, bool)>,
}

impl Accesses {
    fn note(&mut self, off: ExprId, start: U256, len: usize, write: bool) {
        if len == 0 {
            return;
        }
        let (base, _) = expr::split_offset(off);
        if let Some(s) = start.as_usize() {
            let s = s as u64;
            self.ranges
                .push((base, s, s.saturating_add(len as u64), write));
        }
    }
    fn note_read(&mut self, off: ExprId, start: U256, len: usize) {
        self.note(off, start, len, false);
    }
    fn note_write(&mut self, off: ExprId, start: U256, len: usize) {
        self.note(off, start, len, true);
    }
    fn aliased(&self) -> bool {
        for (i, a) in self.ranges.iter().enumerate() {
            for b in &self.ranges[i + 1..] {
                if (a.3 || b.3) && a.0 != b.0 && a.1 < b.2 && b.1 < a.2 {
                    return true;
                }
            }
        }
        false
    }
}

struct Eval<'a> {
    host: &'a Host,
    stack0: Vec<U256>,
    vars: HashMap<u32, U256>,
    mem_snapshots: Vec<Vec<u8>>,
    kept: usize,
    stor_snapshots: Vec<HashMap<U256, U256>>,
    tstor_snapshots: Vec<HashMap<U256, U256>>,
    calls: Vec<(bool, Vec<u8>)>,
    creates: Vec<U256>,
    gas_obs: Vec<U256>,
    msize_obs: Vec<U256>,
    gas_rank: HashMap<u32, usize>,
    msize_rank: HashMap<u32, usize>,
    code: &'a [u8],
    returndata: Vec<u8>,
    inconclusive: Option<String>,
}

impl<'a> Eval<'a> {
    // Every write keeps a copy of memory. A block that writes often into a large memory
    // would hold a copy per write, so past this total the run is given up.
    fn keep_memory(&mut self, mem: &[u8]) {
        const MOST: usize = 512 << 20;
        self.kept = self.kept.saturating_add(mem.len());
        if self.kept > MOST {
            self.inconclusive = Some("memory copies too large".into());
            self.mem_snapshots.push(Vec::new());
        } else {
            self.mem_snapshots.push(mem.to_vec());
        }
    }
    fn mem_at(&self, gen: u32) -> &Vec<u8> {
        let i = (gen as usize).min(self.mem_snapshots.len() - 1);
        &self.mem_snapshots[i]
    }
    fn read_word(buf: &[u8], off: U256) -> U256 {
        let mut b = [0u8; 32];
        if let Some(o) = off.as_usize() {
            for (i, out) in b.iter_mut().enumerate() {
                if let Some(x) = buf.get(o.saturating_add(i)) {
                    *out = *x;
                }
            }
        }
        U256::from_be_bytes(&b)
    }
    fn eval(&mut self, e: ExprId, memo: &mut HashMap<ExprId, U256>) -> U256 {
        if let Some(v) = memo.get(&e) {
            return *v;
        }
        let v = match expr::node(e) {
            Node::Const(c) => c,
            Node::Arg(i) => {
                let i = i as usize;
                if i < self.stack0.len() {
                    self.stack0[self.stack0.len() - 1 - i]
                } else {
                    self.inconclusive = Some("stack underflow".into());
                    U256::ZERO
                }
            }
            Node::Env(o, seq) => match o {
                op::ADDRESS => self.host.address,
                op::ORIGIN => self.host.origin,
                op::CALLER => self.host.caller,
                op::CALLVALUE => self.host.callvalue,
                // No tokens come with a call made here, as the machine beside this has it.
                op::CALLTOKENVALUE | op::CALLTOKENID => U256::ZERO,
                op::CALLDATASIZE => U256::from(self.host.calldata.len()),
                op::CODESIZE => U256::from(self.code.len()),
                op::GASPRICE => self.host.gasprice,
                op::RETURNDATASIZE => U256::from(self.returndata.len()),
                op::COINBASE => self.host.coinbase,
                op::TIMESTAMP => self.host.timestamp,
                op::NUMBER => self.host.number,
                op::PREVRANDAO => self.host.prevrandao,
                op::GASLIMIT => self.host.gaslimit,
                op::CHAINID => self.host.chainid,
                op::SELFBALANCE => self.host.selfbalance,
                op::BASEFEE => self.host.basefee,
                op::BLOBBASEFEE => self.host.blobbasefee,
                op::GAS => {
                    let v = self
                        .gas_rank
                        .get(&seq)
                        .and_then(|i| self.gas_obs.get(*i))
                        .copied();
                    v.unwrap_or_else(|| {
                        self.inconclusive = Some("gas observation".into());
                        U256::ZERO
                    })
                }
                op::MSIZE => {
                    let v = self
                        .msize_rank
                        .get(&seq)
                        .and_then(|i| self.msize_obs.get(*i))
                        .copied();
                    v.unwrap_or_else(|| {
                        self.inconclusive = Some("msize observation".into());
                        U256::ZERO
                    })
                }
                _ => {
                    self.inconclusive = Some(format!("env {}", op::name(o)));
                    U256::ZERO
                }
            },
            Node::CallDataLoad(off) => {
                let o = self.eval(off, memo);
                Self::read_word(&self.host.calldata, o)
            }
            Node::MLoad(off, gen) => {
                let o = self.eval(off, memo);
                Self::read_word(self.mem_at(gen), o)
            }
            Node::SLoad(key, transient, sgen) => {
                let k = self.eval(key, memo);
                let snaps = if transient {
                    &self.tstor_snapshots
                } else {
                    &self.stor_snapshots
                };
                let i = (sgen as usize).min(snaps.len() - 1);
                match snaps[i].get(&k) {
                    Some(v) => *v,
                    None => {
                        if transient {
                            U256::ZERO
                        } else {
                            self.host.storage(k)
                        }
                    }
                }
            }
            Node::Keccak(words, tail) => {
                let mut bytes = Vec::new();
                for (i, w) in words.iter().enumerate() {
                    let v = self.eval(*w, memo).to_be_bytes();
                    if tail > 0 && i == words.len() - 1 {
                        bytes.extend_from_slice(&v[32 - tail as usize..]);
                    } else {
                        bytes.extend_from_slice(&v);
                    }
                }
                U256::from_be_bytes(&keccak::keccak256(&bytes))
            }
            Node::KeccakMem(off, len, gen) => {
                let o = self.eval(off, memo);
                let l = self.eval(len, memo);
                let mem = self.mem_at(gen).clone();
                let n = l.as_usize().unwrap_or(usize::MAX);
                if n > (1 << 24) {
                    self.inconclusive = Some("keccak length".into());
                    U256::ZERO
                } else {
                    let mut buf = vec![0u8; n];
                    if let Some(o) = o.as_usize() {
                        for (i, out) in buf.iter_mut().enumerate() {
                            if let Some(x) = mem.get(o.saturating_add(i)) {
                                *out = *x;
                            }
                        }
                    }
                    U256::from_be_bytes(&keccak::keccak256(&buf))
                }
            }
            Node::CallResult(seq) => match self.calls.get(call_index(seq)) {
                Some((ok, _)) => U256::from(*ok),
                None => {
                    self.inconclusive = Some("call result index".into());
                    U256::ZERO
                }
            },
            Node::CreateResult(seq) => match self.creates.get(call_index(seq)) {
                Some(a) => *a,
                None => {
                    self.inconclusive = Some("create result index".into());
                    U256::ZERO
                }
            },
            Node::ReturnData(seq, off) => {
                let o = self.eval(off, memo);
                match self.calls.get(call_index(seq)) {
                    Some((_, data)) => {
                        if o.as_usize().is_none_or(|o| o + 32 > data.len()) {
                            self.inconclusive = Some("returndata shorter than out region".into());
                        }
                        Self::read_word(data, o)
                    }
                    None => {
                        self.inconclusive = Some("returndata index".into());
                        U256::ZERO
                    }
                }
            }
            Node::CopiedWord(kind, src, gen) => {
                let s = self.eval(src, memo);
                match kind {
                    op::CALLDATACOPY => Self::read_word(&self.host.calldata, s),
                    op::CODECOPY => Self::read_word(self.code, s),
                    op::RETURNDATACOPY => Self::read_word(&self.returndata, s),
                    op::MCOPY => Self::read_word(self.mem_at(gen), s),
                    _ => {
                        self.inconclusive = Some("extcodecopy word".into());
                        U256::ZERO
                    }
                }
            }
            Node::Var(id) => match self.vars.get(&id) {
                Some(v) => *v,
                None => {
                    self.inconclusive = Some("unexpected variable".into());
                    U256::ZERO
                }
            },
            Node::IntRet(..) | Node::Unknown(_) => {
                self.inconclusive = Some("unexpected variable".into());
                U256::ZERO
            }
            Node::Op(o, v) => {
                let a: Vec<U256> = v.iter().map(|x| self.eval(*x, memo)).collect();
                match (o, a.len()) {
                    (op::BALANCE, 1 | 2) => {
                        if a[0] == self.host.address {
                            self.host.selfbalance
                        } else {
                            self.host.balance(a[0])
                        }
                    }
                    (op::EXTCODESIZE, 1 | 2) => {
                        if a[0] == self.host.address {
                            U256::from(self.code.len())
                        } else {
                            self.host.extcodesize(a[0])
                        }
                    }
                    (op::EXTCODEHASH, 1 | 2) => self.host.extcodehash(a[0]),
                    // Tron's own: the machine beside this answers each the same way.
                    (op::ISCONTRACT, 1 | 2) => {
                        let size = match a[0] == self.host.address {
                            true => U256::from(self.code.len()),
                            false => self.host.extcodesize(a[0]),
                        };
                        U256::from_u64(u64::from(!size.is_zero()))
                    }
                    (op::TOKENBALANCE | op::FREEZEEXPIRETIME, 2 | 3) => U256::ZERO,
                    (op::CALLTOKEN, 2) => a[0],
                    (op::WITHDRAWREWARD | op::WITHDRAWEXPIREUNFREEZE, 1) => a[0],
                    (op::BLOCKHASH, 1) => self.host.blockhash(a[0]),
                    (op::BLOBHASH, 1) => self.host.blobhash(a[0]),
                    _ => computed(o, &a).unwrap_or_else(|| {
                        self.inconclusive = Some(format!("op {}", op::name(o)));
                        U256::ZERO
                    }),
                }
            }
        };
        memo.insert(e, v);
        v
    }
}

// What an operator gives for these values, where the values alone decide it.
pub(crate) fn computed(o: u8, a: &[U256]) -> Option<U256> {
    Some(match (o, a.len()) {
        (op::ISZERO, 1) => U256::from(a[0].is_zero()),
        (op::NOT, 1) => !a[0],
        (op::CLZ, 1) => U256::from_u64(u64::from(a[0].leading_zeros())),
        (op::ADD, 2) => a[0].wrapping_add(a[1]),
        (op::MUL, 2) => a[0].wrapping_mul(a[1]),
        (op::SUB, 2) => a[0].wrapping_sub(a[1]),
        (op::DIV, 2) => a[0] / a[1],
        (op::SDIV, 2) => a[0].sdiv(a[1]),
        (op::MOD, 2) => a[0] % a[1],
        (op::SMOD, 2) => a[0].smod(a[1]),
        (op::EXP, 2) => a[0].pow(a[1]),
        (op::SIGNEXTEND, 2) => U256::signextend(a[0], a[1]),
        (op::LT, 2) => U256::from(a[0] < a[1]),
        (op::GT, 2) => U256::from(a[0] > a[1]),
        (op::SLT, 2) => U256::from(a[0].scmp(&a[1]) == std::cmp::Ordering::Less),
        (op::SGT, 2) => U256::from(a[0].scmp(&a[1]) == std::cmp::Ordering::Greater),
        (op::EQ, 2) => U256::from(a[0] == a[1]),
        (op::AND, 2) => a[0] & a[1],
        (op::OR, 2) => a[0] | a[1],
        (op::XOR, 2) => a[0] ^ a[1],
        (op::BYTE, 2) => U256::byte(a[0], a[1]),
        (op::SHL, 2) => {
            if a[0] >= U256::from_u64(256) {
                U256::ZERO
            } else {
                a[1] << a[0].low_u64() as u32
            }
        }
        (op::SHR, 2) => {
            if a[0] >= U256::from_u64(256) {
                U256::ZERO
            } else {
                a[1] >> a[0].low_u64() as u32
            }
        }
        (op::SAR, 2) => {
            if a[0] >= U256::from_u64(256) {
                if a[1].is_negative() {
                    U256::MAX
                } else {
                    U256::ZERO
                }
            } else {
                a[1].sar(a[0].low_u64() as u32)
            }
        }
        (op::ADDMOD, 3) => a[0].addmod(a[1], a[2]),
        (op::MULMOD, 3) => a[0].mulmod(a[1], a[2]),
        _ => return None,
    })
}

fn call_index(seq: u32) -> usize {
    (seq & ((1 << crate::lift::SEQ_BITS) - 1)) as usize
}

fn write_mem(mem: &mut Vec<u8>, off: U256, data: &[u8]) -> bool {
    if data.is_empty() {
        return true;
    }
    let Some(o) = off.as_usize().filter(|o| *o < (1 << 26)) else {
        return false;
    };
    let end = o + data.len();
    let rounded = end.div_ceil(32) * 32;
    if rounded > mem.len() {
        mem.resize(rounded, 0);
    }
    mem[o..end].copy_from_slice(data);
    true
}

fn expand_mem(mem: &mut Vec<u8>, off: U256, len: usize) {
    if len == 0 {
        return;
    }
    if let Some(o) = off.as_usize() {
        let rounded = (o + len).div_ceil(32) * 32;
        if rounded > mem.len() {
            mem.resize(rounded, 0);
        }
    }
}

fn copy_from(src: &[u8], s: U256, n: usize) -> Vec<u8> {
    let mut buf = vec![0u8; n];
    if let Some(s) = s.as_usize() {
        for (i, out) in buf.iter_mut().enumerate() {
            if let Some(b) = src.get(s.saturating_add(i)) {
                *out = *b;
            }
        }
    }
    buf
}

fn required_depth(prog: &Program, b: usize) -> usize {
    let mut depth: i64 = 0;
    let mut min: i64 = 0;
    for ins in prog.block_insns(&prog.blocks[b]) {
        let o = ins.opcode;
        let (pops, pushes) = if op::is_dup(o) {
            ((o - 0x7f) as i64, (o - 0x7e) as i64)
        } else if op::is_swap(o) {
            ((o - 0x8e) as i64, (o - 0x8e) as i64)
        } else {
            op::info(o)
                .map(|i| (i.pops as i64, i.pushes as i64))
                .unwrap_or((0, 0))
        };
        depth -= pops;
        min = min.min(depth);
        depth += pushes;
    }
    (-min) as usize
}

#[derive(Clone, Debug)]
pub struct VerifyOptions {
    pub runs: usize,
    pub seed: u64,
    pub verbose: bool,
}

struct NodeRun {
    outcome: Outcome,
    exit_stack: Vec<U256>,
    mem: Vec<u8>,
    storage: HashMap<U256, U256>,
    transient: HashMap<U256, U256>,
    logs: Vec<crate::interp::LogRecord>,
    calls: Vec<crate::interp::CallRecord>,
    creates: Vec<crate::interp::CreateRecord>,
    aliased: bool,
    inconclusive: Option<String>,
}

fn eval_len(v: U256, ev: &mut Eval<'_>) -> usize {
    match v.as_usize().filter(|l| *l <= (1 << 24)) {
        Some(l) => l,
        None => {
            ev.inconclusive = Some("length too large".into());
            0
        }
    }
}

fn eval_lifted_node(
    ln: &crate::lift::LNode,
    terminator_is_op: bool,
    ev: &mut Eval<'_>,
    mem0: &[u8],
) -> NodeRun {
    let mut memo: HashMap<ExprId, U256> = HashMap::new();
    let mut mem = mem0.to_vec();
    let mut storage: HashMap<U256, U256> = HashMap::new();
    let mut transient: HashMap<U256, U256> = HashMap::new();
    let mut logs = Vec::new();
    let mut calls = Vec::new();
    let mut creates = Vec::new();
    let mut acc = Accesses::default();
    let mut early_outcome: Option<Outcome> = None;

    for s in &ln.stmts {
        match s {
            Stmt::Assign { var, value } => {
                let v = ev.eval(*value, &mut memo);
                if let Node::Var(id) = expr::node(*var) {
                    if ev.vars.insert(id, v).is_some() {
                        memo.clear();
                    }
                    memo.insert(*var, v);
                } else {
                    ev.inconclusive = Some("unexpected assign target".into());
                }
            }
            Stmt::MStore {
                off, val, width, ..
            } => {
                let o = ev.eval(*off, &mut memo);
                let v = ev.eval(*val, &mut memo);
                let bytes = v.to_be_bytes();
                let data: &[u8] = if *width == 32 {
                    &bytes[..]
                } else {
                    &bytes[31..]
                };
                acc.note_write(*off, o, data.len());
                if !write_mem(&mut mem, o, data) {
                    ev.inconclusive = Some("memory offset".into());
                }
                ev.keep_memory(&mem);
            }
            Stmt::SStore {
                key,
                val,
                transient: t,
                ..
            } => {
                let k = ev.eval(*key, &mut memo);
                let v = ev.eval(*val, &mut memo);
                if *t {
                    transient.insert(k, v);
                    ev.tstor_snapshots.push(transient.clone());
                } else {
                    storage.insert(k, v);
                    ev.stor_snapshots.push(storage.clone());
                }
            }
            Stmt::Log {
                off,
                len,
                topics,
                data,
            } => {
                let tv: Vec<U256> = topics.iter().map(|t| ev.eval(*t, &mut memo)).collect();
                let lv = ev.eval(*len, &mut memo);
                let l = eval_len(lv, ev);
                let o = ev.eval(*off, &mut memo);
                let bytes = match data {
                    Some(words) => words_to_bytes(words, l, ev, &mut memo),
                    None => copy_from(&mem, o, l),
                };
                acc.note_read(*off, o, l);
                expand_mem(&mut mem, o, l);
                logs.push(crate::interp::LogRecord {
                    topics: tv,
                    data: bytes,
                });
            }
            Stmt::Call {
                kind,
                gas,
                addr,
                value,
                in_off,
                in_len,
                out_off,
                out_len,
                input,
                ..
            } => {
                let g = ev.eval(*gas, &mut memo);
                let a = ev.eval(*addr, &mut memo);
                let v = value.map(|v| ev.eval(v, &mut memo)).unwrap_or(U256::ZERO);
                let io = ev.eval(*in_off, &mut memo);
                let ilv = ev.eval(*in_len, &mut memo);
                let il = eval_len(ilv, ev);
                let oo = ev.eval(*out_off, &mut memo);
                let olv = ev.eval(*out_len, &mut memo);
                let ol = eval_len(olv, ev);
                let input_bytes = match input {
                    Some(words) => words_to_bytes(words, il, ev, &mut memo),
                    None => copy_from(&mem, io, il),
                };
                acc.note_read(*in_off, io, il);
                acc.note_write(*out_off, oo, ol);
                expand_mem(&mut mem, io, il);
                let idx = calls.len();
                calls.push(crate::interp::CallRecord {
                    kind: *kind,
                    gas: g,
                    addr: a,
                    value: v,
                    input: input_bytes.clone(),
                    out_off: oo,
                    out_len: olv,
                });
                let (ok, data) = if a == U256::from_u64(crate::interp::IDENTITY) {
                    (true, input_bytes)
                } else {
                    ev.host.call_result(idx)
                };
                ev.calls.push((ok, data.clone()));
                if ol > 0 {
                    let mut buf = data.clone();
                    buf.truncate(ol);
                    expand_mem(&mut mem, oo, ol);
                    if !write_mem(&mut mem, oo, &buf) {
                        ev.inconclusive = Some("memory offset".into());
                    }
                }
                ev.returndata = data;
                ev.keep_memory(&mem);
                if *kind != op::STATICCALL {
                    ev.stor_snapshots.push(storage.clone());
                }
            }
            Stmt::Create {
                kind,
                value,
                off,
                len,
                salt,
                init,
                ..
            } => {
                let v = ev.eval(*value, &mut memo);
                let o = ev.eval(*off, &mut memo);
                let lv = ev.eval(*len, &mut memo);
                let l = eval_len(lv, ev);
                let sv = salt.map(|s| ev.eval(s, &mut memo));
                let bytes = match init {
                    Some(words) => words_to_bytes(words, l, ev, &mut memo),
                    None => copy_from(&mem, o, l),
                };
                acc.note_read(*off, o, l);
                expand_mem(&mut mem, o, l);
                let idx = creates.len();
                creates.push(crate::interp::CreateRecord {
                    kind: *kind,
                    value: v,
                    init: bytes,
                    salt: sv,
                });
                ev.creates.push(ev.host.create_result(idx));
                ev.returndata = Vec::new();
                ev.stor_snapshots.push(storage.clone());
                ev.keep_memory(&mem);
            }
            Stmt::Copy {
                kind,
                dest,
                src,
                len,
                addr,
                ..
            } => {
                let d = ev.eval(*dest, &mut memo);
                let sv = ev.eval(*src, &mut memo);
                let lv = ev.eval(*len, &mut memo);
                let l = eval_len(lv, ev);
                if sv.wrapping_add(U256::from(l as u64)) < sv {
                    ev.inconclusive = Some("copy source wraps the address space".into());
                }
                let data = match *kind {
                    op::CALLDATACOPY => copy_from(&ev.host.calldata, sv, l),
                    op::CODECOPY => copy_from(ev.code, sv, l),
                    op::RETURNDATACOPY => copy_from(&ev.returndata, sv, l),
                    op::MCOPY => copy_from(&mem, sv, l),
                    op::EXTCODECOPY => {
                        let a = addr.map(|a| ev.eval(a, &mut memo)).unwrap_or(U256::ZERO);
                        let c = if a == ev.host.address {
                            ev.code.to_vec()
                        } else {
                            ev.host.extcode(a)
                        };
                        copy_from(&c, sv, l)
                    }
                    _ => vec![0u8; l],
                };
                acc.note_write(*dest, d, l);
                if *kind == op::MCOPY {
                    acc.note_read(*src, sv, l);
                    expand_mem(&mut mem, sv, l);
                }
                if !write_mem(&mut mem, d, &data) {
                    ev.inconclusive = Some("memory offset".into());
                }
                ev.keep_memory(&mem);
            }
            Stmt::Drop(e) => {
                let _ = ev.eval(*e, &mut memo);
            }
            Stmt::Require {
                cond,
                data,
                invalid,
            } => {
                let c = ev.eval(*cond, &mut memo);
                if c.is_zero() {
                    early_outcome = Some(if *invalid {
                        Outcome::Invalid
                    } else {
                        let bytes = match data {
                            Some(words) => words_to_bytes(words, words.len() * 32, ev, &mut memo),
                            None => Vec::new(),
                        };
                        Outcome::Revert(bytes)
                    });
                    break;
                }
            }
            Stmt::Internal { .. } => {
                ev.inconclusive = Some("internal call".into());
            }
        }
    }

    let exit_stack: Vec<U256> = if early_outcome.is_none() {
        ln.exit_stack
            .iter()
            .map(|e| ev.eval(*e, &mut memo))
            .collect()
    } else {
        Vec::new()
    };

    {
        let mut seen = std::collections::HashSet::new();
        let mut stack: Vec<ExprId> = crate::lift::node_exprs(ln);
        stack.extend(ln.exit_stack.iter().copied());
        while let Some(x) = stack.pop() {
            if !seen.insert(x) || seen.len() > 50_000 {
                continue;
            }
            match expr::node(x) {
                Node::MLoad(off, _) => {
                    let o = ev.eval(off, &mut memo);
                    acc.note_read(off, o, 32);
                }
                Node::KeccakMem(off, len, _) => {
                    let o = ev.eval(off, &mut memo);
                    let l = ev.eval(len, &mut memo).as_usize().unwrap_or(0).min(1 << 24);
                    acc.note_read(off, o, l);
                }
                Node::CopiedWord(op::MCOPY, src, _) => {
                    let s = ev.eval(src, &mut memo);
                    acc.note_read(src, s, 32);
                }
                _ => {}
            }
            stack.extend(expr::children(x));
        }
    }

    let outcome = if let Some(early) = early_outcome {
        early
    } else {
        match &ln.term {
            Term::Unresolved(t) => Outcome::Jump(ev.eval(*t, &mut memo)),
            Term::CondJump { cond, target } => {
                let t = ev.eval(*target, &mut memo);
                let c = ev.eval(*cond, &mut memo);
                Outcome::JumpI(t, c)
            }
            Term::Return { off, len, data } | Term::Revert { off, len, data } => {
                let lv = ev.eval(*len, &mut memo);
                let l = eval_len(lv, ev);
                let o = ev.eval(*off, &mut memo);
                let bytes = match data {
                    Some(words) => words_to_bytes(words, l, ev, &mut memo),
                    None => copy_from(&mem, o, l),
                };
                acc.note_read(*off, o, l);
                expand_mem(&mut mem, o, l);
                if matches!(&ln.term, Term::Return { .. }) {
                    Outcome::Return(bytes)
                } else {
                    Outcome::Revert(bytes)
                }
            }
            Term::ReturnDyn { ptr, words } => {
                let p = ev.eval(*ptr, &mut memo);
                let count = Eval::read_word(&mem, p);
                let byte_len = if *words {
                    count.as_usize().and_then(|c| c.checked_mul(32))
                } else {
                    count.as_usize()
                };
                match byte_len.filter(|l| *l <= (1 << 20)) {
                    Some(n) => {
                        acc.note_read(*ptr, p, 32 + n);
                        let padded_len = n.div_ceil(32) * 32;
                        let mut bytes = Vec::with_capacity(64 + padded_len);
                        bytes.extend_from_slice(&U256::from_u64(32).to_be_bytes());
                        bytes.extend_from_slice(&count.to_be_bytes());
                        let payload = copy_from(&mem, p.wrapping_add(U256::from_u64(32)), n);
                        bytes.extend_from_slice(&payload);
                        bytes.resize(64 + padded_len, 0);
                        Outcome::Return(bytes)
                    }
                    None => {
                        ev.inconclusive = Some("dynamic return length".into());
                        Outcome::Fallthrough
                    }
                }
            }
            Term::Stop => {
                if terminator_is_op {
                    Outcome::Stop
                } else {
                    Outcome::Fallthrough
                }
            }
            Term::Invalid => Outcome::Invalid,
            Term::SelfDestruct(a) => Outcome::SelfDestruct(ev.eval(*a, &mut memo)),
            Term::Jump(_) => {
                ev.inconclusive = Some("resolved jump terminator".into());
                Outcome::Fallthrough
            }
            Term::Infeasible => {
                ev.inconclusive = Some("infeasible terminator".into());
                Outcome::Fallthrough
            }
            other => {
                ev.inconclusive = Some(format!("terminator {:?}", std::mem::discriminant(other)));
                Outcome::Fallthrough
            }
        }
    };

    NodeRun {
        outcome,
        exit_stack,
        mem,
        storage,
        transient,
        logs,
        calls,
        creates,
        aliased: acc.aliased(),
        inconclusive: ev.inconclusive.clone(),
    }
}

pub fn verify(code: &[u8], opts: &VerifyOptions) -> VerifyStats {
    let prog = Program::new(code.to_vec());
    let md = crate::metadata::analyze(code);
    let profile = crate::compiler::profile(code, md.metadata.as_ref());
    let lifter = Lifter {
        prog: &prog,
        root: false,
        summaries: HashMap::new(),
        footprints: HashMap::new(),
        pointer_keepers: Default::default(),
        memory_readers: Default::default(),
        free_pointer: profile.kind == crate::compiler::Kind::Solc,
        oracle: true,
        copy_loops: Default::default(),
    };
    let mut stats = VerifyStats::default();
    let mut rng = Rng::new(opts.seed);
    for b in &prog.blocks {
        stats.blocks += 1;
        let n_ins = b.last - b.first + 1;
        stats.instructions_total += n_ins;
        let unit = Unit::of_block(b.id);
        let lifted = lifter.lift(&unit, None);
        let ln = &lifted.nodes[0];
        let need = required_depth(&prog, b.id).max(lifted.n_args);
        let mut block_ok = true;
        let mut block_inconclusive = false;
        let mut block_agree = 0usize;
        let mut attempts = 0;
        let mut completed = 0;
        let max_attempts = opts.runs * 10;
        while completed < opts.runs && attempts < max_attempts {
            attempts += 1;
            let host = Host::random(&mut rng);
            let depth = need + rng.below(4) as usize;
            let phase = if attempts <= opts.runs * 2 {
                0
            } else if attempts <= opts.runs * 5 {
                1
            } else {
                2
            };
            let stack0: Vec<U256> = (0..depth)
                .map(|i| match phase {
                    0 => rng.value(),
                    1 => U256::from_u64(32 * rng.below(64)),
                    _ => U256::from_u64(0x2000 * (i as u64 + 1) + 32 * rng.below(8)),
                })
                .collect();
            let mem_words = (rng.below(8) as usize + 1) * 4;
            let mut mem0: Vec<u8> = Vec::with_capacity(mem_words * 32);
            for w in 0..mem_words {
                let word = if phase == 0 && rng.below(3) == 0 {
                    rng.word()
                } else if phase == 2 {
                    U256::from_u64(0x2000 * (w as u64 + 40) + 32 * rng.below(8))
                } else {
                    U256::from_u64(0x80 + 32 * rng.below(64))
                };
                mem0.extend_from_slice(&word.to_be_bytes());
            }
            let mut m = Machine::new(code, &host);
            m.stack = stack0.clone();
            m.memory = mem0.clone();
            let rd_len = rng.below(70) as usize;
            m.returndata = rng.bytes(rd_len);
            let returndata0 = m.returndata.clone();
            let outcome = m.run_block(b.start, b.end);
            if let Outcome::Exception(reason) = &outcome {
                if attempts >= max_attempts && completed == 0 {
                    stats.inconclusive += 1;
                    block_inconclusive = true;
                    *stats
                        .inconclusive_reasons
                        .entry(format!("reference exception: {}", reason))
                        .or_default() += 1;
                }
                continue;
            }
            completed += 1;
            stats.runs += 1;
            let (gas_rank, msize_rank) = {
                let mut gas: Vec<u32> = Vec::new();
                let mut msz: Vec<u32> = Vec::new();
                let mut seen = std::collections::HashSet::new();
                let mut stack: Vec<ExprId> = crate::lift::node_exprs(ln);
                stack.extend(ln.exit_stack.iter().copied());
                while let Some(x) = stack.pop() {
                    if !seen.insert(x) {
                        continue;
                    }
                    match expr::node(x) {
                        Node::Env(op::GAS, s) => gas.push(s),
                        Node::Env(op::MSIZE, s) => msz.push(s),
                        _ => {}
                    }
                    stack.extend(expr::children(x));
                }
                gas.sort_unstable();
                gas.dedup();
                msz.sort_unstable();
                msz.dedup();
                (
                    gas.iter()
                        .enumerate()
                        .map(|(i, s)| (*s, i))
                        .collect::<HashMap<u32, usize>>(),
                    msz.iter()
                        .enumerate()
                        .map(|(i, s)| (*s, i))
                        .collect::<HashMap<u32, usize>>(),
                )
            };
            let mut ev = Eval {
                host: &host,
                stack0: stack0.clone(),
                vars: HashMap::new(),
                mem_snapshots: vec![mem0.clone()],
                kept: 0,
                stor_snapshots: vec![HashMap::new()],
                tstor_snapshots: vec![HashMap::new()],
                calls: Vec::new(),
                creates: Vec::new(),
                gas_obs: m.gas_obs.clone(),
                msize_obs: m.msize_obs.clone(),
                gas_rank,
                msize_rank,
                code,
                returndata: returndata0.clone(),
                inconclusive: None,
            };
            let run = eval_lifted_node(ln, op::is_terminator(b.terminator), &mut ev, &mem0);
            if let Some(reason) = &run.inconclusive {
                stats.inconclusive += 1;
                block_inconclusive = true;
                *stats
                    .inconclusive_reasons
                    .entry(reason.clone())
                    .or_default() += 1;
                continue;
            }
            let mut ref_mem = m.memory.clone();
            let n = ref_mem.len().max(run.mem.len());
            ref_mem.resize(n, 0);
            let mut our_mem = run.mem.clone();
            our_mem.resize(n, 0);
            let outcome_eq = match (&outcome, &run.outcome) {
                (Outcome::Fallthrough, Outcome::Fallthrough) => true,
                (a, b) => a == b,
            };
            let ref_stack = &m.stack;
            let stack_eq = if matches!(
                outcome,
                Outcome::Jump(_) | Outcome::JumpI(..) | Outcome::Fallthrough
            ) {
                let k = run.exit_stack.len();
                let untouched = stack0.len().saturating_sub(lifted.n_args);
                ref_stack.len() == untouched + k
                    && ref_stack[untouched..] == run.exit_stack[..]
                    && ref_stack[..untouched] == stack0[..untouched]
            } else {
                true
            };
            let mut diverged: Option<String> = None;
            if !outcome_eq {
                diverged = Some(format!(
                    "outcome {:?} vs {:?}",
                    short(&outcome),
                    short(&run.outcome)
                ));
            } else if !stack_eq {
                diverged = Some(format!(
                    "exit stack ref={} ours={}",
                    fmt_stack(ref_stack),
                    fmt_stack(&run.exit_stack)
                ));
            } else if ref_mem != our_mem {
                let first = ref_mem
                    .iter()
                    .zip(&our_mem)
                    .position(|(a, b)| a != b)
                    .unwrap_or(0);
                diverged = Some(format!("memory differs at offset {:#x}", first));
            } else if m.storage != run.storage {
                diverged = Some("storage differs".into());
            } else if m.transient != run.transient {
                diverged = Some("transient storage differs".into());
            } else if m.logs != run.logs {
                diverged = Some("logs differ".into());
            } else if m.calls != run.calls {
                diverged = Some("calls differ".into());
            } else if m.creates != run.creates {
                diverged = Some("creates differ".into());
            }
            match diverged {
                None => {
                    stats.agree += 1;
                    block_agree += 1;
                }
                Some(_) if run.aliased => {
                    stats.inconclusive += 1;
                    block_inconclusive = true;
                    *stats
                        .inconclusive_reasons
                        .entry("memory aliasing between symbolic bases".into())
                        .or_default() += 1;
                    // Retry so later phases (with spaced non-aliasing pointers) can verify the block.
                    completed = completed.saturating_sub(1);
                }
                Some(d) => {
                    stats.mismatch += 1;
                    block_ok = false;
                    if stats.mismatches.len() < 50 {
                        stats
                            .mismatches
                            .push(format!("block {:#x}: {}", b.start, d));
                    }
                    if opts.verbose {
                        eprintln!("MISMATCH block {:#x}..{:#x}: {}", b.start, b.end, d);
                        let names = crate::emit::Names::default();
                        for s in &ln.stmts {
                            eprintln!("    {}", crate::emit::fmt_stmt(s, &names));
                        }
                        if let Some(t) = crate::emit::fmt_term_halt(&ln.term, &names) {
                            eprintln!("    {}", t);
                        }
                        eprintln!(
                            "    exit stack: {}",
                            ln.exit_stack
                                .iter()
                                .map(|e| crate::emit::fmt_expr(*e, &names))
                                .collect::<Vec<_>>()
                                .join(", ")
                        );
                    }
                }
            }
        }
        if !block_ok {
            stats.blocks_mismatched += 1;
        } else if block_agree > 0 {
            stats.blocks_verified += 1;
            stats.instructions_verified += n_ins;
        } else {
            let _ = block_inconclusive;
            stats.blocks_inconclusive += 1;
        }
    }
    stats
}

fn words_to_bytes(
    words: &[ExprId],
    len: usize,
    ev: &mut Eval,
    memo: &mut HashMap<ExprId, U256>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    for (i, w) in words.iter().enumerate() {
        let v = ev.eval(*w, memo).to_be_bytes();
        let remaining = len.saturating_sub(out.len());
        if remaining == 0 {
            break;
        }
        if i == words.len() - 1 && remaining < 32 {
            out.extend_from_slice(&v[32 - remaining..]);
        } else {
            out.extend_from_slice(&v[..remaining.min(32)]);
        }
    }
    out.truncate(len);
    out
}

fn short(o: &Outcome) -> String {
    match o {
        Outcome::Return(d) => format!("Return({} bytes)", d.len()),
        Outcome::Revert(d) => format!("Revert({} bytes)", d.len()),
        other => format!("{:?}", other),
    }
}

fn fmt_stack(s: &[U256]) -> String {
    format!(
        "[{}]",
        s.iter().map(|v| v.to_hex()).collect::<Vec<_>>().join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lift::LNode;

    fn test_eval<'a>(host: &'a Host, code: &'a [u8], stack0: Vec<U256>) -> Eval<'a> {
        Eval {
            host,
            stack0,
            vars: HashMap::new(),
            mem_snapshots: vec![Vec::new()],
            kept: 0,
            stor_snapshots: vec![HashMap::new()],
            tstor_snapshots: vec![HashMap::new()],
            calls: Vec::new(),
            creates: Vec::new(),
            gas_obs: Vec::new(),
            msize_obs: Vec::new(),
            gas_rank: HashMap::new(),
            msize_rank: HashMap::new(),
            code,
            returndata: Vec::new(),
            inconclusive: None,
        }
    }

    fn empty_node(stmts: Vec<Stmt>, term: Term, exit_stack: Vec<ExprId>) -> LNode {
        LNode {
            id: 0,
            block: 0,
            pc: 0,
            stmts,
            term,
            preds: Vec::new(),
            succs: Vec::new(),
            entry_stack: Vec::new(),
            exit_stack,
            sgen: 0,
            mgen: 0,
        }
    }

    #[test]
    fn accesses_distinguishes_read_read_from_write_aliasing() {
        let a = expr::arg(0);
        let b = expr::arg(1);

        // Two overlapping reads from different bases do not alias.
        let mut reads = Accesses::default();
        reads.note_read(a, U256::from_u64(0x80), 32);
        reads.note_read(b, U256::from_u64(0x90), 32);
        assert!(!reads.aliased());

        // A write overlapping a read from a different base does alias.
        let mut rw = Accesses::default();
        rw.note_write(a, U256::from_u64(0x80), 32);
        rw.note_read(b, U256::from_u64(0x90), 32);
        assert!(rw.aliased());

        // A write overlapping a read from the SAME base does not count as symbolic aliasing.
        let mut same_base = Accesses::default();
        same_base.note_write(a, U256::from_u64(0x80), 32);
        same_base.note_read(a, U256::from_u64(0x90), 32);
        assert!(!same_base.aliased());
    }

    #[test]
    fn assign_and_var_are_evaluated_rather_than_ignored() {
        let host = Host::controlled(U256::ZERO, U256::ZERO, Vec::new(), U256::ZERO);
        let var = expr::intern(Node::Var(7));
        let added = expr::op2(op::ADD, var, expr::konst_u64(5));
        let ln = empty_node(
            vec![
                Stmt::Assign {
                    var,
                    value: expr::konst_u64(10),
                },
                Stmt::Assign {
                    var,
                    value: expr::konst_u64(20),
                },
            ],
            Term::Stop,
            vec![added],
        );
        let mut ev = test_eval(&host, &[], Vec::new());
        let run = eval_lifted_node(&ln, false, &mut ev, &[]);
        assert!(run.inconclusive.is_none());
        assert_eq!(run.exit_stack, vec![U256::from_u64(25)]);
    }

    #[test]
    fn require_halts_on_false_and_passes_on_true() {
        let host = Host::controlled(U256::ZERO, U256::ZERO, Vec::new(), U256::ZERO);
        let failing = empty_node(
            vec![
                Stmt::Require {
                    cond: expr::konst_u64(0),
                    data: None,
                    invalid: true,
                },
                Stmt::SStore {
                    key: expr::konst_u64(1),
                    val: expr::konst_u64(99),
                    transient: false,
                    gen: 1,
                },
            ],
            Term::Stop,
            Vec::new(),
        );
        let mut ev = test_eval(&host, &[], Vec::new());
        let run = eval_lifted_node(&failing, true, &mut ev, &[]);
        assert_eq!(run.outcome, Outcome::Invalid);
        assert!(run.storage.is_empty());

        let passing = empty_node(
            vec![
                Stmt::Require {
                    cond: expr::konst_u64(1),
                    data: None,
                    invalid: true,
                },
                Stmt::SStore {
                    key: expr::konst_u64(1),
                    val: expr::konst_u64(99),
                    transient: false,
                    gen: 1,
                },
            ],
            Term::Stop,
            Vec::new(),
        );
        let mut ev2 = test_eval(&host, &[], Vec::new());
        let run2 = eval_lifted_node(&passing, true, &mut ev2, &[]);
        assert_eq!(run2.outcome, Outcome::Stop);
        assert_eq!(run2.storage.get(&U256::ONE), Some(&U256::from_u64(99)));
    }

    #[test]
    fn drop_internal_and_infeasible_are_not_silent_noops() {
        let host = Host::controlled(U256::ZERO, U256::ZERO, Vec::new(), U256::ZERO);

        let dropped = empty_node(
            vec![Stmt::Drop(expr::intern(Node::Unknown(1)))],
            Term::Stop,
            Vec::new(),
        );
        let mut ev = test_eval(&host, &[], Vec::new());
        let run = eval_lifted_node(&dropped, true, &mut ev, &[]);
        assert!(run.inconclusive.is_some());

        let internal = empty_node(
            vec![Stmt::Internal {
                seq: 0,
                callee: 1,
                args: Vec::new(),
                results: Vec::new(),
                gen: None,
            }],
            Term::Stop,
            Vec::new(),
        );
        let mut ev2 = test_eval(&host, &[], Vec::new());
        let run2 = eval_lifted_node(&internal, true, &mut ev2, &[]);
        assert_eq!(run2.inconclusive.as_deref(), Some("internal call"));

        let infeasible = empty_node(Vec::new(), Term::Infeasible, Vec::new());
        let mut ev3 = test_eval(&host, &[], Vec::new());
        let run3 = eval_lifted_node(&infeasible, false, &mut ev3, &[]);
        assert_eq!(run3.inconclusive.as_deref(), Some("infeasible terminator"));
    }

    #[test]
    fn return_dyn_encodes_abi_payload_instead_of_falling_through() {
        let host = Host::controlled(U256::ZERO, U256::ZERO, Vec::new(), U256::ZERO);
        let mut mem0 = vec![0u8; 0xc0];
        // At 0x80: length = 3, followed at 0xa0 by "abc".
        mem0[0x80..0xa0].copy_from_slice(&U256::from_u64(3).to_be_bytes());
        mem0[0xa0..0xa3].copy_from_slice(b"abc");
        let ln = empty_node(
            Vec::new(),
            Term::ReturnDyn {
                ptr: expr::konst_u64(0x80),
                words: false,
            },
            Vec::new(),
        );
        let mut ev = test_eval(&host, &[], Vec::new());
        ev.mem_snapshots = vec![mem0.clone()];
        let run = eval_lifted_node(&ln, true, &mut ev, &mem0);
        assert!(run.inconclusive.is_none());
        let mut expected = Vec::new();
        expected.extend_from_slice(&U256::from_u64(32).to_be_bytes());
        expected.extend_from_slice(&U256::from_u64(3).to_be_bytes());
        expected.extend_from_slice(b"abc");
        expected.resize(96, 0);
        assert_eq!(run.outcome, Outcome::Return(expected));
    }

    #[test]
    fn verify_agrees_on_memory_storage_and_msize_blocks() {
        // PUSH1 0x42; PUSH1 0x00; MSTORE; MSIZE; PUSH1 0x00; SSTORE; STOP
        let code = [0x60, 0x42, 0x60, 0x00, 0x52, 0x59, 0x60, 0x00, 0x55, 0x00];
        let st = verify(
            &code,
            &VerifyOptions {
                runs: 4,
                seed: 11,
                verbose: false,
            },
        );
        assert_eq!(st.mismatch, 0, "{:?}", st.mismatches);
        assert_eq!(st.blocks_verified, 1);
    }
}
