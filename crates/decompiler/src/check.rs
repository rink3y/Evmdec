use crate::decompile::Contract;
use crate::interp::{CreateRecord, Host, LogRecord, Machine, Outcome, Rng};
use crate::opcode as op;
use crate::{expr, keccak, U256};
use serde::Serialize;
use std::collections::{BTreeMap, HashSet};

// A run of the original longer than this is a loop over a length the drawn state made
// up. Following the source through one costs minutes and shows nothing a shorter run
// does not.
const STEPS: usize = 50_000;
// A source that walks the bytecode instruction by instruction takes many steps for one.
const SLOWER: usize = 96;
const GAS_AT_START: u64 = 30_000_000;
const GAS_STEP: u64 = 1_000;
const THIS: u64 = 0xc0de_c0de;
const ACTORS: [u64; 3] = [0xa11ce, 0xb0b0, 0xca401];
const ORIGIN: u64 = 0x0419;
const SHOWN_CALLDATA: usize = 1024;
const NOTED: usize = 64;
const FOLLOWED: usize = 4;
const DEPTH: usize = 2;
// A compared value this close to an input is taken for the input with a constant added.
const NEAR_BITS: u32 = 24;
const MAX_HELD: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub selector: Option<u32>,
    pub signature: String,
    /* For a function written out in a newer Solidity than the original was built with.
    The newer compiler refuses arguments wider than their types, where the old one cut
    them, and names its own failures with a panic code, where the old one gave no data.
    Neither can be written away, so such a function is compared on well-formed calls
    and any two built-in failures count as the same failure. */
    pub loose: bool,
    // The selector the source answers this function under, where no signature is known
    // for it and the source gave it a name of its own.
    pub under: Option<u32>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Checked {
    pub signature: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub selector: Option<String>,
    pub runs: usize,
    pub returned: usize,
    pub unsettled: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub differs: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unproven: Option<Unproven>,
}

/* Why no difference found says little: the calls drawn never got the original to its
end, or too few of them could be compared. Equal on such calls is not shown to be
equal. */
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unproven {
    NothingCompared,
    LittleCompared,
    NeverReturned,
}

impl std::fmt::Display for Unproven {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Unproven::NothingCompared => "no call could be compared",
            Unproven::LittleCompared => "most calls could not be compared",
            Unproven::NeverReturned => "no call returned",
        })
    }
}

impl Serialize for Unproven {
    fn serialize<S: serde::Serializer>(&self, to: S) -> Result<S::Ok, S::Error> {
        to.collect_str(self)
    }
}

impl Checked {
    fn left_unproven(&self, entry: &Entry) -> Option<Unproven> {
        let compared = self.runs - self.unsettled;
        match (&self.differs, entry.selector) {
            (Some(_), _) => None,
            _ if compared == 0 => Some(Unproven::NothingCompared),
            _ if 2 * self.unsettled > self.runs => Some(Unproven::LittleCompared),
            // A contract with no fallback answers a call it has no function for by
            // failing, and that is all there is to compare.
            (None, Some(_)) if self.returned == 0 => Some(Unproven::NeverReturned),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Report {
    pub functions: Vec<Checked>,
    pub branches_reached: usize,
    pub branches: usize,
}

impl Report {
    #[must_use]
    pub fn equal(&self) -> bool {
        self.functions.iter().all(|f| f.differs.is_none())
    }

    #[must_use]
    pub fn unproven_count(&self) -> usize {
        self.functions
            .iter()
            .filter(|f| f.unproven.is_some())
            .count()
    }
}

#[derive(Clone, Debug)]
struct Input {
    calldata: Vec<u8>,
    caller: U256,
    origin: U256,
    value: U256,
    timestamp: U256,
    stored: BTreeMap<U256, U256>,
    unset: bool,
    well_formed: bool,
    seed: u64,
    // The first word an outside call answers with, where a comparison asked for one.
    answers: BTreeMap<usize, U256>,
}

/* One thing about a call to set so that a comparison the code made comes out equal.
Drawn values almost never land on the edge of a comparison, and the edge is where
`<` and `<=` part. */
#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    Caller(U256),
    Value(U256),
    Timestamp(U256),
    Argument(usize, U256),
    Stored(U256, U256),
    Answer(usize, U256),
}

impl Input {
    fn with(&self, change: &Change) -> Input {
        let mut next = self.clone();
        match change {
            Change::Caller(v) => next.caller = *v,
            Change::Value(v) => next.value = *v,
            Change::Timestamp(v) => next.timestamp = *v,
            Change::Argument(i, v) => {
                next.calldata[4 + 32 * i..36 + 32 * i].copy_from_slice(&v.to_be_bytes());
            }
            Change::Stored(slot, v) => {
                next.stored.insert(*slot, *v);
            }
            Change::Answer(call, v) => {
                next.answers.insert(*call, *v);
            }
        }
        next
    }

    fn held(&self, host: &Host, slot: U256) -> U256 {
        let set = self.stored.get(&slot).copied();
        set.unwrap_or_else(|| host.storage(slot))
    }

    fn changes(
        &self,
        loads: &[(U256, U256)],
        answered: &[(usize, U256)],
        mine: U256,
        other: U256,
    ) -> Vec<Change> {
        let mut found = Vec::new();
        if mine == self.caller && other.bits() <= 160 {
            found.push(Change::Caller(other));
        }
        if mine == self.value {
            found.push(Change::Value(other));
        }
        if mine == self.timestamp {
            found.push(Change::Timestamp(other));
        }
        let (arguments, _) = self.calldata.get(4..).unwrap_or(&[]).as_chunks::<32>();
        for (i, chunk) in arguments.iter().enumerate() {
            if U256::from_be_bytes(chunk) == mine {
                found.push(Change::Argument(i, other));
            }
        }
        let read = loads.iter().filter(|(_, value)| *value == mine);
        found.extend(read.map(|(slot, _)| Change::Stored(*slot, other)));
        let said = answered.iter().filter(|(_, value)| *value == mine);
        found.extend(said.map(|(call, _)| Change::Answer(*call, other)));
        if !found.is_empty() {
            return found;
        }
        /* Code often holds an input against a number only after it has added to it or
        taken from it. A compared value that lies a short way from an input is taken to
        be that input moved, and the input is set as far from the other side. */
        let moved = |from: U256| {
            let by = mine.wrapping_sub(from);
            let near = by.bits() <= NEAR_BITS || U256::ZERO.wrapping_sub(by).bits() <= NEAR_BITS;
            (near && !by.is_zero()).then(|| other.wrapping_sub(by))
        };
        for (i, chunk) in arguments.iter().enumerate() {
            let set = moved(U256::from_be_bytes(chunk));
            found.extend(set.map(|to| Change::Argument(i, to)));
        }
        found.extend(moved(self.value).map(Change::Value));
        found.extend(moved(self.timestamp).map(Change::Timestamp));
        let read = loads
            .iter()
            .filter_map(|(slot, value)| Some((*slot, moved(*value)?)));
        found.extend(read.map(|(slot, to)| Change::Stored(slot, to)));
        found
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Effect {
    ok: bool,
    data: Vec<u8>,
    storage: BTreeMap<U256, U256>,
    transient: BTreeMap<U256, U256>,
    logs: Vec<LogRecord>,
    calls: Vec<Called>,
    creates: Vec<CreateRecord>,
    destroyed: Option<U256>,
}

/* Gas and where the answer lands in memory are left out. Two compilations of the same
source differ in both and no other account can see either. */
#[derive(Debug, PartialEq, Eq)]
struct Called {
    kind: u8,
    to: U256,
    value: U256,
    input: Vec<u8>,
}

struct Ran {
    effect: Option<Effect>,
    // A call was answered with less than the memory the code gave it to answer into.
    short: bool,
    wanted: Vec<Change>,
    steps: usize,
}

pub(crate) fn jump_targets(code: &[u8]) -> Vec<bool> {
    let mut targets = vec![false; code.len()];
    for (pc, o) in op::each(code) {
        targets[pc] = o == op::JUMPDEST;
    }
    targets
}

fn branches(code: &[u8]) -> usize {
    let info = crate::metadata::analyze(code);
    let end = info.metadata.map_or(code.len(), |m| m.offset);
    let code = &code[..end.min(code.len())];
    2 * op::each(code).filter(|(_, o)| *o == op::JUMPI).count()
}

fn word(v: U256) -> Vec<u8> {
    v.to_be_bytes().to_vec()
}

/* What an outside call answers. Random bytes would fail nearly every decoder, so most
answers have the shapes real contracts give: nothing, a flag, a small number, a text.
A call that fails says why as often as not, since code that hands a failure on, or
reads its reason, is otherwise never compared on what it does with one. */
fn answer(seed: u64, index: usize) -> (bool, Vec<u8>) {
    let label = [
        &seed.to_be_bytes()[..],
        b"answer",
        &(index as u64).to_be_bytes(),
    ]
    .concat();
    let r = keccak::keccak256(&label);
    let small = |i: usize| U256::from_u64(u64::from(r[i]) * u64::from(r[i + 1]));
    let text = || {
        let said = &r[8..8 + usize::from(r[7] % 24)];
        let length = word(U256::from(said.len()));
        [word(U256::from_u64(32)), length, padded(said.to_vec())].concat()
    };
    match r[0] % 12 {
        0 => (true, Vec::new()),
        1 | 2 => (true, word(U256::ONE)),
        3 => (true, word(U256::ZERO)),
        4 => (true, word(small(1))),
        5 => (true, r.to_vec()),
        6 => (
            true,
            [word(small(1)), word(small(3)), word(small(5))].concat(),
        ),
        7 => (true, text()),
        8 => (false, Vec::new()),
        // `Error(string)`, a panic, and bytes that are neither.
        9 => (false, [&[0x08, 0xc3, 0x79, 0xa0][..], &text()].concat()),
        10 => (
            false,
            [&[0x4e, 0x48, 0x7b, 0x71][..], &word(small(1))].concat(),
        ),
        _ => (false, r[..usize::from(r[7] % 32)].to_vec()),
    }
}

fn settled(m: &Machine<'_>, input: &Input, ok: bool, data: Vec<u8>, calls: Vec<Called>) -> Effect {
    if !ok {
        return Effect {
            data,
            ..Effect::default()
        };
    }
    let changed = |(k, v): (&U256, &U256)| (*v != input.held(m.host, *k)).then_some((*k, *v));
    let set = |(k, v): (&U256, &U256)| (!v.is_zero()).then_some((*k, *v));
    Effect {
        ok,
        data,
        storage: m.storage.iter().filter_map(changed).collect(),
        transient: m.transient.iter().filter_map(set).collect(),
        logs: m.logs.clone(),
        calls,
        creates: m.creates.clone(),
        destroyed: None,
    }
}

fn run(
    code: &[u8],
    input: &Input,
    steps: usize,
    mut reached: Option<&mut HashSet<(usize, bool)>>,
    mut seen: Option<&mut dyn FnMut(&Machine<'_>)>,
) -> Ran {
    let targets = jump_targets(code);
    let this = U256::from_u64(THIS);
    let mut host = Host::controlled(this, input.caller, input.calldata.clone(), input.value);
    host.seed = input.seed;
    host.origin = input.origin;
    host.unset_storage = input.unset;
    host.everyday = true;
    host.timestamp = input.timestamp;
    host.intercept_calls = true;
    let mut m = Machine::new(code, &host);
    m.move_limit = Machine::LOOPED_MOVE_LIMIT;
    m.storage = input.stored.iter().map(|(k, v)| (*k, *v)).collect();
    let mut calls: Vec<Called> = Vec::new();
    let mut loads: Vec<(U256, U256)> = Vec::new();
    let mut answered: Vec<(usize, U256)> = Vec::new();
    let mut wanted: Vec<Change> = Vec::new();
    let mut short = false;
    let mut gas_read = 0u64;
    let mut taken = 0;
    let effect = 'ran: {
        for _ in 0..steps {
            taken += 1;
            if m.pc >= code.len() {
                let effect = settled(&m, input, true, Vec::new(), calls);
                break 'ran Some(effect);
            }
            if let Some(seen) = seen.as_deref_mut() {
                seen(&m);
            }
            let top = m.stack.iter().rev().copied();
            match (code[m.pc], top.collect::<Vec<_>>().as_slice()) {
                (op::SLOAD, [slot, ..]) if loads.len() < NOTED => {
                    loads.push((*slot, m.sload(*slot)));
                }
                (op::LT | op::GT | op::SLT | op::SGT | op::EQ, [a, b, ..]) if a != b => {
                    for (mine, other) in [(*a, *b), (*b, *a)] {
                        if mine.is_zero() {
                            continue;
                        }
                        for change in input.changes(&loads, &answered, mine, other) {
                            wanted.retain(|w| *w != change);
                            wanted.push(change);
                        }
                    }
                    let extra = wanted.len().saturating_sub(NOTED);
                    wanted.drain(..extra);
                }
                _ => {}
            }
            let at = m.pc;
            let outcome = match m.step() {
                Ok(None) if code[at] == op::GAS => {
                    // Two builds of one source never have the same gas left. Each reading
                    // is a fixed step below the one before, so gas a function reports as
                    // spent between two readings comes out the same in both.
                    gas_read += 1;
                    if let Some(top) = m.stack.last_mut() {
                        *top = U256::from_u64(GAS_AT_START - GAS_STEP * gas_read);
                    }
                    continue;
                }
                Ok(None) => continue,
                Ok(Some(outcome)) => outcome,
                /* Running out of stack is a real halt, and so is reaching for memory no
                gas pays for or for more than a call gave back. Only the budget this
                interpreter puts on copying is its own limit, and says nothing about
                the code. */
                Err(e) if e.contains("budget") => break 'ran None,
                Err(_) => Outcome::Invalid,
            };
            let goes = |t: U256| t.as_usize().filter(|t| targets.get(*t) == Some(&true));
            let (ok, data) = match outcome {
                Outcome::Jump(t) => match goes(t) {
                    Some(t) => {
                        m.pc = t;
                        continue;
                    }
                    None => (false, Vec::new()),
                },
                Outcome::JumpI(t, c) => {
                    if let Some(reached) = reached.as_deref_mut() {
                        reached.insert((at, !c.is_zero()));
                    }
                    match (c.is_zero(), goes(t)) {
                        (true, _) => m.pc += 1,
                        (false, Some(t)) => m.pc = t,
                        (false, None) => {
                            let effect = settled(&m, input, false, Vec::new(), calls);
                            break 'ran Some(effect);
                        }
                    }
                    continue;
                }
                Outcome::Call(i) => {
                    let call = m.calls[i].clone();
                    // Old compilers copy memory by calling the identity contract and new ones
                    // use one instruction. The copy is not something another account sees.
                    // A call goes to the low twenty bytes of the word it is given, whatever
                    // the code left above them.
                    let to = call.addr & expr::mask_bits(160);
                    let (success, data) = if to == U256::from_u64(crate::interp::IDENTITY) {
                        (true, call.input)
                    } else {
                        // An account that holds no code answers nothing and never fails.
                        // The first few addresses hold none and answer all the same.
                        let built_in = crate::interp::built_in(to);
                        let asked = input.answers.get(&calls.len());
                        let said = match (host.extcodesize(to).is_zero() && !built_in, asked) {
                            (true, _) => (true, Vec::new()),
                            (false, Some(first)) => (true, word(*first)),
                            (false, None) => answer(input.seed, calls.len()),
                        };
                        if let (Some(first), true) =
                            (said.1.first_chunk::<32>(), answered.len() < NOTED)
                        {
                            answered.push((calls.len(), U256::from_be_bytes(first)));
                        }
                        let room = call.out_len.as_usize();
                        short |= said.0 && room.is_none_or(|n| said.1.len() < n);
                        calls.push(Called {
                            kind: call.kind,
                            to,
                            value: call.value,
                            input: call.input,
                        });
                        said
                    };
                    if m.resume_after_call(i, success, data).is_err() {
                        break 'ran None;
                    }
                    m.pc += 1;
                    continue;
                }
                Outcome::Create(i) => {
                    if m.resume_after_create(host.create_result(i)).is_err() {
                        break 'ran None;
                    }
                    m.pc += 1;
                    continue;
                }
                Outcome::Stop | Outcome::Fallthrough => (true, Vec::new()),
                Outcome::Return(data) => (true, data),
                Outcome::Revert(data) => (false, data),
                Outcome::Invalid | Outcome::Exception(_) => (false, Vec::new()),
                Outcome::SelfDestruct(to) => {
                    let mut effect = settled(&m, input, true, Vec::new(), calls);
                    effect.destroyed = Some(to);
                    break 'ran Some(effect);
                }
            };
            let effect = settled(&m, input, ok, data, calls);
            break 'ran Some(effect);
        }
        None
    };
    Ran {
        effect,
        short,
        wanted,
        steps: taken,
    }
}

// The low bits of this generator repeat in step with each other. Two choices made
// from them one after the other would not be independent.
fn below(rng: &mut Rng, n: u64) -> u64 {
    (rng.next_u64() >> 32) % n.max(1)
}

fn pick<T: Copy>(rng: &mut Rng, from: &[T]) -> T {
    from[below(rng, from.len() as u64) as usize]
}

/* Where drawn values come from: chance, and the numbers the code itself is written with.
A limit the code tests for is one of those numbers, and a value drawn at it or one to
either side is on the edge the test decides. */
struct Source<'a> {
    rng: Rng,
    held: &'a [U256],
}

impl<'a> Source<'a> {
    fn new(seed: u64, held: &'a [U256]) -> Source<'a> {
        Source {
            rng: Rng::new(seed),
            held,
        }
    }

    // Every function is called with the same values on every run of the check.
    fn of(entry: &Entry, held: &'a [U256]) -> Source<'a> {
        Source::new(u64::from(entry.selector.unwrap_or(0)) ^ 0x5eed_c0de, held)
    }

    fn beside_a_held_number(&mut self) -> U256 {
        if self.held.is_empty() {
            return self.rng.word();
        }
        let held = pick(&mut self.rng, self.held);
        match below(&mut self.rng, 3) {
            0 => held,
            1 => held.wrapping_add(U256::ONE),
            _ => held.wrapping_sub(U256::ONE),
        }
    }
}

fn held_numbers(code: &[u8]) -> Vec<U256> {
    let mut held: Vec<U256> = Vec::new();
    for (at, o) in op::each(code) {
        let len = match op::is_push(o) {
            true => usize::from(o - op::PUSH0),
            false => 0,
        };
        // A number of one byte is a place in memory or a small step, not a limit.
        let Some(bytes) = code.get(at + 1..at + 1 + len).filter(|b| b.len() >= 2) else {
            continue;
        };
        let mut word = [0u8; 32];
        word[32 - len..].copy_from_slice(bytes);
        let number = U256::from_be_bytes(&word);
        // A number that names a place to jump to is where the code goes, not what it
        // compares a value with.
        let target = number.as_usize().and_then(|to| code.get(to)) == Some(&op::JUMPDEST);
        if !target && !held.contains(&number) {
            held.push(number);
        }
    }
    // Long code holds more numbers than are drawn from, so they are taken from all of it.
    let step = held.len().div_ceil(MAX_HELD).max(1);
    let held: Vec<U256> = held.into_iter().step_by(step).collect();
    held
}

fn number(from: &mut Source<'_>, bits: u32, signed: bool) -> U256 {
    let mask = expr::mask_bits(bits);
    let ether = U256::from_u64(1_000_000_000_000_000_000);
    let unsigned = match below(&mut from.rng, 11) {
        0 => U256::ZERO,
        1 => U256::ONE,
        2 | 3 => U256::from_u64(below(&mut from.rng, 1000)) & mask,
        4 => ether.wrapping_mul(U256::from_u64(below(&mut from.rng, 1000))) & mask,
        5 => mask,
        6 => mask.wrapping_sub(U256::ONE),
        7 => U256::from_u64(from.rng.next_u64()) & mask,
        8 | 9 => from.beside_a_held_number() & mask,
        _ => from.rng.word() & mask,
    };
    if !signed {
        return unsigned;
    }
    let positive = unsigned & expr::mask_bits(bits - 1);
    match below(&mut from.rng, 4) {
        0 => positive,
        1 => U256::ZERO.wrapping_sub(positive),
        2 => expr::mask_bits(bits - 1),
        _ => U256::ZERO.wrapping_sub(U256::ONE << (bits - 1)),
    }
}

fn address(rng: &mut Rng) -> U256 {
    match below(rng, 6) {
        0 => U256::ZERO,
        1 => U256::from_u64(THIS),
        2 => U256::from_be_bytes(&rng.bytes(20)),
        _ => U256::from_u64(pick(rng, &ACTORS)),
    }
}

fn width(ty: &str, prefix: &str) -> Option<u32> {
    let rest = ty.strip_prefix(prefix)?;
    if rest.is_empty() {
        return Some(256);
    }
    rest.parse::<u32>().ok().filter(|n| (1..=256).contains(n))
}

fn fits(ty: &str, v: U256) -> Option<bool> {
    // A list of addresses is no address: its word is the place the list starts at.
    if ty == "address" || ty == "address payable" {
        return Some(v.bits() <= 160);
    }
    if ty == "bool" {
        return Some(v.bits() <= 1);
    }
    if let Some(bits) = width(ty, "uint") {
        return Some(v.bits() <= bits);
    }
    if let Some(bits) = width(ty, "int") {
        return Some(U256::signextend(U256::from(bits / 8 - 1), v) == v);
    }
    let n = width(ty, "bytes").filter(|n| *n <= 32)?;
    Some((v & expr::mask_bits(256 - 8 * n)).is_zero())
}

fn single(ty: &str, from: &mut Source<'_>, well_formed: &mut bool) -> U256 {
    // A decoder has to refuse a word wider than its type. Some words are drawn too wide
    // on purpose so that refusal is compared too.
    if below(&mut from.rng, 16) == 0 {
        let v = from.rng.value();
        *well_formed &= fits(ty, v).unwrap_or(false);
        return v;
    }
    if ty.starts_with("address") {
        return address(&mut from.rng);
    }
    if ty == "bool" {
        return U256::from_u64(below(&mut from.rng, 2));
    }
    if let Some(bits) = width(ty, "uint") {
        return number(from, bits, false);
    }
    if let Some(bits) = width(ty, "int") {
        return number(from, bits, true);
    }
    match width(ty, "bytes").filter(|n| *n <= 32) {
        Some(n) => from.rng.word() & !expr::mask_bits(256 - 8 * n),
        None => from.rng.value(),
    }
}

fn padded(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes.resize(bytes.len().div_ceil(32) * 32, 0);
    bytes
}

fn tuple(parts: Vec<(Vec<u8>, bool)>) -> (Vec<u8>, bool) {
    let dynamic = parts.iter().any(|(_, d)| *d);
    let head: usize = parts
        .iter()
        .map(|(bytes, d)| if *d { 32 } else { bytes.len() })
        .sum();
    let (mut heads, mut tails) = (Vec::new(), Vec::new());
    for (bytes, d) in parts {
        if d {
            heads.extend(word(U256::from(head + tails.len())));
            tails.extend(bytes);
        } else {
            heads.extend(bytes);
        }
    }
    heads.extend(tails);
    (heads, dynamic)
}

const MAX_FIXED: usize = 64;

fn encode(ty: &str, from: &mut Source<'_>, well: &mut bool) -> (Vec<u8>, bool) {
    let ty = ty.trim();
    if let Some(open) = ty.rfind('[').filter(|_| ty.ends_with(']')) {
        let inner = &ty[..open];
        return match ty[open + 1..ty.len() - 1].parse::<usize>() {
            Ok(n) => tuple(
                (0..n.min(MAX_FIXED))
                    .map(|_| encode(inner, from, well))
                    .collect(),
            ),
            Err(_) => {
                let n = below(&mut from.rng, 7) as usize;
                let (items, _) = tuple((0..n).map(|_| encode(inner, from, well)).collect());
                ([word(U256::from(n)), items].concat(), true)
            }
        };
    }
    if let Some(inner) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
        let parts = crate::abi::split_top(inner);
        return tuple(parts.into_iter().map(|p| encode(p, from, well)).collect());
    }
    if ty == "bytes" || ty == "string" {
        // 65 is a signature and 100 a call with three words, which code tests for.
        let n = pick(&mut from.rng, &[0usize, 1, 31, 32, 33, 64, 65, 68, 100]);
        return (
            [word(U256::from(n)), padded(from.rng.bytes(n))].concat(),
            true,
        );
    }
    (word(single(ty, from, well)), false)
}

fn types_of(signature: &str) -> Vec<&str> {
    let inner = signature
        .split_once('(')
        .and_then(|(_, rest)| rest.strip_suffix(')'));
    crate::abi::split_top(inner.unwrap_or(""))
}

fn arguments(signature: &str, from: &mut Source<'_>) -> (Vec<u8>, bool) {
    let types = types_of(signature);
    // Both codes have to refuse malformed input the same way, so some calls ignore the types.
    if below(&mut from.rng, 8) == 0 {
        let n = below(&mut from.rng, types.len() as u64 + 3) as usize;
        let mut bytes: Vec<u8> = (0..n).flat_map(|_| word(from.rng.value())).collect();
        bytes.truncate(
            bytes
                .len()
                .saturating_sub(below(&mut from.rng, 3) as usize * 5),
        );
        return (bytes, false);
    }
    let mut well = true;
    let parts: Vec<(Vec<u8>, bool)> = types
        .into_iter()
        .map(|t| encode(t, from, &mut well))
        .collect();
    (tuple(parts).0, well)
}

fn draw(entry: &Entry, from: &mut Source<'_>) -> Input {
    let (calldata, well_formed) = match entry.selector {
        Some(selector) => {
            let mut bytes = selector.to_be_bytes().to_vec();
            let (drawn, well) = arguments(&entry.signature, from);
            bytes.extend(drawn);
            (bytes, well)
        }
        None => {
            let n = pick(&mut from.rng, &[0usize, 0, 1, 3, 4, 36]);
            (from.rng.bytes(n), true)
        }
    };
    let rng = &mut from.rng;
    let value = match below(rng, 4) {
        0 => U256::from_u64(1 + below(rng, 1_000_000_000)),
        _ => U256::ZERO,
    };
    let caller = U256::from_u64(pick(rng, &ACTORS));
    let seed = rng.next_u64();
    Input {
        calldata,
        caller,
        // Mostly the caller itself, as for a call made straight from a wallet.
        origin: match below(rng, 4) {
            0 => U256::from_u64(ORIGIN),
            _ => caller,
        },
        value,
        timestamp: U256::from_u64(1_700_000_000 + seed % (1 << 24)),
        stored: BTreeMap::new(),
        // A contract nobody has used yet. Flags are down and every balance is nothing,
        // which drawn storage almost never gives.
        unset: below(rng, 4) == 0,
        well_formed,
        seed,
        answers: BTreeMap::new(),
    }
}

fn hex_of(bytes: &[u8]) -> String {
    let shown = &bytes[..bytes.len().min(SHOWN_CALLDATA)];
    let cut = if shown.len() < bytes.len() { "..." } else { "" };
    format!("{}{cut}", crate::hex::encode(shown))
}

fn difference(a: &Effect, b: &Effect) -> String {
    let outcome = |e: &Effect| if e.ok { "returns" } else { "reverts" };
    if a.ok != b.ok {
        return format!("the original {} and the source {}", outcome(a), outcome(b));
    }
    if a.data != b.data {
        let what = if a.ok { "return" } else { "revert" };
        let (x, y) = (hex_of(&a.data), hex_of(&b.data));
        return format!("{what} data: the original gives {x} and the source {y}");
    }
    let slots = a.storage.keys().chain(b.storage.keys());
    let unequal = |k: &&U256| a.storage.get(k) != b.storage.get(k);
    if let Some(slot) = slots.into_iter().find(unequal) {
        let held = |e: &Effect| match e.storage.get(slot) {
            Some(v) => v.to_hex(),
            None => "what it held".to_string(),
        };
        let (x, y) = (held(a), held(b));
        let slot = slot.to_hex();
        return format!("storage slot {slot}: the original leaves {x} and the source {y}");
    }
    let parts = [
        ("transient storage", a.transient == b.transient),
        ("events", a.logs == b.logs),
        ("outside calls", a.calls == b.calls),
        ("contracts created", a.creates == b.creates),
        ("self-destruct", a.destroyed == b.destroyed),
    ];
    let unequal = parts.iter().find(|(_, same)| !same);
    unequal.map_or("unknown", |(name, _)| name).to_string()
}

fn described(input: &Input, said: &str) -> String {
    let stored = input.stored.iter();
    let set: Vec<String> = stored
        .map(|(slot, v)| format!(", slot {} holding {}", slot.to_hex(), v.to_hex()))
        .collect();
    format!(
        "{said}, for calldata {} from caller {} and origin {} with value {} at time {} and seed {}{}{}",
        hex_of(&input.calldata),
        input.caller.to_hex(),
        input.origin.to_hex(),
        input.value.to_decimal(),
        input.timestamp.to_decimal(),
        input.seed,
        if input.unset { " on unset storage" } else { "" },
        set.concat()
    )
}

fn built_in(failure: &[u8]) -> bool {
    failure.is_empty() || (failure.len() == 36 && failure[..4] == [0x4e, 0x48, 0x7b, 0x71])
}

/* The text a failure gives as its reason. Old code copies the text a word at a time and
leaves whatever memory held after its last letter, inside the last word. Those bytes are
no part of the reason, and no reader of it sees them. */
fn reason(failure: &[u8]) -> Option<&[u8]> {
    let word = |at: usize| failure.get(at..at + 32).map(U256::from_be_bytes);
    let stated = failure.get(..4) == Some(&[0x08, 0xc3, 0x79, 0xa0][..]);
    let length = word(36).filter(|_| stated && word(4) == Some(U256::from_u64(32)))?;
    let length = length
        .as_usize()
        .filter(|l| failure.len() == 68 + l.div_ceil(32) * 32)?;
    failure.get(68..68 + length)
}

fn same(a: &Effect, b: &Effect, loose: bool) -> bool {
    let fails = loose && !a.ok && !b.ok;
    let worded = reason(&a.data).is_some() && reason(&a.data) == reason(&b.data);
    a == b || (fails && (worded || (built_in(&a.data) && built_in(&b.data))))
}

// An argument set to the far side of a comparison can stop fitting its type.
fn still_well_formed(entry: &Entry, change: &Change) -> bool {
    let Change::Argument(i, v) = change else {
        return true;
    };
    let types = types_of(&entry.signature);
    let plain = types.iter().all(|t| fits(t, U256::ZERO).is_some());
    plain && types.get(*i).and_then(|t| fits(t, *v)) == Some(true)
}

/* One call in four comes after others. The original is first called as its users would
have called it, on storage nobody has written, and the call finds what those calls
left. Storage drawn by chance is almost never what the code's own writes add up to. */
fn drawn_call(original: &[u8], entries: &[Entry], entry: &Entry, from: &mut Source<'_>) -> Input {
    let mut input = draw(entry, from);
    if below(&mut from.rng, 4) != 0 {
        return input;
    }
    input.unset = true;
    for _ in 0..=below(&mut from.rng, 2) {
        let earlier = &entries[below(&mut from.rng, entries.len() as u64) as usize];
        let mut before = draw(earlier, from);
        before.unset = true;
        before.stored = input.stored.clone();
        let left = run(original, &before, STEPS, None, None).effect;
        let left = left.filter(|effect| effect.ok);
        input
            .stored
            .extend(left.into_iter().flat_map(|effect| effect.storage));
    }
    input
}

pub fn compare(original: &[u8], candidate: &[u8], entries: &[Entry], runs: usize) -> Report {
    let mut reached = HashSet::new();
    let mut functions = Vec::new();
    let held = held_numbers(original);
    for entry in entries {
        let mut from = Source::of(entry, &held);
        let mut checked = Checked {
            signature: entry.signature.clone(),
            selector: entry.selector.map(|s| format!("0x{s:08x}")),
            runs: 0,
            returned: 0,
            unsettled: 0,
            differs: None,
            unproven: None,
        };
        let mut queue: Vec<(Input, usize)> = Vec::new();
        let mut drawn = 0;
        while drawn < runs || !queue.is_empty() {
            let (input, depth) = queue.pop().unwrap_or_else(|| {
                drawn += 1;
                (drawn_call(original, entries, entry, &mut from), 0)
            });
            if entry.loose && !input.well_formed {
                continue;
            }
            let a = run(original, &input, STEPS, Some(&mut reached), None);
            // The last comparisons of a run are the ones that decided how it ended.
            if depth < DEPTH {
                for change in a.wanted.iter().rev().take(FOLLOWED) {
                    let mut next = input.with(change);
                    next.well_formed &= still_well_formed(entry, change);
                    queue.push((next, depth + 1));
                }
            }
            checked.runs += 1;
            // A run the original did not finish has nothing to compare with. The budget
            // of the source follows what the original needed, so a source that loops
            // forever is stopped soon.
            let budget = SLOWER * (a.steps + 1000);
            // Past the end of a short answer old code reads what the memory held before,
            // which was laid out by its compiler and is not a thing a source says.
            let stale = entry.loose && a.short;
            let Some(a) = a.effect.filter(|_| !stale) else {
                checked.unsettled += 1;
                continue;
            };
            let mut asked = input.clone();
            if let (Some(under), Some(called)) = (entry.under, asked.calldata.get_mut(..4)) {
                called.copy_from_slice(&under.to_be_bytes());
            }
            let b = run(candidate, &asked, budget, None, None);
            let Some(b) = b.effect else {
                // A source still running at many times the steps the original took to end
                // does not do what the original does.
                if b.steps == budget {
                    let said = "the original ends and the source runs on";
                    checked.differs = Some(described(&input, said));
                    break;
                }
                checked.unsettled += 1;
                continue;
            };
            // Storage no compiler would have written, such as a string whose length and
            // flag disagree, is refused by a newer build and read as it lies by an old one.
            if entry.loose && !b.ok && b.data.len() == 36 && b.data[35] == 0x22 && built_in(&b.data)
            {
                checked.unsettled += 1;
                continue;
            }
            checked.returned += usize::from(a.ok);
            if !same(&a, &b, entry.loose) {
                checked.differs = Some(described(&input, &difference(&a, &b)));
                break;
            }
        }
        checked.unproven = checked.left_unproven(entry);
        functions.push(checked);
    }
    Report {
        functions,
        branches_reached: reached.len(),
        branches: branches(original),
    }
}

/* The calls a comparison would make, run on one code alone. Each instruction is shown
before it runs, and `None` is shown where a new call starts. */
pub(crate) fn watched(
    code: &[u8],
    entries: &[Entry],
    runs: usize,
    seen: &mut dyn FnMut(Option<&Machine<'_>>),
) {
    let held = held_numbers(code);
    for entry in entries {
        let mut from = Source::of(entry, &held);
        for _ in 0..runs {
            let input = drawn_call(code, entries, entry, &mut from);
            seen(None);
            run(code, &input, STEPS, None, Some(&mut |m| seen(Some(m))));
        }
    }
}

fn selector_of(text: &str) -> Option<u32> {
    u32::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

pub fn entries(original: &Contract, named: &[(u32, String)]) -> Vec<Entry> {
    let mut found: Vec<Entry> = Vec::new();
    for f in &original.functions {
        let Some(selector) = f.selector.as_deref().and_then(selector_of) else {
            continue;
        };
        let types: Vec<&str> = f.params.iter().map(|p| p.ty.as_str()).collect();
        let own = || format!("{}({})", f.name, types.join(","));
        let given = named.iter().find(|(s, _)| *s == selector);
        /* A function the source has under the name of its selector is that function,
        whatever name an index knows it by: the source was written without the name. */
        let own_name = format!("func_{selector:08x}");
        let stood_in =
            |(_, signature): &&(u32, String)| crate::sigs::name_of(signature) == own_name;
        let stand_in = named.iter().find(stood_in).filter(|_| given.is_none());
        let signature = given
            .or(stand_in)
            .map_or_else(own, |(_, signature)| signature.clone());
        if found.iter().all(|e| e.selector != Some(selector)) {
            found.push(Entry {
                selector: Some(selector),
                signature,
                loose: false,
                under: stand_in.map(|(under, _)| *under),
            });
        }
    }
    for (selector, signature) in named {
        let stands_in = found.iter().any(|e| e.under == Some(*selector));
        if !stands_in && found.iter().all(|e| e.selector != Some(*selector)) {
            found.push(Entry {
                selector: Some(*selector),
                signature: signature.clone(),
                loose: false,
                under: None,
            });
        }
    }
    found.push(Entry {
        selector: None,
        signature: "no selector".to_string(),
        loose: false,
        under: None,
    });
    found
}

#[cfg(feature = "rpc")]
pub fn against_source(
    original: &[u8],
    source: &str,
    runs: usize,
    loose: bool,
) -> Result<(crate::solc::Built, Report), String> {
    let decompiled = crate::decompile::decompile(original, &crate::decompile::Options::default());
    let own: HashSet<u32> = entries(&decompiled, &[])
        .iter()
        .filter_map(|e| e.selector)
        .collect();
    let built = crate::solc::compile(source)?;
    let shared = |b: &crate::solc::Built| b.signatures.keys().filter(|s| own.contains(s)).count();
    let best = built
        .into_iter()
        .max_by_key(shared)
        .ok_or("the source holds no contract")?;
    let mut named: Vec<(u32, String)> = best.signatures.clone().into_iter().collect();
    named.sort();
    let mut entries = entries(&decompiled, &named);
    for e in &mut entries {
        let headed = e.selector.is_some_and(|s| best.signatures.contains_key(&s));
        e.loose = loose && (headed || e.under.is_some());
    }
    let report = compare(&decompiled.info.runtime, &best.runtime, &entries, runs);
    Ok((best, report))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn raw() -> Vec<Entry> {
        vec![Entry {
            selector: None,
            signature: String::new(),
            loose: false,
            under: None,
        }]
    }

    #[test]
    fn two_codes_with_one_behaviour_are_equal_and_a_changed_store_is_not() {
        let stops = crate::hex::decode("600160005500").unwrap();
        let returns = crate::hex::decode("600160005560006000f3").unwrap();
        let other = crate::hex::decode("600260005500").unwrap();
        assert!(compare(&stops, &returns, &raw(), 16).equal());
        let report = compare(&stops, &other, &raw(), 16);
        let said = report.functions[0].differs.as_deref().unwrap_or("");
        assert!(said.starts_with("storage slot 0x0"), "{said}");
    }

    #[test]
    fn a_call_goes_to_the_low_twenty_bytes_of_its_address() {
        let called = |address: &str| {
            let code = format!("600060006000600060007f{address}5af100");
            crate::hex::decode(&code).unwrap()
        };
        let clean = called(&format!("{:0>64}", "beef"));
        let dirty = called(&format!("{:0>64}", format!("01{:0>40}", "beef")));
        let other = called(&format!("{:0>64}", "dead"));
        assert!(compare(&dirty, &clean, &raw(), 16).equal());
        assert!(!compare(&dirty, &other, &raw(), 16).equal());
    }

    #[test]
    fn a_function_without_a_name_is_called_under_the_selector_the_source_gave_it() {
        let original = crate::hex::decode("600160005500").unwrap();
        let source = "60003560e01c63aabbccdd146015576002600055005b600160005500";
        let source = crate::hex::decode(source).unwrap();
        let entry = |under| Entry {
            selector: Some(0x1122_3344),
            signature: "func_11223344()".to_string(),
            loose: false,
            under,
        };
        assert!(compare(&original, &source, &[entry(Some(0xaabb_ccdd))], 16).equal());
        assert!(!compare(&original, &source, &[entry(None)], 16).equal());
    }

    #[test]
    fn an_answer_a_comparison_asks_for_is_given() {
        let asks =
            "6020600060006000600061beef5af150611234600051146".to_string() + "01b57005b600160005500";
        let code = crate::hex::decode(&asks).unwrap();
        let report = compare(&code, &code, &raw(), 16);
        assert!(report.equal());
        assert_eq!(
            report.branches_reached, 2,
            "the answer 0x1234 is never drawn by chance"
        );
    }

    #[test]
    fn a_function_for_one_account_is_run_as_that_account() {
        let only = "73000000000000000000000000000000000000beef3314601d575f5ffd5b600160015500";
        let guarded = crate::hex::decode(only).unwrap();
        let open = crate::hex::decode("600160015500").unwrap();
        let report = compare(&guarded, &guarded, &raw(), 8);
        assert!(report.functions[0].returned > 0);
        assert!(!compare(&guarded, &open, &raw(), 8).equal());
    }

    #[test]
    fn a_reason_is_its_text_and_not_what_memory_held_after_it() {
        let stated = |text: &[u8], after: u8| {
            let mut data = vec![0x08, 0xc3, 0x79, 0xa0];
            data.extend(word(U256::from_u64(32)));
            data.extend(word(U256::from_u64(text.len() as u64)));
            data.extend(text);
            data.resize(68 + text.len().div_ceil(32) * 32, after);
            data
        };
        assert_eq!(reason(&stated(b"short", 0x41)), Some(&b"short"[..]));
        assert_eq!(
            reason(&stated(b"short", 0)),
            reason(&stated(b"short", 0x41))
        );
        assert_ne!(reason(&stated(b"short", 0)), reason(&stated(b"shirt", 0)));
        assert_eq!(reason(&[0x08, 0xc3, 0x79, 0xa0, 1, 2]), None);
    }

    fn code(hex: &str) -> Vec<u8> {
        crate::hex::decode(hex).expect("the hex of a test is well formed")
    }

    #[test]
    fn a_number_drawn_for_a_type_fits_it() {
        let held = [U256::from_u64(0x1234_5678_9abc), U256::MAX];
        let mut from = Source::new(11, &held);
        for bits in [8, 16, 64, 160, 256] {
            for _ in 0..400 {
                assert!(number(&mut from, bits, false).bits() <= bits, "uint{bits}");
                let signed = number(&mut from, bits, true);
                let fits = U256::signextend(U256::from(bits / 8 - 1), signed) == signed;
                assert!(fits, "int{bits}: {}", signed.to_hex());
            }
        }
    }

    #[test]
    fn a_number_the_code_is_written_with_is_drawn_with_the_one_on_each_side() {
        let limit = U256::from_u64(0x0123_4567_89ab);
        let written = code("6501234567890a6501234567890a65012345678900");
        assert_eq!(held_numbers(&written).len(), 2, "a number is kept once");
        let held = [limit];
        let mut from = Source::new(3, &held);
        let drawn: Vec<U256> = (0..600).map(|_| number(&mut from, 256, false)).collect();
        let sides = [
            limit.wrapping_sub(U256::ONE),
            limit,
            limit.wrapping_add(U256::ONE),
        ];
        assert!(sides.iter().all(|side| drawn.contains(side)));
    }

    #[test]
    fn an_argument_compared_after_a_constant_is_taken_from_it_is_found() {
        // Stores only when the argument less 0x123456 is 0x654321.
        let tested = "6004356212345690036265432114601457005b600160005500";
        let tested = code(tested);
        let entry = Entry {
            selector: Some(0x1122_3344),
            signature: "f(uint256)".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&tested, &tested, &[entry], 16);
        assert_eq!(
            report.branches_reached, 2,
            "0x777777 is never drawn by chance"
        );
    }

    #[test]
    fn a_call_is_also_made_after_the_calls_that_set_what_it_reads() {
        // `a()` stores 0x1111, and `b()` stores again only where three times the first
        // slot is 0x3333, which no storage drawn by chance holds.
        let contract = |stored: &str| {
            let written = format!(
                "60003560e01c63aaaaaaaa14601d576000546003026133331460255700\
                 5b611111600055005b60{stored}60015500"
            );
            code(&written)
        };
        let entry = |selector: u32, name: &str| Entry {
            selector: Some(selector),
            signature: format!("{name}()"),
            loose: false,
            under: None,
        };
        let entries = [entry(0xaaaa_aaaa, "a"), entry(0xbbbb_bbbb, "b")];
        let report = compare(&contract("07"), &contract("08"), &entries, 64);
        let said = report.functions[1].differs.as_deref().unwrap_or("");
        assert!(said.starts_with("storage slot 0x1"), "{said}");
    }

    #[test]
    fn a_function_no_call_gets_to_the_end_of_is_not_shown_equal() {
        // Fails on every call.
        let fails = code("60006000fd");
        let entry = Entry {
            selector: Some(0x1122_3344),
            signature: "f()".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&fails, &fails, &[entry], 16);
        assert!(report.equal());
        assert_eq!(report.functions[0].unproven, Some(Unproven::NeverReturned));
        let stops = code("600160005500");
        assert_eq!(compare(&stops, &stops, &raw(), 16).unproven_count(), 0);
    }

    #[test]
    fn a_word_that_places_a_list_is_not_held_to_the_type_of_its_items() {
        assert_eq!(fits("address", U256::from_u64(0xa0)), Some(true));
        assert_eq!(fits("address[]", U256::from_u64(0xa0)), None);
        let entry = Entry {
            selector: Some(0x9333_1892),
            signature: "batch(address[],uint256)".to_string(),
            loose: true,
            under: None,
        };
        let moved = Change::Argument(0, U256::from_u64(0xa0));
        assert!(!still_well_formed(&entry, &moved));
    }

    #[test]
    fn arguments_follow_the_types_of_the_signature() {
        let mut from = Source::new(7, &[]);
        let mut well = true;
        let (bytes, dynamic) = encode("(uint8,bytes)[2]", &mut from, &mut well);
        assert!(dynamic);
        assert_eq!(bytes.len() % 32, 0);
        assert_eq!(U256::from_be_bytes(&bytes[..32]), U256::from_u64(64));
        assert_eq!(encode("uint256[3]", &mut from, &mut well).0.len(), 96);
    }
}
