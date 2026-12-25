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
const FOLLOWED_DEEP: usize = 2;
const DEPTH: usize = 2;
const DEEP_DEPTH: usize = 4;
const MAX_QUEUED: usize = 32;
const MAX_SAVED_STATES: usize = 16;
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
    // Words an outside call answers with, keyed by (call_index, word_index), where a
    // comparison asked for one.
    answers: BTreeMap<(usize, usize), U256>,
}

struct AnsweredWord {
    call: usize,
    word: usize,
    value: U256,
}

/* One thing about a call to set so that a comparison the code made comes out equal.
Drawn values almost never land on the edge of a comparison, and the edge is where
`<` and `<=` part. */
#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    Caller(U256),
    Origin(U256),
    Value(U256),
    Timestamp(U256),
    Argument(usize, U256),
    Stored(U256, U256),
    Answer {
        call: usize,
        word: usize,
        value: U256,
    },
}

impl Input {
    fn with(&self, change: &Change) -> Input {
        let mut next = self.clone();
        match change {
            Change::Caller(v) => next.caller = *v,
            Change::Origin(v) => next.origin = *v,
            Change::Value(v) => next.value = *v,
            Change::Timestamp(v) => next.timestamp = *v,
            Change::Argument(i, v) => {
                next.calldata[4 + 32 * i..36 + 32 * i].copy_from_slice(&v.to_be_bytes());
            }
            Change::Stored(slot, v) => {
                next.stored.insert(*slot, *v);
            }
            Change::Answer { call, word, value } => {
                next.answers.insert((*call, *word), *value);
            }
        }
        next
    }

    fn held(&self, host: &Host, slot: U256) -> U256 {
        let set = self.stored.get(&slot).copied();
        set.unwrap_or_else(|| host.storage(slot))
    }

    fn already_has(&self, change: &Change) -> bool {
        match change {
            Change::Caller(v) => self.caller == *v,
            Change::Origin(v) => self.origin == *v,
            Change::Value(v) => self.value == *v,
            Change::Timestamp(v) => self.timestamp == *v,
            Change::Argument(i, v) => self
                .calldata
                .get(4 + 32 * i..36 + 32 * i)
                .is_some_and(|chunk| U256::from_be_bytes(chunk) == *v),
            Change::Stored(slot, v) => self.stored.get(slot) == Some(v),
            Change::Answer { call, word, value } => {
                self.answers.get(&(*call, *word)) == Some(value)
            }
        }
    }

    fn changes(
        &self,
        loads: &[(U256, U256)],
        answered: &[AnsweredWord],
        mine: U256,
        other: U256,
    ) -> Vec<Change> {
        if mine == other {
            return Vec::new();
        }
        let mut found = Vec::new();
        let mask160 = expr::mask_bits(160);
        let mask224 = expr::mask_bits(224);
        // Zero-valued environment fields like `msg.value == 0` on non-payable functions are
        // rarely the compared value, so only match them when `mine` is non-zero.
        if !mine.is_zero() {
            if mine == self.caller && other.bits() <= 160 {
                found.push(Change::Caller(other));
            }
            if mine == self.origin && other.bits() <= 160 {
                found.push(Change::Origin(other));
            }
            if mine == self.value {
                found.push(Change::Value(other));
            }
            if mine == self.timestamp {
                found.push(Change::Timestamp(other));
            }
        }
        let (arguments, _) = self.calldata.get(4..).unwrap_or(&[]).as_chunks::<32>();
        for (i, chunk) in arguments.iter().enumerate() {
            let arg = U256::from_be_bytes(chunk);
            if arg == mine {
                found.push(Change::Argument(i, other));
            }
        }
        for &(slot, value) in loads {
            if value == mine {
                found.push(Change::Stored(slot, other));
            } else if !mine.is_zero() && (value & mask160) == mine && other.bits() <= 160 {
                let updated = (value & !mask160) | other;
                found.push(Change::Stored(slot, updated));
            }
        }
        for ans in answered {
            if ans.value == mine {
                found.push(Change::Answer {
                    call: ans.call,
                    word: ans.word,
                    value: other,
                });
            } else if !mine.is_zero() {
                if (ans.value >> 224) == mine && other.bits() <= 32 {
                    let updated = (other << 224) | (ans.value & mask224);
                    found.push(Change::Answer {
                        call: ans.call,
                        word: ans.word,
                        value: updated,
                    });
                } else if (ans.value & !mask224) == mine && (other & mask224).is_zero() {
                    let updated = other | (ans.value & mask224);
                    found.push(Change::Answer {
                        call: ans.call,
                        word: ans.word,
                        value: updated,
                    });
                } else if (ans.value & mask160) == mine && other.bits() <= 160 {
                    let updated = (ans.value & !mask160) | other;
                    found.push(Change::Answer {
                        call: ans.call,
                        word: ans.word,
                        value: updated,
                    });
                }
            }
        }
        if !found.is_empty() || mine.is_zero() {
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
        let said = answered.iter().filter_map(|ans| {
            Some(Change::Answer {
                call: ans.call,
                word: ans.word,
                value: moved(ans.value)?,
            })
        });
        found.extend(said);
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
    first_load: Option<U256>,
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
fn answer(seed: u64, index: usize, timestamp: U256) -> (bool, Vec<u8>) {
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
    match r[0] % 13 {
        0 => (true, Vec::new()),
        1 | 2 => (true, word(U256::ONE)),
        3 => (true, word(U256::ZERO)),
        4 => (true, word(small(1))),
        5 => (true, r.to_vec()),
        6 => (
            true,
            [word(small(1)), word(small(3)), word(small(5))].concat(),
        ),
        // Multi-word oracle-style answer with a non-zero value and a timestamp-adjacent
        // `updatedAt` so freshness checks like `block.timestamp - updatedAt < 1 hours` pass.
        7 => {
            let val = small(1).max(U256::ONE);
            let recent = timestamp.wrapping_sub(U256::from_u64(u64::from(r[3]) * 10));
            (true, [word(val), word(recent), word(small(5))].concat())
        }
        8 => (true, text()),
        9 => (false, Vec::new()),
        // `Error(string)`, a panic, and bytes that are neither.
        10 => (false, [&[0x08, 0xc3, 0x79, 0xa0][..], &text()].concat()),
        11 => (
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

fn sha256(input: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (input.len() as u64).wrapping_mul(8);
    let mut msg = input.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, bytes) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*bytes);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn ripemd160_evm(input: &[u8]) -> [u8; 32] {
    const RL: [usize; 80] = [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9,
        5, 2, 14, 11, 8, 3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12, 1, 9, 11, 10, 0, 8,
        12, 4, 13, 3, 7, 15, 14, 5, 6, 2, 4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
    ];
    const RR: [usize; 80] = [
        5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12, 6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8,
        12, 4, 9, 1, 2, 15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13, 8, 6, 4, 1, 3, 11,
        15, 0, 5, 12, 2, 13, 9, 7, 10, 14, 12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
    ];
    const SL: [u32; 80] = [
        11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8, 7, 6, 8, 13, 11, 9, 7, 15, 7, 12,
        15, 9, 11, 7, 13, 12, 11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5, 11, 12, 14,
        15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12, 9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11,
        8, 5, 6,
    ];
    const SR: [u32; 80] = [
        8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6, 9, 13, 15, 7, 12, 8, 9, 11, 7, 7,
        12, 7, 6, 15, 13, 11, 9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5, 15, 5, 8, 11,
        14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8, 8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13,
        11, 11,
    ];
    const KL: [u32; 5] = [0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e];
    const KR: [u32; 5] = [0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000];
    let f = |round: usize, x: u32, y: u32, z: u32| -> u32 {
        match round {
            0 => x ^ y ^ z,
            1 => (x & y) | ((!x) & z),
            2 => (x | (!y)) ^ z,
            3 => (x & z) | (y & (!z)),
            _ => x ^ (y | (!z)),
        }
    };
    let mut h: [u32; 5] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
    let bit_len = (input.len() as u64).wrapping_mul(8);
    let mut msg = input.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_le_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut x = [0u32; 16];
        for (i, bytes) in chunk.as_chunks::<4>().0.iter().enumerate() {
            x[i] = u32::from_le_bytes(*bytes);
        }
        let [mut al, mut bl, mut cl, mut dl, mut el] = h;
        let [mut ar, mut br, mut cr, mut dr, mut er] = h;
        for j in 0..80 {
            let r = j / 16;
            let tl = al
                .wrapping_add(f(r, bl, cl, dl))
                .wrapping_add(x[RL[j]])
                .wrapping_add(KL[r])
                .rotate_left(SL[j])
                .wrapping_add(el);
            al = el;
            el = dl;
            dl = cl.rotate_left(10);
            cl = bl;
            bl = tl;

            let tr = ar
                .wrapping_add(f(4 - r, br, cr, dr))
                .wrapping_add(x[RR[j]])
                .wrapping_add(KR[r])
                .rotate_left(SR[j])
                .wrapping_add(er);
            ar = er;
            er = dr;
            dr = cr.rotate_left(10);
            cr = br;
            br = tr;
        }
        let t = h[1].wrapping_add(cl).wrapping_add(dr);
        h[1] = h[2].wrapping_add(dl).wrapping_add(er);
        h[2] = h[3].wrapping_add(el).wrapping_add(ar);
        h[3] = h[4].wrapping_add(al).wrapping_add(br);
        h[4] = h[0].wrapping_add(bl).wrapping_add(cr);
        h[0] = t;
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[12 + 4 * i..16 + 4 * i].copy_from_slice(&word.to_le_bytes());
    }
    out
}

fn modexp(input: &[u8]) -> (bool, Vec<u8>) {
    const MAX_MODEXP_LEN: usize = 1024;
    let read_slice = |from: usize, len: usize| -> Vec<u8> {
        let mut buf = vec![0u8; len];
        if from < input.len() {
            let avail = (input.len() - from).min(len);
            buf[..avail].copy_from_slice(&input[from..from + avail]);
        }
        buf
    };
    let b_len = U256::from_be_bytes(&read_slice(0, 32));
    let e_len = U256::from_be_bytes(&read_slice(32, 32));
    let m_len = U256::from_be_bytes(&read_slice(64, 32));
    if b_len.is_zero() && m_len.is_zero() {
        return (true, Vec::new());
    }
    let (Some(bl), Some(el), Some(ml)) = (
        b_len.as_usize().filter(|n| *n <= MAX_MODEXP_LEN),
        e_len.as_usize().filter(|n| *n <= MAX_MODEXP_LEN),
        m_len.as_usize().filter(|n| *n <= MAX_MODEXP_LEN),
    ) else {
        return (false, Vec::new());
    };
    if ml == 0 {
        return (true, Vec::new());
    }
    let base_bytes = read_slice(96, bl);
    let exp_bytes = read_slice(96 + bl, el);
    let mod_bytes = read_slice(96 + bl + el, ml);
    if mod_bytes.iter().all(|b| *b == 0) {
        return (true, vec![0u8; ml]);
    }

    fn trim(v: &mut Vec<u32>) {
        while v.last() == Some(&0) {
            v.pop();
        }
    }
    fn from_be(bytes: &[u8]) -> Vec<u32> {
        let mut limbs = Vec::with_capacity(bytes.len().div_ceil(4));
        let mut i = bytes.len();
        while i > 0 {
            let start = i.saturating_sub(4);
            let mut w = 0u32;
            for &b in &bytes[start..i] {
                w = (w << 8) | u32::from(b);
            }
            limbs.push(w);
            i = start;
        }
        trim(&mut limbs);
        limbs
    }
    fn bit_len(a: &[u32]) -> usize {
        match a.last() {
            None => 0,
            Some(&top) => (a.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }
    fn shl(a: &[u32], bits: usize) -> Vec<u32> {
        if a.is_empty() {
            return Vec::new();
        }
        let word_shift = bits / 32;
        let bit_shift = (bits % 32) as u32;
        let mut out = vec![0u32; word_shift + a.len() + usize::from(bit_shift != 0)];
        let mut carry = 0u64;
        for (i, &limb) in a.iter().enumerate() {
            let v = (u64::from(limb) << bit_shift) | carry;
            out[word_shift + i] = v as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            out[word_shift + a.len()] = carry as u32;
        }
        trim(&mut out);
        out
    }
    fn ge(a: &[u32], b: &[u32]) -> bool {
        if a.len() != b.len() {
            return a.len() > b.len();
        }
        for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
            if x != y {
                return x > y;
            }
        }
        true
    }
    fn sub_in_place(a: &mut Vec<u32>, b: &[u32]) {
        let mut borrow = 0i64;
        for (i, limb) in a.iter_mut().enumerate() {
            let bi = i64::from(*b.get(i).unwrap_or(&0));
            let diff = i64::from(*limb) - bi - borrow;
            if diff < 0 {
                *limb = (diff + (1i64 << 32)) as u32;
                borrow = 1;
            } else {
                *limb = diff as u32;
                borrow = 0;
            }
        }
        trim(a);
    }
    fn rem(a: &[u32], m: &[u32]) -> Vec<u32> {
        let mut r = a.to_vec();
        trim(&mut r);
        let mb = bit_len(m);
        while bit_len(&r) >= mb && ge(&r, m) {
            let mut shift = bit_len(&r) - mb;
            let mut shifted = shl(m, shift);
            if !ge(&r, &shifted) {
                shift -= 1;
                shifted = shl(m, shift);
            }
            sub_in_place(&mut r, &shifted);
        }
        r
    }
    fn mul_mod(a: &[u32], b: &[u32], m: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut prod = vec![0u32; a.len() + b.len()];
        for (i, &ai) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &bj) in b.iter().enumerate() {
                let acc = u64::from(prod[i + j]) + u64::from(ai) * u64::from(bj) + carry;
                prod[i + j] = acc as u32;
                carry = acc >> 32;
            }
            prod[i + b.len()] = prod[i + b.len()].wrapping_add(carry as u32);
        }
        trim(&mut prod);
        rem(&prod, m)
    }

    let m = from_be(&mod_bytes);
    let base = rem(&from_be(&base_bytes), &m);
    let mut res = rem(&[1u32], &m);
    for &byte in &exp_bytes {
        for bit in (0..8).rev() {
            res = mul_mod(&res, &res, &m);
            if (byte >> bit) & 1 != 0 {
                res = mul_mod(&res, &base, &m);
            }
        }
    }
    let mut out = vec![0u8; ml];
    for (i, &limb) in res.iter().enumerate() {
        let bytes = limb.to_be_bytes();
        for (k, &b) in bytes.iter().rev().enumerate() {
            let pos = 4 * i + k;
            if pos < ml {
                out[ml - 1 - pos] = b;
            }
        }
    }
    (true, out)
}

fn precompile(to: U256, input: &[u8]) -> Option<(bool, Vec<u8>)> {
    if !to.fits_u64() {
        return None;
    }
    match to.low_u64() {
        2 => Some((true, sha256(input).to_vec())),
        3 => Some((true, ripemd160_evm(input).to_vec())),
        crate::interp::IDENTITY => Some((true, input.to_vec())),
        5 => Some(modexp(input)),
        _ => None,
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
    let mut answered: Vec<AnsweredWord> = Vec::new();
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
                (op::SLOAD, [slot, ..])
                    if loads.len() < NOTED && !loads.iter().any(|(s, _)| s == slot) =>
                {
                    loads.push((*slot, m.sload(*slot)));
                }
                (o @ (op::LT | op::GT | op::SLT | op::SGT | op::EQ), [a, b, ..]) => {
                    let mut pairs: Vec<(U256, U256)> = Vec::new();
                    if a != b {
                        pairs.push((*a, *b));
                        pairs.push((*b, *a));
                    }
                    // For strict inequalities that evaluated to false, also suggest crossing
                    // the boundary by 1 so `x > limit` / `x < limit` can be satisfied.
                    match o {
                        op::LT if a >= b => {
                            if !b.is_zero() {
                                pairs.push((*a, b.wrapping_sub(U256::ONE)));
                            }
                            if *a != U256::MAX {
                                pairs.push((*b, a.wrapping_add(U256::ONE)));
                            }
                        }
                        op::GT if a <= b => {
                            if *b != U256::MAX {
                                pairs.push((*a, b.wrapping_add(U256::ONE)));
                            }
                            if !a.is_zero() {
                                pairs.push((*b, a.wrapping_sub(U256::ONE)));
                            }
                        }
                        op::SLT if a.scmp(b) != std::cmp::Ordering::Less => {
                            let smin = U256::ONE << 255;
                            let smax = smin.wrapping_sub(U256::ONE);
                            if *b != smin {
                                pairs.push((*a, b.wrapping_sub(U256::ONE)));
                            }
                            if *a != smax {
                                pairs.push((*b, a.wrapping_add(U256::ONE)));
                            }
                        }
                        op::SGT if a.scmp(b) != std::cmp::Ordering::Greater => {
                            let smin = U256::ONE << 255;
                            let smax = smin.wrapping_sub(U256::ONE);
                            if *b != smax {
                                pairs.push((*a, b.wrapping_add(U256::ONE)));
                            }
                            if *a != smin {
                                pairs.push((*b, a.wrapping_sub(U256::ONE)));
                            }
                        }
                        _ => {}
                    }
                    for (mine, other) in pairs {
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
                    // use one instruction. Pure deterministic precompiles (SHA2-256,
                    // RIPEMD-160, IDENTITY, MODEXP) with zero value are pure arithmetic and
                    // keep no state, whatever call opcode invokes them.
                    // A call goes to the low twenty bytes of the word it is given, whatever
                    // the code left above them.
                    let to = call.addr & expr::mask_bits(160);
                    let (success, data) = if let Some(said) = precompile(to, &call.input) {
                        if to != U256::from_u64(crate::interp::IDENTITY) {
                            let room = call.out_len.as_usize();
                            short |= said.0 && room.is_none_or(|n| said.1.len() < n);
                            if !call.value.is_zero() {
                                calls.push(Called {
                                    kind: call.kind,
                                    to,
                                    value: call.value,
                                    input: call.input,
                                });
                            }
                        }
                        said
                    } else {
                        // An account that holds no code answers nothing and never fails.
                        // The first few addresses hold none and answer all the same.
                        let built_in = crate::interp::built_in(to);
                        let call_idx = calls.len();
                        let overrides: Vec<(usize, U256)> = input
                            .answers
                            .range((call_idx, 0)..=(call_idx, usize::MAX))
                            .map(|(&(_, w), &v)| (w, v))
                            .collect();
                        let said = if host.extcodesize(to).is_zero() && !built_in {
                            (true, Vec::new())
                        } else if overrides.is_empty() {
                            answer(input.seed, call_idx, input.timestamp)
                        } else {
                            let (_, mut buf) = answer(input.seed, call_idx, input.timestamp);
                            let max_w = overrides.iter().map(|(w, _)| *w).max().unwrap_or(0);
                            let need = (max_w + 1) * 32;
                            if buf.len() < need {
                                buf.resize(need, 0);
                            }
                            for (w, v) in overrides {
                                buf[32 * w..32 * (w + 1)].copy_from_slice(&v.to_be_bytes());
                            }
                            (true, buf)
                        };
                        for (w, chunk) in said.1.as_chunks::<32>().0.iter().take(4).enumerate() {
                            if answered.len() < NOTED {
                                answered.push(AnsweredWord {
                                    call: call_idx,
                                    word: w,
                                    value: U256::from_be_bytes(chunk),
                                });
                            }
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
    // Comparisons recorded inside a timed-out loop reflect mid-loop counters rather than exit
    // conditions. Replace them with small-length mutations for the earliest huge loaded slot
    // so array or string length slots are shrunk before any loop element slots.
    if effect.is_none() {
        wanted.clear();
        if let Some((slot, _)) = loads.iter().find(|(_, val)| val.bits() > 10) {
            for small in [U256::ZERO, U256::from_u64(4)] {
                let change = Change::Stored(*slot, small);
                wanted.retain(|w| *w != change);
                wanted.push(change);
            }
        }
    }
    Ran {
        effect,
        short,
        wanted,
        first_load: loads.first().map(|(slot, _)| *slot),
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
        // Half the calls start on unset storage (empty arrays/strings and zero flags),
        // avoiding runaway loops over huge random 256-bit storage lengths while the other
        // half still exercises arbitrary pre-existing storage.
        unset: below(rng, 2) == 0,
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

fn panic_code(failure: &[u8]) -> Option<U256> {
    (failure.len() == 36 && failure[..4] == [0x4e, 0x48, 0x7b, 0x71])
        .then(|| U256::from_be_bytes(&failure[4..36]))
}

fn same_built_in(a: &[u8], b: &[u8]) -> bool {
    match (a.is_empty(), b.is_empty(), panic_code(a), panic_code(b)) {
        (true, true, _, _) => true,
        // Pre-0.8 compilers give no data on built-in failures where 0.8+ gives Panic(code).
        (true, _, _, Some(_)) | (_, true, Some(_), _) => true,
        // When both report Solidity Panic(uint256), the exact panic code must match.
        (_, _, Some(ca), Some(cb)) => ca == cb,
        _ => false,
    }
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
    a == b || (fails && (worded || same_built_in(&a.data, &b.data)))
}

fn flatten_static<'a>(ty: &'a str, out: &mut Vec<&'a str>) -> bool {
    let ty = ty.trim();
    if let Some(inner) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
        return crate::abi::split_top(inner)
            .into_iter()
            .all(|part| flatten_static(part, out));
    }
    if let Some(open) = ty.rfind('[').filter(|_| ty.ends_with(']')) {
        let Ok(n) = ty[open + 1..ty.len() - 1].parse::<usize>() else {
            return false;
        };
        if n > MAX_FIXED {
            return false;
        }
        let inner = &ty[..open];
        return (0..n).all(|_| flatten_static(inner, out));
    }
    if fits(ty, U256::ZERO).is_some() {
        out.push(ty);
        true
    } else {
        false
    }
}

// An argument set to the far side of a comparison can stop fitting its type.
fn still_well_formed(entry: &Entry, change: &Change) -> bool {
    let Change::Argument(i, v) = change else {
        return true;
    };
    let mut flat = Vec::new();
    let plain = types_of(&entry.signature)
        .into_iter()
        .all(|t| flatten_static(t, &mut flat));
    plain && flat.get(*i).and_then(|t| fits(t, *v)) == Some(true)
}

struct SavedState {
    caller: U256,
    timestamp: U256,
    storage: BTreeMap<U256, U256>,
}

/* One call in four comes after others. The original is first called as its users would
have called it, on storage nobody has written, and the call finds what those calls
left. Storage drawn by chance is almost never what the code's own writes add up to. */
fn drawn_call(
    original: &[u8],
    entries: &[Entry],
    entry: &Entry,
    from: &mut Source<'_>,
    states: &[SavedState],
) -> Input {
    let mut input = draw(entry, from);
    if below(&mut from.rng, 4) != 0 {
        return input;
    }
    input.unset = true;
    let same_actor = below(&mut from.rng, 2) == 0;
    let mut clock = input.timestamp;
    if !states.is_empty() && below(&mut from.rng, 2) == 0 {
        let idx = below(&mut from.rng, states.len() as u64) as usize;
        let saved = &states[idx];
        input
            .stored
            .extend(saved.storage.iter().map(|(k, v)| (*k, *v)));
        if same_actor {
            input.caller = saved.caller;
            input.origin = saved.caller;
        }
        clock = saved.timestamp;
    }
    let prefix_len = 1 + below(&mut from.rng, 3) as usize;
    for _ in 0..prefix_len {
        let earlier = &entries[below(&mut from.rng, entries.len() as u64) as usize];
        let mut before = draw(earlier, from);
        before.unset = true;
        if same_actor {
            before.caller = input.caller;
            before.origin = input.caller;
        }
        before.timestamp = clock;
        before.stored = input.stored.clone();
        let left = run(original, &before, STEPS, None, None).effect;
        let left = left.filter(|effect| effect.ok);
        input
            .stored
            .extend(left.into_iter().flat_map(|effect| effect.storage));
        clock = clock.wrapping_add(U256::from_u64(1 + below(&mut from.rng, 3600)));
    }
    input.timestamp = clock;
    input
}

pub fn compare(original: &[u8], candidate: &[u8], entries: &[Entry], runs: usize) -> Report {
    let mut reached = HashSet::new();
    let mut functions = Vec::new();
    let mut states: Vec<SavedState> = Vec::new();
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
        let mut queued_for_root = 0usize;
        while drawn < runs || !queue.is_empty() {
            let (input, depth) = queue.pop().unwrap_or_else(|| {
                drawn += 1;
                queued_for_root = 0;
                (drawn_call(original, entries, entry, &mut from, &states), 0)
            });
            if entry.loose && !input.well_formed {
                continue;
            }
            let branches_before = reached.len();
            let queue_before = queue.len();
            let queued_before = queued_for_root;
            let a = run(original, &input, STEPS, Some(&mut reached), None);
            let first_load = a.first_load;
            let new_branch = reached.len() > branches_before;
            let did_not_return = a.effect.as_ref().is_none_or(|e| !e.ok);
            // The last comparisons of a run are the ones that decided how it ended.
            // Follow deeper when a function has not returned yet or when a mutation
            // reached a new branch, bounded per drawn root so runtime stays predictable.
            let follow_limit = if depth < DEPTH {
                FOLLOWED
            } else if depth < DEEP_DEPTH
                && (new_branch || (did_not_return && checked.returned == 0))
            {
                FOLLOWED_DEEP
            } else {
                0
            };
            if follow_limit > 0 && queued_for_root < MAX_QUEUED {
                for change in a
                    .wanted
                    .iter()
                    .rev()
                    .filter(|c| !input.already_has(c))
                    .take(follow_limit)
                {
                    if queued_for_root >= MAX_QUEUED {
                        break;
                    }
                    let mut next = input.with(change);
                    next.well_formed &= still_well_formed(entry, change);
                    queue.push((next, depth + 1));
                    queued_for_root += 1;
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
            // Only record states built from clean unset storage so random huge words never
            // poison stateful prefixes with runaway array or string lengths.
            if input.unset && a.ok && !a.storage.is_empty() && states.len() < MAX_SAVED_STATES {
                let mut combined = input.stored.clone();
                combined.extend(a.storage.iter().map(|(k, v)| (*k, *v)));
                if !states.iter().any(|s| s.storage == combined) {
                    states.push(SavedState {
                        caller: input.caller,
                        timestamp: input.timestamp,
                        storage: combined,
                    });
                }
            }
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
            if entry.loose && !b.ok && panic_code(&b.data) == Some(U256::from_u64(0x22)) {
                // Do not fan out mutations from a corrupt storage bytes encoding. On a root
                // draw, replace them with valid short and long storage bytes encodings.
                queue.truncate(queue_before);
                queued_for_root = queued_before;
                if depth == 0 {
                    if let Some(slot) = first_load {
                        let short_abc = (U256::from_u64(0x616263) << 232) | U256::from_u64(6);
                        let long_33 = U256::from_u64(67);
                        for encoded in [short_abc, long_33] {
                            let change = Change::Stored(slot, encoded);
                            if !input.already_has(&change) && queued_for_root < MAX_QUEUED {
                                queue.push((input.with(&change), depth + 1));
                                queued_for_root += 1;
                            }
                        }
                    }
                }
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
            let input = drawn_call(code, entries, entry, &mut from, &[]);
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

    #[test]
    fn loose_mode_requires_matching_solidity_panic_codes() {
        let panic = |code_val: u64| {
            let mut data = vec![0x4e, 0x48, 0x7b, 0x71];
            data.extend(word(U256::from_u64(code_val)));
            Effect {
                ok: false,
                data,
                ..Effect::default()
            }
        };
        let empty = Effect {
            ok: false,
            data: Vec::new(),
            ..Effect::default()
        };
        let overflow = panic(0x11);
        let div_zero = panic(0x12);
        let oob = panic(0x32);

        assert!(same(&overflow, &overflow, true));
        assert!(same(&overflow, &overflow, false));
        assert!(!same(&overflow, &div_zero, true));
        assert!(!same(&overflow, &oob, true));
        assert!(!same(&div_zero, &oob, true));
        assert!(same(&empty, &overflow, true));
        assert!(!same(&empty, &overflow, false));
    }

    #[test]
    fn deterministic_precompiles_match_evm_vectors() {
        assert_eq!(
            crate::hex::encode(&sha256(b"")),
            "0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            crate::hex::encode(&sha256(b"abc")),
            "0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            crate::hex::encode(&ripemd160_evm(b"")),
            "0x0000000000000000000000009c1185a5c5e9fc54612808977ee8f548b2258d31"
        );
        assert_eq!(
            crate::hex::encode(&ripemd160_evm(b"abc")),
            "0x0000000000000000000000008eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
        );

        let mut inp = Vec::new();
        inp.extend(word(U256::from_u64(1)));
        inp.extend(word(U256::from_u64(1)));
        inp.extend(word(U256::from_u64(1)));
        inp.extend([3u8, 5u8, 13u8]);
        assert_eq!(modexp(&inp), (true, vec![9u8]));

        let p =
            crate::hex::decode("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f")
                .unwrap();
        let mut big = Vec::new();
        big.extend(word(U256::from_u64(1)));
        big.extend(word(U256::from_u64(2)));
        big.extend(word(U256::from_u64(32)));
        big.push(2u8);
        big.extend([0x01u8, 0x00u8]);
        big.extend(&p);
        let (ok, out) = modexp(&big);
        assert!(ok);
        assert_eq!(U256::from_be_bytes(&out), U256::from_u64(0x1_0000_03d1));

        let mut zero_mod = Vec::new();
        zero_mod.extend(word(U256::from_u64(1)));
        zero_mod.extend(word(U256::from_u64(1)));
        zero_mod.extend(word(U256::from_u64(4)));
        zero_mod.extend([3u8, 5u8, 0, 0, 0, 0]);
        assert_eq!(modexp(&zero_mod), (true, vec![0u8; 4]));

        let mut mod_one = Vec::new();
        mod_one.extend(word(U256::from_u64(1)));
        mod_one.extend(word(U256::from_u64(0)));
        mod_one.extend(word(U256::from_u64(1)));
        mod_one.extend([3u8, 1u8]);
        assert_eq!(modexp(&mod_one), (true, vec![0u8]));
    }

    #[test]
    fn sha256_precompile_call_returns_real_digest_regardless_of_call_opcode() {
        let make = |opcode: &str, value_push: &str| {
            let hex = format!(
                "6261626360e81b6000526020602060036000{value_push}60025a{opcode}5060206020f3"
            );
            code(&hex)
        };
        let via_static = make("fa", "");
        let via_call = make("f1", "6000");
        let report = compare(&via_call, &via_static, &raw(), 8);
        assert!(report.equal(), "{:?}", report.functions[0].differs);

        let input = Input {
            calldata: Vec::new(),
            caller: U256::from_u64(ACTORS[0]),
            origin: U256::from_u64(ACTORS[0]),
            value: U256::ZERO,
            timestamp: U256::from_u64(1_700_000_000),
            stored: BTreeMap::new(),
            unset: false,
            well_formed: true,
            seed: 1,
            answers: BTreeMap::new(),
        };
        let eff = run(&via_static, &input, STEPS, None, None).effect.unwrap();
        assert!(eff.ok);
        assert_eq!(
            crate::hex::encode(&eff.data),
            "0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn adaptive_deepening_reaches_four_chained_guards() {
        let mut bc = Vec::new();
        let magics: [(u8, u16); 4] = [
            (0x04, 0x1111),
            (0x24, 0x2222),
            (0x44, 0x3333),
            (0x64, 0x4444),
        ];
        for (off, magic) in magics {
            let next_pc = (bc.len() + 14) as u8;
            bc.extend([
                0x60,
                off,
                0x35,
                0x61,
                (magic >> 8) as u8,
                magic as u8,
                0x14,
                0x60,
                next_pc,
                0x57,
                0x60,
                0x00,
                0x60,
                0x00,
                0xfd,
                0x5b,
            ]);
            let jd = (bc.len() - 1) as u8;
            let len = bc.len();
            bc[len - 8] = jd;
        }
        bc.push(0x00);

        let entry = Entry {
            selector: Some(0x1234_5678),
            signature: "guarded(uint256,uint256,uint256,uint256)".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&bc, &bc, &[entry], 16);
        assert!(report.equal());
        assert!(
            report.functions[0].returned > 0,
            "4 chained guards should be reached via adaptive deepening"
        );
        assert_eq!(report.functions[0].unproven, None);
    }

    #[test]
    fn origin_and_masked_storage_owner_guards_are_reached() {
        let bc = code("60005473ffffffffffffffffffffffffffffffffffffffff16321460235760006000fd5b00");
        let entry = Entry {
            selector: Some(0x8456_cb59),
            signature: "pause()".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&bc, &bc, &[entry], 16);
        assert!(report.equal());
        assert!(report.functions[0].returned > 0);
        assert_eq!(report.functions[0].unproven, None);
    }

    #[test]
    fn shifted_bytes4_and_multiword_call_answers_are_mutated_without_truncation() {
        let bc = code(
            "6040600060006000600061beef5af150\
             3d604011603357\
             60005160e01c63150b7a021415603357\
             6020516142421415603357\
             00\
             5b60006000fd",
        );
        let entry = Entry {
            selector: Some(0xaaaa_1111),
            signature: "hook()".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&bc, &bc, &[entry], 24);
        assert!(report.equal());
        assert!(report.functions[0].returned > 0);
        assert_eq!(report.functions[0].unproven, None);
    }

    #[test]
    fn still_well_formed_supports_static_tuples_and_fixed_arrays() {
        let entry = Entry {
            selector: Some(0x1111_2222),
            signature: "submit((address,uint256,uint64,bool))".to_string(),
            loose: true,
            under: None,
        };
        assert!(still_well_formed(
            &entry,
            &Change::Argument(0, U256::from_u64(0xbeef))
        ));
        assert!(!still_well_formed(&entry, &Change::Argument(0, U256::MAX)));
        assert!(still_well_formed(
            &entry,
            &Change::Argument(2, U256::from_u64(1_700_000_100))
        ));
        assert!(!still_well_formed(
            &entry,
            &Change::Argument(2, U256::ONE << 64)
        ));
        assert!(still_well_formed(&entry, &Change::Argument(3, U256::ONE)));
        assert!(!still_well_formed(
            &entry,
            &Change::Argument(3, U256::from_u64(2))
        ));
    }

    #[test]
    fn runaway_storage_length_loop_is_shrunk_and_proven() {
        let bc = code("60005b8060005411156012576001016002565b00");
        let entry = Entry {
            selector: Some(0x2222_3333),
            signature: "sum()".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&bc, &bc, &[entry], 8);
        assert!(report.equal());
        assert_eq!(report.functions[0].unproven, None);
        assert!(report.functions[0].returned > 0);
    }

    #[test]
    fn timeout_shrinking_prioritizes_length_slot_over_loop_element_slots() {
        let bc = code("60005b806005541115601957806110000154506001016002565b00");
        let entry = Entry {
            selector: Some(0x7f71_3b76),
            signature: "smallSum()".to_string(),
            loose: false,
            under: None,
        };
        let report = compare(&bc, &bc, &[entry], 8);
        assert!(report.equal());
        assert_eq!(report.functions[0].unproven, None);
        assert!(report.functions[0].returned > 0);
        assert!(
            report.functions[0].unsettled * 3 < report.functions[0].runs,
            "unsettled={} runs={}",
            report.functions[0].unsettled,
            report.functions[0].runs
        );
    }

    #[test]
    fn loose_panic_0x22_does_not_fan_out_and_seeds_valid_storage_bytes() {
        let original = code("600254600116600a57005b00");
        let candidate = code(
            "60025480600116601457\
             60ff16603e10601f5700\
             5b60011c602011601f5700\
             5b7f4e487b7100000000000000000000000000000000000000000000000000000000600052\
             602260045260246000fd",
        );
        let entry = Entry {
            selector: Some(0xfde0_e7a8),
            signature: "blob()".to_string(),
            loose: true,
            under: None,
        };
        let report = compare(&original, &candidate, &[entry], 16);
        assert!(report.equal(), "{:?}", report.functions[0].differs);
        assert_eq!(report.functions[0].unproven, None);
        assert!(report.functions[0].returned > 0);
    }
}
