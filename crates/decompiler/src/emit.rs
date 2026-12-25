use crate::expr::{self, kind, ExprId, Node};
use crate::keccak;
use crate::lift::{self, Lifted, Stmt, Term, FREE_POINTER};
use crate::opcode as op;
use crate::sigs;
use crate::solidity;
use crate::types::{self, Ty};
use crate::u256::U256;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

const HASHED_SLOTS: u64 = 4096;

const HASH_OFFSET_RANGE: i64 = 16;

// A slot below the hash is not an element of the array that starts at the hash.
pub fn array_element(c: U256) -> Option<(U256, u64)> {
    let (root, k) = hashed_slot(c)?;
    u64::try_from(k).ok().map(|k| (root, k))
}

pub fn hashed_slot(c: U256) -> Option<(U256, i64)> {
    static TABLE: OnceLock<HashMap<U256, (u64, i64)>> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut t = HashMap::new();
        for s in 0..HASHED_SLOTS {
            let h = U256::from_be_bytes(&keccak::keccak256(&U256::from_u64(s).to_be_bytes()));
            for k in -HASH_OFFSET_RANGE..=HASH_OFFSET_RANGE {
                let key = if k >= 0 {
                    h.wrapping_add(U256::from_u64(k as u64))
                } else {
                    h.wrapping_sub(U256::from_u64((-k) as u64))
                };
                t.entry(key).or_insert((s, k));
            }
        }
        t
    });
    if c.bits() < 200 {
        return None;
    }
    table.get(&c).map(|(s, k)| (U256::from_u64(*s), *k))
}

fn offset_index(idx: &str, k: i64) -> String {
    match k {
        0 => idx.to_string(),
        k if k > 0 => format!("{} + {}", idx, k),
        k => format!("{} - {}", idx, -k),
    }
}

pub fn is_plain_index(e: ExprId) -> bool {
    if expr::as_const(e).is_some() {
        return false;
    }
    match expr::node(e) {
        Node::Keccak(..) => false,
        Node::Op(op::ADD, v) => !v.iter().any(|x| matches!(expr::node(*x), Node::Keccak(..))),
        _ => true,
    }
}

fn fixed_array_base(c: U256, bases: &BTreeSet<U256>) -> Option<(U256, U256)> {
    if c.bits() > 32 {
        return None;
    }
    let b = *bases.range(..=c).next_back()?;
    let off = c.wrapping_sub(b);
    if off.low_u64() < 16 {
        Some((b, off))
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MappingLayout {
    #[default]
    Solidity,
    Vyper,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SlotSpace {
    Persistent,
    Transient,
}

impl SlotSpace {
    pub fn from_transient(transient: bool) -> SlotSpace {
        if transient {
            SlotSpace::Transient
        } else {
            SlotSpace::Persistent
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PayloadKind {
    Return,
    Revert,
}

#[derive(Clone, Debug, Default)]
pub struct Names {
    pub callee_reads: Option<std::sync::Arc<HashMap<usize, crate::lift::MemoryReads>>>,
    pub code: std::sync::Arc<Vec<u8>>,
    pub call_starts: HashSet<ExprId>,
    pub params: HashMap<u32, String>,
    pub in_helper: bool,
    pub aliases: HashMap<ExprId, String>,
    pub fields: HashMap<(U256, u32, u32), String>,
    pub field_types: HashMap<(U256, u32, u32), String>,
    pub args: HashMap<u32, String>,
    pub narrow: HashSet<String>,
    pub callee_names: HashMap<usize, String>,
    pub callee_params: std::sync::Arc<HashMap<usize, Vec<String>>>,
    pub payload_overrides: RefCell<HashMap<ExprId, String>>,
    pub blocks: Option<Blocks>,
    pub storage: HashMap<U256, String>,
    pub members: HashMap<(U256, u64), String>,
    pub member_fields: HashMap<(U256, u64, u32, u32), String>,
    pub struct_depth: HashMap<U256, usize>,
    pub array_bases: BTreeSet<U256>,
    pub stale: RefCell<HashMap<ExprId, String>>,
    pub block_stale: RefCell<Vec<ExprId>>,
    pub forwarded: RefCell<HashMap<ExprId, String>>,
    pub forward_places: RefCell<HashMap<ExprId, ExprId>>,
    pub bound: HashMap<ExprId, ExprId>,
    pub temp_seq: RefCell<u32>,
    pub seqs: RefCell<HashMap<u32, u32>>,
    pub vars: RefCell<HashMap<u32, u32>>,
    pub layout: MappingLayout,
    pub hide_checked: bool,
    pub checked: Option<Checked>,
    pub gas_named: RefCell<HashSet<ExprId>>,
    // Each word old code had its last call write the answer to, with the call and the
    // place of the word in the answer.
    pub answers: RefCell<HashMap<ExprId, (u32, u64)>>,
    pub offsets: Offsets,
    pub bare: RefCell<HashMap<ExprId, (String, u8)>>,
    pub temps: RefCell<Vec<(String, String)>>,
    // The temporaries that hold the outcome of a test, which a file declares a flag.
    pub flags: RefCell<HashSet<String>>,
    pub temp_of: RefCell<HashMap<ExprId, String>>,
    pub pure_callees: HashSet<usize>,
    pub event_marks: Option<EventMarks>,
    pub bools: HashSet<ExprId>,
    pub addresses: HashSet<ExprId>,
    pub return_types: Vec<String>,
    // Blocks of memory the function keeps to itself, shown as local values, with the
    // number of words each holds.
    pub scalars: HashMap<u32, u64>,
    pub lengths: HashMap<u32, u64>,
    // Blocks the text has taken from free memory so far, which it may then write to.
    pub taken: RefCell<HashSet<u32>>,
    // Blocks whose taking the text stated ahead of the statement that takes them. Each
    // other way to a block states its own taking.
    pub ahead: RefCell<HashSet<u32>>,
    // Blocks that hold an argument the header declares as held in memory.
    pub held: RefCell<HashSet<u32>>,
    /* Blocks the code lays the data of a call out in without taking them. A file writes
    such a block the same way and takes it as the call is made. */
    pub open: HashSet<u32>,
    // Addresses of one-word blocks that are handed on as the word.
    pub handed: HashMap<ExprId, u32>,
    pub bool_fields: HashSet<(U256, u32, u32)>,
    pub bool_returns: Vec<bool>,
    pub storage_types: HashMap<U256, String>,
    pub param_types: HashMap<u32, String>,
    pub arg_types: HashMap<u32, String>,
    pub dyn_arrays: HashSet<U256>,
    pub elem_types: HashMap<U256, String>,
    pub array_resizers: HashSet<usize>,
    pub memo: RefCell<HashMap<ExprId, (String, u8)>>,
    pub memory: Memory,
    // The highest fixed place the text reaches, and the lowest place it reads its own
    // code from other than as a number.
    pub reach: std::cell::Cell<u64>,
}

// How the text shows the memory of the code.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Memory {
    // A block the code takes has a name, and a place is a step into a block.
    #[default]
    Named,
    /* Vyper gives every value a fixed place in memory and keeps nothing where Solidity
    keeps the start of free memory. A file that is built has that memory as it is, moved
    up past the words a Solidity compiler keeps for itself. */
    Framed,
    /* Code that starts with free memory at a known place may name every place in
    memory by number, where a compiler folded the start into the sums. The text then
    keeps those numbers and takes memory as the code does, and it says what the code
    says in a file whose memory is laid out the same from the first line to the last. */
    Numbered,
}

// Where the memory of framed code starts in a file.
pub const FRAME: u64 = 0x80;

// Where a Solidity compiler puts the first block, past the words it keeps for itself.
pub const FIRST_BLOCK: u64 = 0x80;

fn framed_at(off: ExprId, n: &Names) -> ExprId {
    if n.memory != Memory::Framed {
        return off;
    }
    let fixed = expr::split_offset(off).1;
    if fixed.fits_u64() {
        n.reach
            .set(n.reach.get().max(fixed.low_u64().saturating_add(WORD)));
    }
    expr::add_const(off, U256::from_u64(FRAME))
}

fn code_word(at: u64, n: &Names) -> String {
    let mut word = [0u8; 32];
    let held = n.code.get(at as usize..).unwrap_or(&[]);
    let length = held.len().min(32);
    word[..length].copy_from_slice(&held[..length]);
    literal_word(U256::from_be_bytes(&word))
}

/* Bytes the code copies out of itself at a fixed place are the same in every call, and
a file built from this text has other code at that place, so the text has to carry the
bytes. A last word that is not whole is written as the 32 bytes that end where the copy
ends, so nothing past the copy changes. Text is left for the printer to show as text,
except where memory is kept by number, where text is bytes like any other. */
fn fmt_code_stores(dest: ExprId, src: ExprId, len: ExprId, n: &Names) -> Option<String> {
    let at = expr::as_const(src)?.as_usize()?;
    let size = expr::as_const(len)?.as_usize()?;
    let bytes = n.code.get(at..at.checked_add(size)?)?;
    let shown_as_text =
        n.memory != Memory::Numbered && code_text(op::CODECOPY, src, len, n).is_some();
    if size == 0 || shown_as_text {
        return None;
    }
    let to = |k: usize| fmt_mem_off(expr::add_const(dest, U256::from_u64(k as u64)), n);
    let word = WORD as usize;
    if size < word {
        let single = |(k, b): (usize, &u8)| format!("_store8({}, {b});", to(k));
        let stores: Vec<String> = bytes.iter().enumerate().map(single).collect();
        return Some(stores.join("\n"));
    }
    let whole = (0..size / word).map(|k| k * word);
    let last = (!size.is_multiple_of(word)).then_some(size - word);
    let stores = whole.chain(last).map(|k| {
        let held = U256::from_be_bytes(&bytes[k..k + word]);
        format!("_store({}, {});", to(k), literal_word(held))
    });
    Some(stores.collect::<Vec<String>>().join("\n"))
}

/* Code reads itself for the values it was deployed with. What it reads is the bytes this
text was made from, so a read at a fixed place is the number that stands there. A read at
a place worked out as the code runs goes to a copy of those bytes the file keeps. */
fn fmt_code_copy(dest: ExprId, src: ExprId, len: ExprId, n: &Names) -> String {
    let to = |k: u64| fmt_mem_off(expr::add_const(dest, U256::from_u64(k)), n);
    if matches!(expr::node(src), Node::Env(op::CODESIZE, _)) {
        return format!(
            "_copy_calldata({}, msg.data.length, {});",
            to(0),
            fmt_expr(len, n)
        );
    }
    let fixed = |e: ExprId| {
        expr::as_const(e)
            .filter(|c| c.fits_u64())
            .map(|c| c.low_u64())
    };
    match (fixed(src), fixed(len)) {
        (Some(at), Some(size)) if size.is_multiple_of(WORD) && size <= 32 * WORD => {
            let words = (0..size / WORD)
                .map(|k| format!("_store({}, {});", to(k * WORD), code_word(at + k * WORD, n)));
            words.collect::<Vec<String>>().join(" ")
        }
        _ => {
            let (from, at) = fmt_code_place(src, n);
            format!("_code({}, {from}, {at}, {});", to(0), fmt_expr(len, n))
        }
    }
}

fn fmt_code_place(src: ExprId, n: &Names) -> (String, String) {
    let (base, fixed) = expr::split_offset(src);
    let from = base.map_or("0".to_string(), |b| fmt_expr(b, n));
    (from, fixed.to_decimal())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arithmetic {
    Tested,
    Untested,
    Exempt,
}

pub type Site = (usize, usize);

#[derive(Clone, Debug, Default)]
pub struct Checked {
    ops: HashMap<ExprId, Vec<Site>>,
    divisors: HashMap<ExprId, Vec<Site>>,
    untold: HashSet<ExprId>,
    limits: HashMap<ExprId, Limits>,
    narrow: HashMap<ExprId, u32>,
    signed: HashMap<ExprId, u32>,
}

type Limits = Vec<(U256, Option<Site>)>;

impl Checked {
    /* A product with a constant is tested by holding the other factor to the largest
    value of a type divided by that constant. The division is done when the code is
    compiled, so only the quotient is left to compare with. */
    fn product_limit(&self, e: ExprId) -> Option<Vec<Site>> {
        self.product_limit_in(e).map(|(sites, _)| sites)
    }

    /* The sites of the tests, and the width of the type when it is narrower than a word.
    A factor that may be wider than the type is no number of that type, so its product
    does not say what was tested. */
    fn product_limit_in(&self, e: ExprId) -> Option<(Vec<Site>, Option<u32>)> {
        let Node::Op(op::MUL, v) = expr::node(e) else {
            return None;
        };
        let mut found: Option<(Vec<Site>, Option<u32>)> = None;
        for (x, k) in [(v[0], v[1]), (v[1], v[0])] {
            let Some(k) = expr::as_const(k).filter(|k| !k.is_zero()) else {
                continue;
            };
            let width = |limit: &U256| {
                let fits = |bytes: &u32| {
                    expr::mask_bits(8 * bytes) / k == *limit
                        && (*bytes == 32 || expr::value_bits(x) <= 8 * bytes)
                };
                (1..=32u32).rev().find(fits).map(|bytes| 8 * bytes)
            };
            for (limit, site) in self.limits.get(&x).into_iter().flatten() {
                let Some(bits) = width(limit) else {
                    continue;
                };
                let (sites, narrow) = found.get_or_insert_with(|| (Vec::new(), Some(bits)));
                sites.extend(site);
                *narrow = narrow.filter(|_| bits < 256).map(|n| n.min(bits));
            }
        }
        found
    }

    fn told_by(&self, values: Vec<ExprId>) -> HashSet<Site> {
        let mut told = HashSet::new();
        let mut seen = HashSet::new();
        let mut pending = values;
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            pending.extend(expr::children(e));
            let Node::Op(o, v) = expr::node(e) else {
                continue;
            };
            let quotient = matches!(o, op::DIV | op::SDIV | op::MOD | op::SMOD);
            if quotient || matches!(o, op::ADD | op::SUB | op::MUL) {
                told.extend(self.ops.get(&e).into_iter().flatten());
                told.extend(self.product_limit(e).into_iter().flatten());
            }
            if matches!(o, op::DIV | op::MOD | op::SMOD)
                || (o == op::SDIV && (self.ops.contains_key(&e) || sdiv_no_min_overflow(&v)))
            {
                told.extend(self.divisors.get(&v[1]).into_iter().flatten());
            }
        }
        told
    }
}

fn is_power_of_two_shift(x: ExprId) -> bool {
    match expr::node(x) {
        Node::Const(c) => c.is_power_of_two(),
        Node::Op(op::EXP, v) => expr::as_const(v[0]).is_some_and(|c| c.is_power_of_two()),
        _ => false,
    }
}

// Solidity 0.8 signed division also panics on INT_MIN / -1 where EVM wraps.
fn sdiv_no_min_overflow(v: &[ExprId]) -> bool {
    let min_i256 = U256::ONE << 255;
    expr::as_const(v[1]).is_some_and(|c| !c.is_zero() && c != U256::MAX)
        || is_power_of_two_shift(v[1])
        || expr::as_const(v[0]).is_some_and(|c| c != min_i256)
}

fn tested(set: &mut HashMap<ExprId, Vec<Site>>, e: ExprId, site: Option<Site>) {
    let sites = set.entry(e).or_default();
    if let Some(site) = site.filter(|s| !sites.contains(s)) {
        sites.push(site);
    }
}

// A test the code makes on the way to a panic, the code of the panic, and the test's
// place where it is a statement of its own.
type Guard = (ExprId, u64, Option<Site>);

fn panic_guards(l: &Lifted) -> Vec<Guard> {
    // The words of a panic are written on the way to a revert that several tests share.
    let panics = |mut node: usize| {
        for _ in 0..4 {
            let nd = &l.nodes[node];
            if !nd.stmts.iter().all(|s| matches!(s, Stmt::MStore { .. })) {
                return None;
            }
            match &nd.term {
                Term::Revert { data, .. } => return panic_code(data.as_deref()),
                Term::Jump(next) => node = *next,
                _ => return None,
            }
        }
        None
    };
    let mut guards: Vec<Guard> = Vec::new();
    for nd in &l.nodes {
        for (i, s) in nd.stmts.iter().enumerate() {
            if let Stmt::Require { cond, data, .. } = s {
                let code = panic_code(data.as_deref());
                guards.extend(code.map(|c| (*cond, c, Some((nd.id, i)))));
            }
        }
        if let Term::Branch { cond, t, f } = &nd.term {
            guards.extend(
                t.and_then(panics)
                    .map(|c| (expr::op1(op::ISZERO, *cond), c, None)),
            );
            guards.extend(panics(*f).map(|c| (*cond, c, None)));
        }
    }
    guards
}

// One side of a test held against the other, and how the test fails.
struct Sides {
    x: ExprId,
    y: ExprId,
    site: Option<Site>,
    signed: bool,
    // The test holds the two in order, as words.
    ordered: bool,
    // It fails for an `x` above `y`.
    fails_above: bool,
}

/* A result held against one of its own operands, or a quotient of one, is the test of
that result. Says whether the two say anything more: a limit of older code says nothing
of the sum it is part of. */
fn result_tested(found: &mut Checked, sides: &Sides) -> bool {
    let Sides {
        x,
        y,
        site,
        signed,
        ordered,
        fails_above,
    } = *sides;
    let within = |part: ExprId, whole: ExprId| {
        let part = expr::node(part);
        expr::contains(whole, &|n| *n == part)
    };
    match expr::node(x) {
        _ if within(x, y) => {}
        Node::Op(divided @ (op::DIV | op::SDIV), d) => {
            match expr::node(d[0]) {
                Node::Op(op::MUL, m) if m.contains(&d[1]) => {
                    tested(&mut found.ops, d[0], site);
                    // Divided again with its sign, the product is
                    // one of signed numbers.
                    if divided == op::SDIV {
                        found.signed.entry(d[0]).or_insert(256);
                    }
                }
                /* A limit divided by an operand is part of the test
                and tested by nothing itself: by nothing it gives
                nothing, where a file's own division would fail. */
                _ => {}
            }
        }
        // A division by a power of two is lifted as a shift.
        Node::Op(op::SHR, d) if doubled_by(d[1], d[0]) => {
            tested(&mut found.ops, d[1], site);
        }
        /* Two numbers of a narrow type differ by more than the
        type holds only when the difference wrapped, which is what
        a bare difference of words tests. The test has to fail for
        a difference above the limit, not for one below it. */
        Node::Op(op::SUB, d) if narrow_difference(&d, y) => {
            if fails_above {
                tested(&mut found.ops, x, site);
            }
        }
        /* A result held against one of its own operands is the test
        of that result. Sides against anything else it is only an
        operand of the difference the test guards. Sides against a
        number it is a sum in a type narrower than a word. A bare
        operator on whole words would not hold it to that number. */
        Node::Op(step, parts) if !expr::is_const(y) && parts.contains(&y) => {
            /* A sum that wrapped is less than its operand and a
            difference that wrapped is more. A test that fails the
            other way round is not the test the operator makes: the
            code added a number so large that the sum was lifted as
            a difference, or the reverse. */
            let other_way = ordered
                && match step {
                    op::ADD => fails_above,
                    op::SUB => !fails_above,
                    _ => false,
                };
            /* The largest or the smallest of a signed type with an
            operand added is the limit older code holds the other
            operand to. It is part of the test and wraps there. */
            let bound = |part: &ExprId| {
                expr::as_const(*part).is_some_and(|c| types::signed_bound(c).is_some())
            };
            if other_way || (signed && parts.iter().any(bound)) {
                return false;
            }
            tested(&mut found.ops, x, site);
            if signed {
                found.signed.entry(x).or_insert(256);
            }
        }
        _ => {}
    }
    true
}

// Solidity up to 0.8.15 tests a sum against max - y and a product against max / y.
fn older_limit_tested(found: &mut Checked, sides: &Sides) {
    let Sides {
        x, y, site, signed, ..
    } = *sides;
    let other = match expr::node(y) {
        Node::Op(op::SUB, w) if expr::is_const(w[0]) => Some((op::ADD, w[1])),
        Node::Op(op::NOT, w) => Some((op::ADD, w[0])),
        Node::Op(op::DIV, w) if expr::is_const(w[0]) => Some((op::MUL, w[1])),
        _ => None,
    };
    if let Some((o, z)) = other {
        /* The number the limit is worked out from is the largest or
        the smallest of a type, and the sum is tested in that type.
        Printed on whole words it would be held to the word's limit,
        so it is taken as tested only where both parts are of the
        type and the sum can be printed in it. */
        let from = match expr::node(y) {
            Node::Op(op::SUB | op::DIV, w) => expr::as_const(w[0]),
            _ => None,
        };
        let fits = |e: ExprId, bits: u32| expr::value_bits(e) <= bits;
        let bits = match (signed, from) {
            (true, Some(c)) => types::signed_bound(c).unwrap_or(256),
            (false, Some(c)) if c.is_low_mask() => c.bits(),
            _ => 256,
        };
        let extended = || sign_extended_to(x, bits) && sign_extended_to(z, bits);
        for sum in [expr::op2(o, x, z), expr::op2(o, z, x)] {
            if o == op::ADD && !matches!(expr::node(sum), Node::Op(op::ADD, _)) {
                continue;
            }
            if signed && (bits == 256 || extended()) {
                tested(&mut found.ops, sum, site);
                found.signed.entry(sum).or_insert(bits);
            } else if !signed && bits == 256 {
                tested(&mut found.ops, sum, site);
            } else if !signed && fits(x, bits) && fits(z, bits) {
                tested(&mut found.ops, sum, site);
                found.narrow.entry(sum).or_insert(bits);
            }
        }
    }
}

/* What a number an operand is held against says of the step the test guards. `code`
is the panic the test fails with. */
fn number_tested(found: &mut Checked, sides: &Sides, c: U256, code: u64) {
    let Sides {
        x,
        site,
        fails_above,
        ..
    } = *sides;
    let max = konst_max();
    // The largest and the smallest value of a type guard a step by one.
    if c.is_low_mask() {
        let stepped = expr::op2(op::ADD, x, expr::konst_u64(1));
        tested(&mut found.ops, stepped, site);
        if c.bits() < 256 {
            found.narrow.entry(stepped).or_insert(c.bits());
        }
    }
    if !fails_above && (!c).is_low_mask() {
        tested(
            &mut found.ops,
            expr::op2(op::SUB, x, expr::konst_u64(1)),
            site,
        );
    }
    // Only the failure a division by nothing gives says the test is
    // of a divisor. A test of a sign reads the same and fails otherwise.
    if c.is_zero() {
        if code == PANIC_DIV_BY_ZERO {
            tested(&mut found.divisors, x, site);
        }
    } else if c != max {
        found.limits.entry(x).or_default().push((c, site));
        /* The limit is the largest value of a type less what is
        added. The type is not known, so each width stands. A sum in a
        type narrower than a word says what was tested only when its
        operand is of that type, so one that may be wider is left to
        its test. */
        for bytes in (c.byte_len().max(1) as u32)..=32 {
            let top = expr::mask_bits(8 * bytes);
            /* Only a test that fails for a number above the
            limit holds it under the largest of an unsigned type.
            One that asks whether the two are the same, or holds
            them against each other with their signs, does not. */
            let other = !fails_above || top == c;
            if other || (bytes < 32 && expr::value_bits(x) > 8 * bytes) {
                continue;
            }
            let sum = expr::op2(op::ADD, x, expr::konst(top.wrapping_sub(c)));
            if !matches!(expr::node(sum), Node::Op(op::ADD, _)) {
                continue;
            }
            tested(&mut found.ops, sum, site);
            if bytes < 32 {
                found.narrow.entry(sum).or_insert(8 * bytes);
            }
        }
        /* A number held against the smallest of a signed type is
        about to be negated, and the negative is tested as a signed
        one. Sides against any other number it is not. */
        let negated = expr::op2(op::SUB, expr::konst(U256::ZERO), x);
        let smallest = types::signed_bound(c).filter(|_| c.is_negative());
        let extended = |bits: &u32| *bits == 256 || sign_extended_to(x, *bits);
        if let Some(bits) = smallest.filter(extended) {
            tested(&mut found.ops, negated, site);
            found.signed.entry(negated).or_insert(bits);
        }
    }
}

/* What the code tests before it reverts with Panic(0x11), Panic(0x12) or Panic(0x31) says
which of its sums, differences, products and quotients are checked. The test either holds
the result itself or compares the two operands. */
pub fn checked_ops(l: &Lifted) -> Checked {
    let mut found = Checked::default();
    for (cond, code, site) in panic_guards(l) {
        // Each part of a test goes with whether the test wants it to be nothing.
        let mut pending = vec![(cond, false)];
        while let Some((e, nothing)) = pending.pop() {
            match expr::node(e) {
                Node::Op(op::ISZERO, v) => pending.push((v[0], !nothing)),
                // A word under a constant mask is one value, not two tests.
                Node::Op(op::OR | op::AND, v) if !v.iter().any(|x| expr::is_const(*x)) => {
                    pending.extend(v.into_iter().map(|part| (part, nothing)))
                }
                // A difference tested against zero is a test for equality.
                Node::Op(o @ (op::EQ | op::LT | op::GT | op::SLT | op::SGT | op::SUB), v) => {
                    // A difference that has to be something before a division is the
                    // divisor itself, whatever else it says of its two parts.
                    if o == op::SUB && code == PANIC_DIV_BY_ZERO && !nothing {
                        tested(&mut found.divisors, e, site);
                    }
                    let signed = matches!(o, op::SLT | op::SGT);
                    let ordered = matches!(o, op::LT | op::GT);
                    for (x, y) in [(v[0], v[1]), (v[1], v[0])] {
                        // A test of two words in order fails for an `x` above `y` or for
                        // one below it, and which says what operator it can be the test of.
                        let reads_less = (o == op::LT) == (x == v[0]);
                        let fails_above = ordered && reads_less != nothing;
                        let sides = Sides {
                            x,
                            y,
                            site,
                            signed,
                            ordered,
                            fails_above,
                        };
                        if !result_tested(&mut found, &sides) {
                            continue;
                        }
                        /* Built from a difference and its own first operand, the
                        difference folds to the second operand, which nothing tested.
                        Two numbers held against each other with their signs say nothing
                        of their difference as words either. */
                        let difference = expr::op2(op::SUB, x, y);
                        let taken =
                            matches!(expr::node(difference), Node::Op(op::SUB, d) if d[0] == x);
                        if taken && !signed && !fails_above {
                            tested(&mut found.ops, difference, site);
                        }
                        older_limit_tested(&mut found, &sides);
                        let Some(c) = expr::as_const(y) else {
                            continue;
                        };
                        number_tested(&mut found, &sides, c, code);
                    }
                }
                /* A value that has to be something is about to divide or to be stepped
                down by one. One that has to be nothing guards neither: stepped down it
                would fail exactly where the code goes on. */
                _ if nothing => {}
                _ if code == PANIC_DIV_BY_ZERO => {
                    tested(&mut found.divisors, e, site);
                }
                _ => {
                    tested(
                        &mut found.ops,
                        expr::op2(op::SUB, e, expr::konst_u64(1)),
                        site,
                    );
                }
            }
        }
    }
    found.untold = untold_tests(l, &found);
    found
}

/* A test that is left out is told by the operator it guards printing bare. When that
operator stands nowhere in the function nothing tells the test, so it has to be printed.
Whether the operator stands where the test was made is settled where values are given
their places, which leaves further tests untold. */
fn untold_tests(l: &Lifted, found: &Checked) -> HashSet<ExprId> {
    let mut printed: Vec<ExprId> = Vec::new();
    for nd in &l.nodes {
        for s in &nd.stmts {
            match s {
                Stmt::Drop(_) => {}
                Stmt::Require { data, .. } if panic_code(data.as_deref()).is_some() => {}
                _ => printed.extend(lift::stmt_exprs(s)),
            }
        }
        printed.extend(lift::term_exprs(&nd.term));
    }
    printed.extend(l.edge_assigns.values().flatten().map(|(_, v)| *v));
    let told = found.told_by(printed);
    let mut untold = HashSet::new();
    for nd in &l.nodes {
        for (i, s) in nd.stmts.iter().enumerate() {
            if let Stmt::Require { cond, data, .. } = s {
                let fails = arithmetic_failure(data.as_deref()).is_some();
                if fails && !told.contains(&(nd.id, i)) {
                    untold.insert(*cond);
                }
            }
        }
    }
    untold
}

// Only the panics a compiler writes for a step of arithmetic or an empty list count.
#[must_use]
pub fn panic_code(data: Option<&[ExprId]>) -> Option<u64> {
    let words = data.filter(|w| w.len() >= 2)?;
    if leading_selector(words[0], None) != Some(SEL_PANIC) {
        return None;
    }
    let len = 4 + 32 * (words.len() - 1);
    let code = expr::as_const(shifted_word_len(words, 0, Some(len)))?.low_u64();
    [PANIC_OVERFLOW, PANIC_DIV_BY_ZERO, PANIC_EMPTY_POP]
        .contains(&code)
        .then_some(code)
}

// An operator of the language makes these two failures itself, so only they can be left
// to it.
#[must_use]
pub fn arithmetic_failure(data: Option<&[ExprId]>) -> Option<u64> {
    panic_code(data).filter(|code| [PANIC_OVERFLOW, PANIC_DIV_BY_ZERO].contains(code))
}

fn sign_extended_to(e: ExprId, bits: u32) -> bool {
    match expr::node(e) {
        Node::Op(op::SIGNEXTEND, v) => {
            expr::as_const(v[0]) == Some(U256::from_u64(u64::from(bits / 8).saturating_sub(1)))
        }
        _ => false,
    }
}

fn shifted_by(factors: &[ExprId]) -> Option<(ExprId, u32)> {
    let power = |x: &ExprId| expr::as_const(*x).filter(|c| c.is_power_of_two() && c.bits() > 1);
    match (
        factors,
        factors.first().and_then(power),
        factors.get(1).and_then(power),
    ) {
        ([_, value], Some(c), _) => Some((*value, c.bits() - 1)),
        ([value, _], _, Some(c)) => Some((*value, c.bits() - 1)),
        _ => None,
    }
}

fn narrow_difference(parts: &[ExprId], limit: ExprId) -> bool {
    let fits = |c: U256| parts.iter().all(|p| expr::value_bits(*p) <= c.bits());
    // No difference of words is above the largest word, so that limit tests nothing.
    expr::as_const(limit).is_some_and(|c| c.is_low_mask() && c.bits() < 256 && fits(c))
}

fn doubled_by(product: ExprId, shift: ExprId) -> bool {
    let (Node::Op(op::MUL, m), Some(k)) = (expr::node(product), expr::as_const(shift)) else {
        return false;
    };
    let factor = |x: &ExprId| {
        expr::as_const(*x).is_some_and(|c| {
            c.is_power_of_two() && k.fits_u64() && u64::from(c.trailing_zeros()) == k.low_u64()
        })
    };
    m.iter().any(factor)
}

fn konst_max() -> U256 {
    !U256::ZERO
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Places {
    params: BTreeSet<usize>,
    returns: BTreeSet<usize>,
}

/* The compiler adds and subtracts places in memory, storage and call data without a test,
and none of that is arithmetic the source wrote. A value is a place when it is used as
one: as the offset of a load, a store, a copy, a call or a log, in a bounds test against
the size of the call data, or by a helper that uses its parameter or its result as one.
What is added to a hash or to an allocated block is a number counted from it. A sum made
from that number elsewhere is no place. */
#[derive(Clone, Debug, Default)]
pub struct Offsets {
    places: HashSet<ExprId>,
    bases: HashSet<ExprId>,
    ranged: HashSet<ExprId>,
    // Sums that name a slot of storage. A slot is a hash or a small number, so a step
    // from one stays in a word as surely as two hashes differ.
    slots: HashSet<ExprId>,
    handed: std::sync::Arc<HashMap<usize, BTreeSet<usize>>>,
}

pub fn offsets(units: &[(usize, &Lifted)]) -> Vec<Offsets> {
    let mut places: HashMap<usize, Places> = HashMap::new();
    loop {
        let before = places.clone();
        let found = units.iter().map(|(pc, l)| offsets_in(*pc, l, &mut places));
        let mut found: Vec<Offsets> = found.collect();
        if places == before {
            let params = places.iter().map(|(pc, p)| (*pc, p.params.clone()));
            let handed = std::sync::Arc::new(params.collect::<HashMap<_, _>>());
            for own in &mut found {
                own.handed = handed.clone();
            }
            return found;
        }
    }
}

type Defs = HashMap<ExprId, Vec<ExprId>>;

fn anchors(e: ExprId, defs: &Defs, depth: u32) -> bool {
    match expr::node(e) {
        Node::Keccak(..) | Node::KeccakMem(..) => true,
        Node::MLoad(at, _) => is_free_pointer(at),
        Node::Op(op::ADD, v) if depth < 6 => v.iter().any(|x| anchors(*x, defs, depth + 1)),
        Node::Op(op::SUB, v) if depth < 6 => anchors(v[0], defs, depth + 1),
        Node::Var(_) if depth < 6 => {
            let from = defs.get(&e).into_iter().flatten();
            from.into_iter().any(|x| anchors(*x, defs, depth + 1))
        }
        _ => false,
    }
}

/* A number moved by a constant and then found below another constant is a test of the
range the number lies in. The step is meant to wrap, and no place in memory is tested to
lie below a constant. A sum tested to lie above one is a size held to a limit. */
fn range_tested(moved: ExprId, limit: ExprId) -> Option<ExprId> {
    let fixed = |v: &[ExprId]| v.iter().any(|x| expr::is_const(*x));
    let step = |e: ExprId| match expr::node(e) {
        Node::Op(op::ADD | op::SUB, v) if fixed(&v) => Some(e),
        _ => None,
    };
    let under_mask = match expr::node(moved) {
        Node::Op(op::AND, v) if fixed(&v) => v.iter().find_map(|x| step(*x)),
        _ => None,
    };
    step(moved).or(under_mask).filter(|_| expr::is_const(limit))
}

fn offsets_in(pc: usize, l: &Lifted, places: &mut HashMap<usize, Places>) -> Offsets {
    let sizes = |e: ExprId| {
        expr::contains(e, &|n| {
            matches!(n, Node::Env(op::CALLDATASIZE | op::RETURNDATASIZE, _))
        })
    };
    let mut pending: Vec<ExprId> = Vec::new();
    let mut keys: Vec<ExprId> = Vec::new();
    let mut roots: Vec<ExprId> = l.edge_assigns.values().flatten().map(|(_, v)| *v).collect();
    let own = places.get(&pc).cloned().unwrap_or_default();
    for nd in &l.nodes {
        roots.extend(crate::lift::node_exprs(nd));
        for s in &nd.stmts {
            match s {
                Stmt::MStore { off, .. } => pending.push(*off),
                Stmt::SStore { key, .. } => {
                    pending.push(*key);
                    keys.push(*key);
                }
                Stmt::Log { off, len, .. } | Stmt::Create { off, len, .. } => {
                    pending.extend([*off, *len])
                }
                Stmt::Copy { dest, src, len, .. } => pending.extend([*dest, *src, *len]),
                Stmt::Call {
                    in_off,
                    in_len,
                    out_off,
                    out_len,
                    ..
                } => pending.extend([*in_off, *in_len, *out_off, *out_len]),
                Stmt::Internal { callee, args, .. } => {
                    let used = places.get(callee).map(|p| p.params.clone());
                    pending.extend(used.iter().flatten().filter_map(|j| args.get(*j)));
                }
                _ => {}
            }
        }
        match &nd.term {
            Term::Return { off, len, .. } | Term::Revert { off, len, .. } => {
                pending.extend([*off, *len])
            }
            Term::ReturnDyn { ptr, .. } => pending.push(*ptr),
            Term::InternalReturn(vals) => {
                pending.extend(own.returns.iter().filter_map(|j| vals.get(*j)))
            }
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    let mut ranged: HashSet<ExprId> = HashSet::new();
    while let Some(e) = roots.pop() {
        if !seen.insert(e) {
            continue;
        }
        if let Node::SLoad(key, _, _) = expr::node(e) {
            keys.push(key);
        }
        match expr::node(e) {
            Node::MLoad(a, _)
            | Node::SLoad(a, _, _)
            | Node::CallDataLoad(a)
            | Node::ReturnData(_, a)
            | Node::CopiedWord(_, a, _) => pending.push(a),
            Node::KeccakMem(a, b, _) => pending.extend([a, b]),
            Node::Op(op::LT | op::GT | op::SLT | op::SGT, v) if v.iter().any(|x| sizes(*x)) => {
                pending.extend(v)
            }
            Node::Op(op::LT, v) => ranged.extend(range_tested(v[0], v[1])),
            Node::Op(op::GT, v) => ranged.extend(range_tested(v[1], v[0])),
            _ => {}
        }
        roots.extend(expr::children(e));
    }
    let defs = crate::ssa::phi_defs(l);
    let arity = crate::ssa::arity(l);
    let anchored = |e: ExprId| anchors(e, &defs, 0);
    let mut found = Offsets {
        ranged,
        ..Offsets::default()
    };
    while let Some(key) = keys.pop() {
        if let (true, Node::Op(op::ADD | op::SUB, v)) = (found.slots.insert(key), expr::node(key)) {
            keys.extend(v);
        }
    }
    let mut pending: Vec<(ExprId, bool)> = pending.into_iter().map(|e| (e, true)).collect();
    while let Some((e, base)) = pending.pop() {
        let new = match base {
            true => found.bases.insert(e),
            false => !found.places.contains(&e),
        };
        found.places.insert(e);
        if !new {
            continue;
        }
        match expr::node(e) {
            Node::Op(op::ADD, v) if base && anchored(v[0]) != anchored(v[1]) => {
                pending.extend(v.iter().map(|x| (*x, anchored(*x))));
            }
            Node::Op(op::SUB, v) if base && anchored(v[0]) => {
                pending.extend([(v[0], true), (v[1], false)]);
            }
            Node::Op(op::ADD | op::SUB | op::AND, v) => {
                pending.extend(v.iter().map(|x| (*x, base)));
            }
            Node::Var(_) if base => {
                pending.extend(defs.get(&e).into_iter().flatten().map(|x| (*x, true)));
            }
            Node::Arg(slot) if base && (slot as usize) < arity => {
                let own = places.entry(pc).or_default();
                own.params.insert(arity - 1 - slot as usize);
            }
            _ => {}
        }
    }
    for nd in &l.nodes {
        for s in &nd.stmts {
            if let Stmt::Internal {
                callee, results, ..
            } = s
            {
                let used = (0..results.len()).filter(|j| found.bases.contains(&results[*j]));
                places.entry(*callee).or_default().returns.extend(used);
            }
        }
    }
    found
}

// Keeps the output linear in size.
const TEMP_THRESHOLD: usize = 160;

impl Names {
    /* Takes what was found about the blocks of memory this function keeps. A block it
    keeps to itself is shown as local values, and an address that stood for one word is
    shown as the word. */
    pub fn unbox(&mut self, found: crate::boxes::Found) {
        use crate::boxes::Shown;
        self.scalars = found.scalars;
        let mut named: Vec<(ExprId, String)> = Vec::new();
        for (e, shown) in &found.shown {
            match shown {
                Shown::Word(number) => {
                    self.handed.insert(*e, *number);
                }
                Shown::As(at) => named.push((*e, fmt_expr(*at, self))),
            }
        }
        self.aliases.extend(named);
    }

    #[must_use]
    pub fn callee_name(&self, pc: usize) -> String {
        self.callee_names
            .get(&pc)
            .cloned()
            .unwrap_or_else(|| format!("func_{pc:#x}"))
    }

    /* Solidity from 0.8 on tests by default, so there a bare operator has to mean a
    tested one. A division by a constant that is not zero needs no test, and an address
    in an allocated block is not a sum. */
    fn arithmetic(&self, e: ExprId) -> Option<Arithmetic> {
        let Some(checked) = self.checked.as_ref() else {
            /* Vyper tests a divisor itself and then divides with the bare instruction,
            and it tests a product by dividing it again, by a number that may be
            nothing. The instruction gives nothing there, where an operator fails. */
            let divisor = match expr::node(e) {
                Node::Op(op::DIV | op::SDIV | op::MOD | op::SMOD, v) => Some(v[1]),
                _ => None,
            };
            let bare =
                self.layout == MappingLayout::Vyper && divisor.is_some_and(|d| !expr::is_const(d));
            return bare.then_some(Arithmetic::Untested);
        };
        let (tested, safe) = match expr::node(e) {
            Node::Op(op::ADD | op::SUB, _) => (checked.ops.contains_key(&e), false),
            // The bits moved have to stay in the word, or the product is cut where a
            // tested one would fail.
            Node::Op(op::MUL, v) => (
                checked.ops.contains_key(&e) || checked.product_limit(e).is_some(),
                v.iter().any(|x| is_power_of_two_shift(*x)) && expr::value_bits(e) < 256,
            ),
            Node::Op(op::DIV | op::MOD | op::SMOD, v) => (
                checked.ops.contains_key(&e) || checked.divisors.contains_key(&v[1]),
                expr::as_const(v[1]).is_some_and(|c| !c.is_zero()) || is_power_of_two_shift(v[1]),
            ),
            Node::Op(op::SDIV, v) => {
                let no_min_overflow = sdiv_no_min_overflow(&v);
                (
                    checked.ops.contains_key(&e)
                        || (no_min_overflow && checked.divisors.contains_key(&v[1])),
                    no_min_overflow
                        && (expr::as_const(v[1]).is_some_and(|c| !c.is_zero())
                            || is_power_of_two_shift(v[1])),
                )
            }
            /* A compiler tests a power of a number it knows by holding the exponent to a
            limit, and any other power in a loop of products. The bare instruction with
            no limit on its exponent is a power nobody tested. */
            Node::Op(op::EXP, v) => (
                expr::is_const(v[0]) && checked.limits.contains_key(&v[1]),
                false,
            ),
            _ => return None,
        };
        // A step of a range test is a place only where the code also uses it as one.
        let used = || block_ref(e, self).is_some() || self.offsets.places.contains(&e);
        let place = || used() || (!self.offsets.ranged.contains(&e) && self.is_offset(e, 0));
        Some(match tested {
            true => Arithmetic::Tested,
            false if safe || (place() && self.stays_in_a_word(e)) => Arithmetic::Exempt,
            false => Arithmetic::Untested,
        })
    }

    /* A place in memory is a small number: memory that far up costs more gas than there
    is. A place worked out from the call data is whatever the caller sent, so a sum of
    such places can pass the end of a word, where the code goes on with what is left and
    an operator of the language would fail. */
    fn in_memory(&self, e: ExprId) -> bool {
        let known = match expr::node(e) {
            Node::MLoad(at, _) => is_free_pointer(at),
            Node::Env(op::MSIZE, _) => true,
            _ => false,
        };
        known || (expr::as_const(e).is_none_or(|c| c.bits() <= 32) && block_ref(e, self).is_some())
    }

    fn stays_in_a_word(&self, e: ExprId) -> bool {
        let small = |x: &ExprId| expr::value_bits(*x) <= 128;
        let small_step = |x: &ExprId| expr::as_const(*x).is_some_and(|c| c.bits() <= 64);
        let held = self.offsets.slots.contains(&e);
        match expr::node(e) {
            Node::Op(op::ADD, v) => {
                (held && v.iter().any(small_step))
                    || v.iter().any(|x| self.in_memory(*x))
                    || v.iter().all(small)
            }
            Node::Op(op::SUB, v) => {
                (held && small_step(&v[1])) || v.iter().any(|x| self.in_memory(*x))
            }
            _ => false,
        }
    }

    fn unchecked(&self, e: ExprId) -> bool {
        self.arithmetic(e) == Some(Arithmetic::Untested)
    }

    /* A sum or a product tested against the largest value of a type narrower than a word
    overflows in that type. Printed on bare operands it would read as one of whole words,
    which the test lets through far longer. */
    fn narrow_type(&self, e: ExprId) -> Option<u32> {
        let checked = self.checked.as_ref()?;
        let product = || checked.product_limit_in(e).and_then(|(_, bits)| bits);
        checked.narrow.get(&e).copied().or_else(product)
    }

    fn signed_type(&self, e: ExprId) -> Option<u32> {
        let checked = self.checked.as_ref()?;
        let tested = self.arithmetic(e) == Some(Arithmetic::Tested);
        checked.signed.get(&e).copied().filter(|_| tested)
    }

    #[must_use]
    pub fn tests(&self, e: ExprId) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![e];
        while let Some(x) = pending.pop() {
            if !seen.insert(x) || seen.len() > 5000 {
                continue;
            }
            if self.arithmetic(x) == Some(Arithmetic::Tested) {
                return true;
            }
            pending.extend(expr::children(x));
        }
        false
    }

    fn is_offset(&self, e: ExprId, depth: u32) -> bool {
        self.offsets.places.contains(&e)
            || match expr::node(e) {
                Node::Op(op::ADD | op::SUB, v) => v.iter().any(|x| self.is_base(*x, depth)),
                _ => false,
            }
    }

    fn is_base(&self, e: ExprId, depth: u32) -> bool {
        match expr::node(e) {
            Node::Const(_) => false,
            Node::Env(op::CALLDATASIZE | op::RETURNDATASIZE, _) => true,
            Node::MLoad(at, _) if is_free_pointer(at) => true,
            Node::Op(op::ADD | op::SUB, v) if depth < 8 => {
                self.offsets.bases.contains(&e) || v.iter().any(|x| self.is_base(*x, depth + 1))
            }
            _ => self.offsets.bases.contains(&e),
        }
    }

    // Tests found to have no operator where they were made, which are printed after all.
    pub fn leave_untold(&mut self, tests: Vec<ExprId>) {
        if let Some(checked) = &mut self.checked {
            checked.untold.extend(tests);
        }
    }

    #[must_use]
    pub fn test_sites(&self, e: ExprId) -> Vec<Site> {
        let Some(checked) = self.checked.as_ref() else {
            return Vec::new();
        };
        let mut sites = checked.ops.get(&e).cloned().unwrap_or_default();
        sites.extend(checked.product_limit(e).into_iter().flatten());
        if let Node::Op(o @ (op::DIV | op::SDIV | op::MOD | op::SMOD), v) = expr::node(e) {
            if o != op::SDIV || checked.ops.contains_key(&e) || sdiv_no_min_overflow(&v) {
                sites.extend(checked.divisors.get(&v[1]).into_iter().flatten());
            }
        }
        sites
    }

    /* A shared value printed under a name changes every expression that holds it. What
    was found about the old expression is true of the new one. */
    pub fn rebind(&mut self, bindings: &[(Node, ExprId)]) {
        for (target, var) in bindings {
            self.bound.insert(*var, expr::intern(target.clone()));
            let mut memo = HashMap::new();
            let named = |n: &Node| (n == target).then_some(*var);
            let sets = [
                &mut self.offsets.places,
                &mut self.offsets.bases,
                &mut self.offsets.ranged,
                &mut self.offsets.slots,
                &mut self.call_starts,
            ];
            for set in sets {
                let renamed: Vec<ExprId> = set
                    .iter()
                    .map(|e| expr::substitute(*e, &named, &mut memo))
                    .collect();
                set.extend(renamed);
            }
            let Some(checked) = &mut self.checked else {
                continue;
            };
            for set in [&mut checked.ops, &mut checked.divisors] {
                let renamed: Vec<(ExprId, Vec<Site>)> = set
                    .iter()
                    .map(|(e, sites)| (expr::substitute(*e, &named, &mut memo), sites.clone()))
                    .collect();
                for (e, sites) in renamed {
                    set.entry(e).or_insert(sites);
                }
            }
            let renamed: Vec<(ExprId, Limits)> = checked
                .limits
                .iter()
                .map(|(e, l)| (expr::substitute(*e, &named, &mut memo), l.clone()))
                .collect();
            for (e, limits) in renamed {
                checked.limits.entry(e).or_insert(limits);
            }
            for widths in [&mut checked.narrow, &mut checked.signed] {
                let renamed: Vec<(ExprId, u32)> = widths
                    .iter()
                    .map(|(e, bits)| (expr::substitute(*e, &named, &mut memo), *bits))
                    .collect();
                for (e, bits) in renamed {
                    widths.entry(e).or_insert(bits);
                }
            }
            let renamed: Vec<ExprId> = checked
                .untold
                .iter()
                .map(|e| expr::substitute(*e, &named, &mut memo))
                .collect();
            checked.untold.extend(renamed);
        }
        for (target, var) in bindings {
            if self.is_base(expr::intern(target.clone()), 0) {
                self.offsets.bases.insert(*var);
            }
        }
    }

    // A name given to a value has the bits of the value.
    #[must_use]
    pub fn may_bits(&self, e: ExprId) -> U256 {
        let mut value = e;
        for _ in 0..8 {
            match self.bound.get(&value) {
                Some(named) => value = *named,
                None => break,
            }
        }
        expr::may_bits(value)
    }

    pub fn take_temps(&self) -> Vec<(String, String)> {
        std::mem::take(&mut *self.temps.borrow_mut())
    }

    // A temporary is declared where it is first used.
    // A later block must not refer to one declared inside another branch.
    pub fn end_block(&self) {
        self.temp_of.borrow_mut().clear();
        self.forget_texts();
        let mut stale = self.stale.borrow_mut();
        for e in self.block_stale.borrow_mut().drain(..) {
            stale.remove(&e);
        }
    }

    pub fn replace_stale_in_block(&self, loads: impl IntoIterator<Item = (ExprId, String)>) {
        let loads: Vec<(ExprId, String)> = loads.into_iter().collect();
        self.block_stale
            .borrow_mut()
            .extend(loads.iter().map(|(e, _)| *e));
        self.replace_stale(loads);
    }

    /* The text of a value is kept once printed. A value that has since been given a name,
    or lost one, prints otherwise, and so does every value made from it. */
    pub fn forget_texts(&self) {
        self.memo.borrow_mut().clear();
        self.bare.borrow_mut().clear();
    }

    pub fn forward(&self, value: ExprId, name: String, place: ExprId) {
        self.forwarded.borrow_mut().insert(value, name);
        self.forward_places.borrow_mut().insert(value, place);
        self.forget_texts();
    }

    // Text long enough to be moved to a line of its own cannot stand where it is worked out
    // again on every pass, such as a loop test. The names made for it are taken back.
    pub fn without_temps(&self, format: impl FnOnce() -> String) -> Option<String> {
        let made = self.temps.borrow().len();
        let (seq, named, memo) = (
            *self.temp_seq.borrow(),
            self.temp_of.borrow().clone(),
            self.memo.borrow().clone(),
        );
        let text = format();
        if self.temps.borrow().len() == made {
            return Some(text);
        }
        self.temps.borrow_mut().truncate(made);
        *self.temp_seq.borrow_mut() = seq;
        *self.temp_of.borrow_mut() = named;
        *self.memo.borrow_mut() = memo;
        None
    }

    pub fn replace_stale(&self, loads: impl IntoIterator<Item = (ExprId, String)>) {
        let mut stale = self.stale.borrow_mut();
        let before = stale.len();
        stale.extend(loads);
        if stale.len() != before {
            self.forget_texts();
        }
    }
    fn seq(&self, s: u32) -> u32 {
        let mut m = self.seqs.borrow_mut();
        let n = m.len() as u32 + 1;
        *m.entry(s).or_insert(n)
    }
    fn var(&self, v: u32) -> u32 {
        let mut m = self.vars.borrow_mut();
        let n = m.len() as u32 + 1;
        *m.entry(v).or_insert(n)
    }
    #[must_use]
    pub fn merged(&self) -> Vec<(String, String)> {
        let vars = self.vars.borrow();
        let mut found: Vec<(u32, &str)> = vars
            .iter()
            .map(|(raw, shown)| (*shown, declared_as(expr::var(*raw), self)))
            .collect();
        found.sort_unstable();
        let named = found
            .into_iter()
            .map(|(n, ty)| (format!("v{n}"), ty.to_string()));
        named.collect()
    }
}

// Solidity's order, not C's. In Solidity the bitwise operators bind tighter than the
// comparisons, so `a | b <= c` there means `(a | b) <= c`.
const P_LOR: u8 = 1;
const P_LAND: u8 = 2;
const P_EQ: u8 = 3;
const P_CMP: u8 = 4;
const P_OR: u8 = 5;
const P_XOR: u8 = 6;
const P_AND: u8 = 7;
const P_SHIFT: u8 = 8;
const P_ADD: u8 = 9;
const P_MUL: u8 = 10;
const P_EXP: u8 = 11;
const P_UNARY: u8 = 12;
const P_PRIMARY: u8 = 13;

pub fn fmt_and_operand(e: ExprId, n: &Names) -> String {
    fmt_prec(e, P_LAND, n)
}

pub fn fmt_or_operand(e: ExprId, n: &Names) -> String {
    fmt_prec(e, P_LOR, n)
}

pub fn fmt_const(c: U256) -> String {
    if c.is_zero() {
        return "0".into();
    }
    if c == U256::MAX {
        return "type(uint256).max".into();
    }
    if c < U256::from_u64(1_000_000) {
        return c.to_decimal();
    }
    let dec = c.to_decimal();
    let trimmed = dec.trim_end_matches('0');
    let zeros = dec.len() - trimmed.len();
    if zeros >= 6 && trimmed.len() <= 4 {
        return format!("{}e{}", trimmed, zeros);
    }
    let bits = c.bits();
    if c.is_low_mask() && bits.is_multiple_of(8) && bits < 256 {
        return format!("type(uint{}).max", bits);
    }
    if (150..=160).contains(&bits) && c.byte_len() == 20 {
        return c.to_hex_padded(20);
    }
    if c.is_power_of_two() && bits > 32 {
        return format!("2**{}", bits - 1);
    }
    c.to_hex()
}

fn fmt_int_const(c: U256) -> String {
    if c.is_negative() {
        format!("-{}", fmt_const(-c))
    } else {
        fmt_const(c)
    }
}

pub fn is_selector_expr(e: ExprId) -> bool {
    match expr::node(e) {
        Node::Op(op::SHR, v) => {
            expr::as_const(v[0]) == Some(U256::from_u64(224))
                && matches!(expr::node(v[1]), Node::CallDataLoad(o) if expr::as_const(o) == Some(U256::ZERO))
        }
        Node::Op(op::AND, v) => {
            (is_selector_expr(v[0]) && expr::as_const(v[1]) == Some(U256::from_u64(0xffffffff)))
                || (expr::as_const(v[1]) == Some(U256::from_u64(0xffffffff) << 224)
                    && matches!(expr::node(v[0]), Node::CallDataLoad(o) if expr::as_const(o) == Some(U256::ZERO)))
        }
        Node::Op(op::DIV, v) => {
            expr::as_const(v[1]) == Some(U256::ONE << 224)
                && matches!(expr::node(v[0]), Node::CallDataLoad(o) if expr::as_const(o) == Some(U256::ZERO))
        }
        _ => false,
    }
}

// The selector where the call data holds it, at the top of the first word.
fn selector_in_place(e: ExprId) -> bool {
    matches!(expr::node(e), Node::Op(op::AND, v) if !is_selector_expr(v[0])) && is_selector_expr(e)
}

/* `msg.sig` is four bytes, which as a word stand at its top. Code that moved the
selector down holds a number, and the text has to say so: a step on the bytes would be
worked out in four bytes, and a cast would move them. */
fn selector_shown(e: ExprId) -> Option<&'static str> {
    match (is_selector_expr(e), selector_in_place(e)) {
        (false, _) => None,
        (true, true) => Some("msg.sig"),
        (true, false) => Some("uint32(msg.sig)"),
    }
}

pub fn selector_compare(e: ExprId) -> Option<u32> {
    if let Node::Op(op::EQ, v) = expr::node(e) {
        return selector_operands(&v);
    }
    None
}

pub fn selector_mismatch(e: ExprId) -> Option<u32> {
    if let Node::Op(o, v) = expr::node(e) {
        if o == op::XOR || o == op::SUB {
            return selector_operands(&v);
        }
    }
    None
}

fn selector_operands(v: &[ExprId]) -> Option<u32> {
    for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
        if is_selector_expr(a) {
            if let Some(c) = expr::as_const(b) {
                if c.fits_u64() && c.low_u64() <= u32::MAX as u64 {
                    return Some(c.low_u64() as u32);
                }
            }
        }
    }
    None
}

pub fn calldata_word_index(off: ExprId) -> Option<u32> {
    let c = expr::as_const(off)?;
    if c < U256::from_u64(4) || !c.fits_u64() {
        return None;
    }
    let o = c.low_u64() - 4;
    if o % 32 == 0 && o / 32 < 64 {
        Some((o / 32) as u32)
    } else {
        None
    }
}

fn paren(s: String, inner: u8, outer: u8) -> String {
    if inner < outer {
        format!("({})", s)
    } else {
        s
    }
}

pub fn fmt_expr(e: ExprId, n: &Names) -> String {
    fmt_prec(e, 0, n)
}

thread_local! {
    static NESTED: Cell<u32> = const { Cell::new(0) };
}

// The printer calls itself once per level of an expression. Past this many levels the
// parts are printed first, smallest first, so every later call finds its parts done.
const MAX_NESTED: u32 = 64;

struct Level(u32);

impl Drop for Level {
    fn drop(&mut self) {
        NESTED.with(|d| d.set(self.0));
    }
}

fn fmt_parts_first(e: ExprId, n: &Names) {
    let mut parts = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if seen.insert(x) {
            parts.push(x);
            stack.extend(expr::children(x));
        }
    }
    parts.sort_by_key(|x| expr::depth(*x));
    for part in parts {
        if part != e {
            fmt_prec(part, 0, n);
        }
    }
}

fn fmt_prec(e: ExprId, outer: u8, n: &Names) -> String {
    if let Some(a) = n.aliases.get(&e) {
        return a.clone();
    }
    if let Some(a) = n.stale.borrow().get(&e) {
        return a.clone();
    }
    if let Some(a) = n.forwarded.borrow().get(&e) {
        return a.clone();
    }
    if let Some(t) = n.temp_of.borrow().get(&e) {
        return t.clone();
    }
    if let Some((s, p)) = n.memo.borrow().get(&e) {
        return paren(s.clone(), *p, outer);
    }
    let level = NESTED.with(Cell::get);
    let _restore = Level(level);
    if level >= MAX_NESTED {
        NESTED.with(|d| d.set(0));
        fmt_parts_first(e, n);
    }
    NESTED.with(|d| d.set(level + 1));
    let (s, p) = fmt_inner(e, n);
    if s.len() > TEMP_THRESHOLD && !matches!(expr::node(e), Node::Const(_)) {
        *n.temp_seq.borrow_mut() += 1;
        let name = format!("t{}", n.temp_seq.borrow());
        // The name is declared a flag or a word, so what it holds is given as one.
        let flag = is_bool(e, n);
        let held = match (flag, is_address(e, n), shown_as(e, n)) {
            (true, _, _) => s,
            (_, true, _) => format!("uint256(uint160({s}))"),
            (_, _, TextType::Signed(256)) => format!("uint256({s})"),
            (_, _, TextType::Signed(_)) => format!("uint256(int256({s}))"),
            (_, _, TextType::Bytes(32)) => format!("uint256({s})"),
            (_, _, TextType::Bytes(_)) => format!("uint256(bytes32({s}))"),
            _ => s,
        };
        n.temps.borrow_mut().push((name.clone(), held));
        n.temp_of.borrow_mut().insert(e, name.clone());
        if flag {
            n.flags.borrow_mut().insert(name.clone());
        }
        return name;
    }
    n.memo.borrow_mut().insert(e, (s.clone(), p));
    paren(s, p, outer)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    Topic,
    Data,
}

// Keyed by the first topic of an event logged under a known signature.
pub type EventMarks = HashMap<U256, Vec<Held>>;

// The first topic is left out of `topics`, and `data` is there only where its words are
// known one by one.
#[derive(Clone, Debug)]
pub struct Logged {
    pub topics: Vec<ExprId>,
    pub data: Option<Vec<ExprId>>,
}

// A dynamic value is not logged as whole words of its own, so it has none here.
fn logged_words(ty: &str) -> Option<Vec<Ty>> {
    let one = |ty: &str| Ty::declared(ty).filter(|t| !matches!(t, Ty::Unknown | Ty::Conflict));
    match ty.strip_suffix(']').and_then(|t| t.rsplit_once('[')) {
        Some((element, count)) => {
            let count = count.parse::<usize>().ok().filter(|n| *n <= 32)?;
            Some(vec![one(element)?; count])
        }
        None => Some(vec![one(ty)?]),
    }
}

/* Whether one place the event is logged fits a choice of topics: each topic and each
word of the data has to be a value of the type it would be given. Data that is not known
word by word is not held to the types. A text that gives it to the wrong value is one a
compiler refuses. */
fn fits_marks(types: &[String], marks: &[Held], at: &Logged) -> bool {
    let mut topics = at.topics.iter();
    let mut data = at.data.as_ref().map(|words| words.iter());
    let mut known = at.data.is_some();
    for (ty, mark) in types.iter().zip(marks) {
        match (mark, logged_words(ty), &mut data) {
            (Held::Topic, Some(words), _) if words.len() == 1 => {
                if !topics
                    .next()
                    .is_some_and(|v| types::is_cut_to(*v, words[0]))
                {
                    return false;
                }
            }
            (Held::Topic, _, _) => return false,
            (Held::Data, Some(words), Some(data)) if known => {
                let fits = |t: &Ty| data.next().is_some_and(|v| types::is_cut_to(*v, *t));
                if !words.iter().all(fits) {
                    return false;
                }
            }
            (Held::Data, _, _) => known = false,
        }
    }
    !known || data.is_none_or(|mut rest| rest.next().is_none())
}

// The choices are gone through in the order that keeps the first values longest.
fn next_places(places: &mut [usize], of: usize) -> bool {
    let chosen = places.len();
    let Some(moved) = (0..chosen).rev().find(|i| places[*i] < of - (chosen - i)) else {
        return false;
    };
    places[moved] += 1;
    for i in moved + 1..chosen {
        places[i] = places[i - 1] + 1;
    }
    true
}

/* A signature names the types of an event's values and not which of them are indexed,
and a file has to say which. Said wrong, a value lands under the type of another and is
cut to it. So the places are worked out from the code: a choice stands only if it fits
every place the event is logged. The first values are tried first, as authors mostly
index those. With no choice that stands the event cannot be declared by its name. */
#[must_use]
pub fn indexed_places(types: &[String], logged: &[Logged]) -> Option<Vec<Held>> {
    let indexed = logged.first()?.topics.len();
    if indexed > types.len() || logged.iter().any(|l| l.topics.len() != indexed) {
        return None;
    }
    let mut places: Vec<usize> = (0..indexed).collect();
    loop {
        let held = |i: usize| match places.contains(&i) {
            true => Held::Topic,
            false => Held::Data,
        };
        let marks: Vec<Held> = (0..types.len()).map(held).collect();
        if logged.iter().all(|at| fits_marks(types, &marks, at)) {
            return Some(marks);
        }
        if !next_places(&mut places, types.len()) {
            return None;
        }
    }
}

struct NamedEvent {
    name: String,
    types: Vec<String>,
    marks: Vec<Held>,
}

impl NamedEvent {
    // The data holds these in order.
    fn data_types(&self) -> Vec<String> {
        let plain = self
            .types
            .iter()
            .zip(&self.marks)
            .filter(|(_, held)| **held == Held::Data);
        plain.map(|(ty, _)| ty.clone()).collect()
    }
}

fn named_event(topics: &[ExprId], n: &Names) -> Option<NamedEvent> {
    let first = expr::as_const(*topics.first()?)?;
    let signature = sigs::event(&first.to_be_bytes())?;
    let types = sigs::params_of(&signature);
    // Without marks worked out for the contract the first values are taken for topics.
    let leading = |i: usize| match i + 1 < topics.len() {
        true => Held::Topic,
        false => Held::Data,
    };
    let marks = match &n.event_marks {
        Some(marks) => marks.get(&first)?.clone(),
        None => (0..types.len()).map(leading).collect(),
    };
    Some(NamedEvent {
        name: sigs::name_of(&signature).to_string(),
        types,
        marks,
    })
}

fn as_declared(ty: &str, e: ExprId, n: &Names) -> String {
    let sized = |prefix: &str| {
        ty.strip_prefix(prefix)
            .is_some_and(|d| d.parse::<u32>().is_ok())
    };
    match ty {
        "uint256" | "address" | "bool" | "int" | "uint" => as_type(ty, e, n),
        _ if sized("uint") || sized("int") || sized("bytes") => as_type(ty, e, n),
        _ => fmt_expr(e, n),
    }
}

/* An event declared with a fixed list of numbers logs the numbers one after another.
They are given as the list, where the words fit the types exactly. */
fn listed(types: &[String], words: Vec<String>) -> Vec<String> {
    fn count(ty: &str) -> Option<(&str, usize)> {
        let (element, length) = ty.strip_suffix(']')?.rsplit_once('[')?;
        let plain = element.starts_with("uint") && !element.contains('[');
        Some((element, length.parse::<usize>().ok().filter(|_| plain)?))
    }
    let needed: usize = types.iter().map(|ty| count(ty).map_or(1, |(_, k)| k)).sum();
    if needed != words.len() || !types.iter().any(|ty| count(ty).is_some()) {
        return words;
    }
    let mut rest = words.into_iter();
    let mut given = Vec::new();
    for ty in types {
        match count(ty) {
            Some((element, k)) => {
                let items: Vec<String> = rest.by_ref().take(k).collect();
                let first = items
                    .first()
                    .map_or(String::new(), |a| format!("{element}({a})"));
                let more = items.iter().skip(1).map(|a| format!(", {a}"));
                given.push(format!("[{first}{}]", more.collect::<String>()));
            }
            None => given.extend(rest.next()),
        }
    }
    given
}

pub fn fmt_log_parts(topics: &[ExprId], data_args: Vec<String>, n: &Names) -> String {
    if let Some(event) = named_event(topics, n) {
        let mut data = listed(&event.data_types(), data_args).into_iter();
        let mut indexed = topics[1..].iter();
        let mut args: Vec<String> = Vec::new();
        // The values stand in the order the signature gives them.
        for (ty, held) in event.types.iter().zip(&event.marks) {
            let value = match held {
                Held::Topic => indexed.next().map(|t| as_declared(ty, *t, n)),
                Held::Data => data.next(),
            };
            args.extend(value);
        }
        // Whatever is left is more than the signature has values for. It is still
        // written, so that a compiler refuses the line and the code is kept.
        args.extend(indexed.map(|t| fmt_expr(*t, n)));
        args.extend(data);
        return format!("emit {}({});", event.name, args.join(", "));
    }
    match topics.first().and_then(|t| expr::as_const(*t)) {
        /* An event known only by its first topic is declared anonymous, with the topic
        as its first indexed value. Every other value is declared a word, which is what
        it is in the log whatever type the author gave it. */
        Some(t0) => {
            let mut words = vec![t0.to_hex_padded(32)];
            words.extend(topics[1..].iter().map(|t| as_word(*t, n)));
            words.extend(data_args);
            format!("emit {}({});", event_placeholder_name(t0), words.join(", "))
        }
        None => {
            let mut args: Vec<String> = topics.iter().map(|t| fmt_expr(*t, n)).collect();
            args.extend(data_args);
            format!("log{}({});", topics.len(), args.join(", "))
        }
    }
}

pub fn is_add_const(e: ExprId, base: ExprId, k: u64) -> bool {
    match expr::node(e) {
        Node::Op(op::ADD, v) => {
            (v[0] == base && expr::as_const(v[1]) == Some(U256::from_u64(k)))
                || (v[1] == base && expr::as_const(v[0]) == Some(U256::from_u64(k)))
        }
        _ => false,
    }
}

fn written_range(s: &Stmt) -> Option<(u64, u64)> {
    match s {
        Stmt::MStore { off, width, .. } => {
            let o = expr::as_const(*off)?.as_usize()? as u64;
            Some((o, o.checked_add(*width as u64)?))
        }
        Stmt::Copy { dest, len, .. } => {
            let d = expr::as_const(*dest)?.as_usize()? as u64;
            let l = expr::as_const(*len)?.as_usize()? as u64;
            Some((d, d.checked_add(l)?))
        }
        _ => None,
    }
}

fn has_msize(s: &Stmt) -> bool {
    let is_msize = |n: &Node| matches!(n, Node::Env(op::MSIZE, _));
    crate::lift::stmt_exprs(s)
        .iter()
        .any(|e| expr::contains(*e, &is_msize))
}

fn reads_memory(s: &Stmt) -> bool {
    match s {
        Stmt::MStore { .. } | Stmt::SStore { .. } | Stmt::Assign { .. } | Stmt::Drop(_) => {
            // A word copied from call data or code is fixed by its source.
            // Only one copied from memory depends on what memory held.
            let from_memory = |n: &Node| matches!(n, Node::CopiedWord(op::MCOPY, ..));
            let is_msize = |n: &Node| matches!(n, Node::Env(op::MSIZE, _));
            crate::lift::stmt_exprs(s).iter().any(|e| {
                expr::holds(*e, kind::MLOAD | kind::KECCAK_MEM)
                    || (expr::holds(*e, kind::COPIED_WORD) && expr::contains(*e, &from_memory))
                    || expr::contains(*e, &is_msize)
            })
        }
        Stmt::Copy { kind, .. } => *kind == op::MCOPY,
        _ => true,
    }
}

// A store that is overwritten is overwritten soon after.
// Looking further made a long run of stores quadratic.
const DEAD_STORE_WINDOW: usize = 256;

fn own_word(s: &Stmt) -> Option<(ExprId, u32, u32)> {
    let Stmt::MStore {
        off,
        val,
        width: 32,
        gen,
    } = s
    else {
        return None;
    };
    match expr::node(*val) {
        Node::MLoad(at, read) if at == *off => Some((at, read, *gen)),
        _ => None,
    }
}

/* A word stored to itself changes nothing, unless it was read before another store to it.
Then the store puts the old word back, and with it left out the other store would stand
for good. */
pub fn stores_put_back(l: &Lifted) -> HashSet<(usize, usize)> {
    let mut at: HashMap<ExprId, Vec<(u32, usize, usize)>> = HashMap::new();
    for nd in &l.nodes {
        for (i, s) in nd.stmts.iter().enumerate() {
            let word = match s {
                Stmt::MStore { off, gen, .. } => Some((*off, *gen)),
                Stmt::Copy { dest, gen, .. } => Some((*dest, *gen)),
                _ => None,
            };
            if let Some((word, gen)) = word.filter(|_| own_word(s).is_none()) {
                at.entry(word).or_default().push((gen, nd.id, i));
            }
        }
    }
    let mut put_back = HashSet::new();
    for nd in &l.nodes {
        for (i, s) in nd.stmts.iter().enumerate() {
            let Some((word, read, gen)) = own_word(s) else {
                continue;
            };
            // The stores of a folded helper share one version, so their order tells.
            let between = |(stored, node, j): &(u32, usize, usize)| {
                *stored > read && (*stored < gen || (*stored == gen && *node == nd.id && *j < i))
            };
            if at
                .get(&word)
                .is_some_and(|stores| stores.iter().any(between))
            {
                put_back.insert((nd.id, i));
            }
        }
    }
    put_back
}

pub fn on_node(places: &HashSet<(usize, usize)>, node: usize) -> HashSet<usize> {
    let here = places.iter().filter(|(n, _)| *n == node);
    here.map(|(_, i)| *i).collect()
}

pub fn dead_memory_stores(stmts: &[Stmt], put_back: &HashSet<usize>) -> HashSet<usize> {
    if stmts.iter().any(has_msize) {
        return HashSet::new();
    }
    let mut dead = HashSet::new();
    let reads: Vec<bool> = stmts.iter().map(reads_memory).collect();
    let ranges: Vec<Option<(u64, u64)>> = stmts.iter().map(written_range).collect();
    for (i, s) in stmts.iter().enumerate() {
        if let Some((word, _, _)) = own_word(s) {
            // With no read between the two, the store it undoes was never seen either.
            let stored = |j: &usize| match &stmts[*j] {
                Stmt::MStore { off: at, .. } | Stmt::Copy { dest: at, .. } => *at == word,
                _ => false,
            };
            let unread = (0..i).rev().take_while(|j| !reads[*j]).find(stored);
            if !put_back.contains(&i) || unread.is_some() {
                dead.extend(unread.into_iter().chain([i]));
                continue;
            }
        }
        let Some((lo, hi)) = ranges[i] else {
            continue;
        };
        for later in (i + 1..stmts.len()).take(DEAD_STORE_WINDOW) {
            if let Some((l2, h2)) = ranges[later] {
                if l2 <= lo && h2 >= hi {
                    dead.insert(i);
                    break;
                }
            }
            if reads[later] {
                break;
            }
        }
    }
    dead
}

/* A header holds a parameter in the head to its type, so a test of the same in the code
is the header's and has no line of its own. That is so only of a word the header gives
that type. A part of a struct, or a word the header takes whole, is held by the test
alone, which then stays. For a word found through an offset, an element of an array
say, only the test itself says it. */
fn is_abi_validator(cond: ExprId, n: &Names) -> bool {
    let Node::Op(op::EQ, v) = expr::node(cond) else {
        return false;
    };
    let typed = |e: ExprId, held: &[&str]| match expr::node(e) {
        Node::CallDataLoad(at) => {
            let declared = calldata_word_index(at).and_then(|i| n.param_types.get(&i));
            declared.is_some_and(|declared| held.contains(&declared.as_str()))
        }
        _ => false,
    };
    let cleaned = |x: ExprId, y: ExprId| -> bool {
        match expr::node(y) {
            Node::Op(op::AND, w) => {
                let cut = (w[0] == x && expr::as_const(w[1]) == Some(expr::mask_bits(160)))
                    || (w[1] == x && expr::as_const(w[0]) == Some(expr::mask_bits(160)));
                cut && typed(x, &["address", "uint160"])
            }
            Node::Op(op::ISZERO, w) => {
                let flag = matches!(expr::node(w[0]), Node::Op(op::ISZERO, z) if z[0] == x);
                flag && typed(x, &["bool"])
            }
            _ => false,
        }
    };
    cleaned(v[0], v[1]) || cleaned(v[1], v[0])
}

pub fn is_hidden_require(cond: ExprId, data: Option<&[ExprId]>, n: &Names) -> bool {
    if is_abi_validator(cond, n) {
        return true;
    }
    if !n.hide_checked || n.checked.as_ref().is_some_and(|c| c.untold.contains(&cond)) {
        return false;
    }
    // A test worked out to a constant has no step left in the text to fail in its place.
    if expr::is_const(cond) {
        return false;
    }
    let Some(words) = data else {
        return false;
    };
    if words.len() < 2 || leading_selector(words[0], None) != Some(SEL_PANIC) {
        return false;
    }
    let len = 4 + 32 * (words.len() - 1);
    matches!(
        expr::as_const(shifted_word_len(words, 0, Some(len))),
        Some(c) if [PANIC_OVERFLOW, PANIC_DIV_BY_ZERO].contains(&c.low_u64())
            && c.fits_u64()
    )
}

pub const SEL_PANIC: u32 = 0x4e487b71;
pub const SEL_ERROR: u32 = 0x08c379a0;
const PANIC_OVERFLOW: u64 = 0x11;
const PANIC_DIV_BY_ZERO: u64 = 0x12;
const PANIC_EMPTY_POP: u64 = 0x31;

// A flag by its declared type, which only counts where the output has to be typed.
fn declared_flag(e: ExprId, n: &Names) -> bool {
    let typed = |ty: Option<&String>| ty.is_some_and(|t| t == "bool");
    match expr::node(e) {
        Node::CallDataLoad(off) => {
            typed(calldata_word_index(off).and_then(|i| n.param_types.get(&i)))
        }
        Node::Arg(i) => typed(n.arg_types.get(&i)),
        _ => false,
    }
}

pub fn is_bool(e: ExprId, n: &Names) -> bool {
    // A value two paths give is a flag in a file only where it is declared one. The
    // mark on the expression is shared by every function that numbers a value alike.
    if matches!(expr::node(e), Node::Var(_)) {
        return n.bools.contains(&e);
    }
    // A flag read back from memory is the word that lies there.
    if n.forwarded.borrow().contains_key(&e) {
        return false;
    }
    let joined = |e: ExprId| match expr::node(e) {
        Node::Op(op::OR | op::AND, v) => logical(&v, n),
        _ => false,
    };
    expr::is_boolean(e)
        || declared_flag(e, n)
        || joined(e)
        || n.bools.contains(&e)
        || packed_read(e).is_some_and(|(k, off, bits)| n.bool_fields.contains(&(k, off, bits)))
        || bool_element(e, n)
}

// A constant operand is a mask. Only a type that was guessed could make it a truth value.
fn logical(v: &[ExprId], n: &Names) -> bool {
    v.iter().all(|x| is_bool(*x, n) && !expr::is_const(*x))
}

fn bool_element(e: ExprId, n: &Names) -> bool {
    if n.memory == Memory::Framed {
        return false;
    }
    let load = element_typed_load(e, n).unwrap_or(e);
    match expr::node(load) {
        Node::SLoad(key, false, _) => element_root(key)
            .and_then(|r| n.elem_types.get(&r))
            .is_some_and(|t| t == "bool"),
        _ => false,
    }
}

/* What follows is only for output a compiler has to accept. There an address is not a
number: it is compared with `address(0)`, and a number becomes one through a cast. */
fn is_address(e: ExprId, n: &Names) -> bool {
    let typed = |ty: Option<&String>| ty.is_some_and(|t| t == "address");
    if held_as_word(e, n) {
        return false;
    }
    // Framed code reads a slot as the whole word, which a file there declares it as.
    if n.memory == Memory::Framed && matches!(expr::node(e), Node::SLoad(..)) {
        return false;
    }
    match expr::node(e) {
        Node::Op(op::AND, v) => expr::as_const(v[1]) == Some(expr::mask_bits(160)),
        Node::Env(o, _) => matches!(o, op::CALLER | op::ORIGIN | op::ADDRESS | op::COINBASE),
        Node::SLoad(key, false, _) => match expr::as_const(key) {
            Some(slot) => typed(n.storage_types.get(&slot)),
            None => typed(element_root(key).and_then(|r| n.elem_types.get(&r))),
        },
        Node::CallDataLoad(off) => {
            typed(calldata_word_index(off).and_then(|i| n.param_types.get(&i)))
        }
        Node::Arg(i) => typed(n.arg_types.get(&i)),
        Node::Var(_) => n.addresses.contains(&e),
        _ => false,
    }
}

// A value the text gives a type shorter than a word: a cast, or a variable sharing a slot.
fn short_number(e: ExprId, n: &Names) -> bool {
    let cast = |m: U256| m.is_low_mask() && m.bits() < 256 && m.bits().is_multiple_of(8);
    match expr::node(e) {
        Node::Op(op::AND, v) => expr::as_const(v[1]).is_some_and(cast),
        _ => packed_read(e).is_some_and(|field| n.fields.contains_key(&field)),
    }
}

/* A compiler does no sums on a flag or an address, which the bytecode does freely. It
also does a sum of two short numbers in their own short type, where the bytecode does
every sum on whole words. */
fn fmt_number(e: ExprId, outer: u8, n: &Names) -> String {
    if expr::is_const(e) {
        return fmt_prec(e, outer, n);
    }
    // A choice between 1 and 0 is eight bits wide to a compiler, and a step on it would
    // be done in eight bits.
    if is_bool(e, n) {
        return format!("uint256({} ? 1 : 0)", fmt_expr(e, n));
    }
    if is_address(e, n) {
        return as_word(e, n);
    }
    let text = || fmt_expr(e, n);
    match shown_as(e, n) {
        TextType::Signed(256) => format!("uint256({})", text()),
        TextType::Signed(_) => format!("uint256(int256({}))", text()),
        TextType::Bytes(32) => format!("uint256({})", text()),
        // Short bytes stand at the top of a word everywhere but in a slot, which keeps
        // them at its low end.
        TextType::Bytes(bytes) if matches!(expr::node(e), Node::SLoad(..)) => {
            format!("uint256(uint{}({}))", 8 * bytes, text())
        }
        TextType::Bytes(_) => format!("uint256(bytes32({}))", text()),
        TextType::Short => format!("uint256({})", text()),
        TextType::Word => fmt_prec(e, outer, n),
    }
}

// A value as an unsigned number of any width, which a cast to another width takes.
fn fmt_unsigned(e: ExprId, n: &Names) -> String {
    let plain = matches!(shown_as(e, n), TextType::Word | TextType::Short);
    match plain && !is_bool(e, n) && !is_address(e, n) {
        true => fmt_expr(e, n),
        false => fmt_number(e, 0, n),
    }
}

/* The type the text of a value has, where it is not the word the bytecode works on. The
bytecode does every step on whole words, so a value is made a word before a step that
would come out differently in its own type: a sum, a shift, a comparison. */
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TextType {
    Word,
    Short,
    Signed(u32),
    Bytes(u32),
}

fn declared_type(e: ExprId, n: &Names) -> Option<&str> {
    let ty = match expr::node(e) {
        Node::CallDataLoad(at) if !n.in_helper => {
            calldata_word_index(at).and_then(|i| n.param_types.get(&i))
        }
        Node::Arg(i) => n.arg_types.get(&i),
        Node::SLoad(key, false, _)
            if n.memory != Memory::Framed && whole_packed(key, n).is_none() =>
        {
            match expr::as_const(key) {
                Some(slot) => n.storage_types.get(&slot),
                None => element_root(key).and_then(|r| n.elem_types.get(&r)),
            }
        }
        _ => None,
    };
    ty.map(String::as_str)
        .filter(|ty| !dynamic_type(ty) && !ty.starts_with("mapping"))
}

// Memory holds every value as a word, so one read back from where it was stored is a
// word to a file whatever type the code keeps there.
fn held_as_word(e: ExprId, n: &Names) -> bool {
    n.temp_of.borrow().contains_key(&e) || n.forwarded.borrow().contains_key(&e)
}

fn shown_as(e: ExprId, n: &Names) -> TextType {
    if held_as_word(e, n) {
        return TextType::Word;
    }
    if is_selector_expr(e) {
        return match selector_in_place(e) {
            true => TextType::Bytes(4),
            false => TextType::Short,
        };
    }
    let sized =
        |ty: &str, prefix: &str| ty.strip_prefix(prefix).and_then(|d| d.parse::<u32>().ok());
    if let Some(ty) = declared_type(e, n) {
        if ty == "int" {
            return TextType::Signed(256);
        }
        if let Some(bits) = sized(ty, "int") {
            return TextType::Signed(bits);
        }
        if let Some(bits) = sized(ty, "bytes") {
            return TextType::Bytes(bits);
        }
        return match sized(ty, "uint") {
            Some(bits) if bits < 256 => TextType::Short,
            _ => TextType::Word,
        };
    }
    // A step nothing tests is worked out on words, whatever it is a step of.
    if n.unchecked(e) {
        return TextType::Word;
    }
    if let Some(bits) = n.signed_type(e) {
        return TextType::Signed(bits);
    }
    if matches!(expr::node(e), Node::Op(op::ADD | op::MUL, _)) && n.narrow_type(e).is_some() {
        return TextType::Short;
    }
    match expr::node(e) {
        Node::Op(op::SDIV | op::SMOD, v) => {
            let signed_bits = |x: ExprId| {
                if expr::is_const(x) {
                    return 0;
                }
                match shown_as(x, n) {
                    TextType::Signed(bits) => bits,
                    _ => 256,
                }
            };
            let bits = signed_bits(v[0]).max(signed_bits(v[1]));
            TextType::Signed(if bits == 0 { 256 } else { bits })
        }
        Node::Op(op::SAR, v) => match shown_as(v[1], n) {
            TextType::Signed(bits) => TextType::Signed(bits),
            _ => TextType::Signed(256),
        },
        Node::Op(op::SIGNEXTEND, v) => match expr::as_const(v[0]) {
            Some(k) if k < U256::from_u64(31) => TextType::Signed(8 * (k.low_u64() as u32 + 1)),
            _ => TextType::Word,
        },
        _ if short_number(e, n) => TextType::Short,
        _ => TextType::Word,
    }
}

// The variables that share one slot, from the lowest byte up, each with its type.
fn sharing(key: ExprId, n: &Names) -> Vec<(u32, u32, &String, &str)> {
    let Some(slot) = expr::as_const(key) else {
        return Vec::new();
    };
    let own = n.fields.iter().filter(|((at, _, _), _)| *at == slot);
    let mut all: Vec<(u32, u32, &String, &str)> = own
        .map(|(field, name)| {
            let ty = n.field_types.get(field).map_or("", String::as_str);
            (field.1, field.2, name, ty)
        })
        .collect();
    all.sort_unstable();
    all
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct MemberSubfield<'a> {
    byte_offset: u32,
    bits: u32,
    name: &'a str,
}

struct PackedMember<'a> {
    prefix: String,
    fields: Vec<MemberSubfield<'a>>,
}

// A packed struct slot declares sub-fields instead of the whole-slot member name.
fn sharing_member(key: ExprId, n: &Names) -> Option<PackedMember<'_>> {
    if n.member_fields.is_empty() || n.memory == Memory::Framed {
        return None;
    }
    let (root, offset, member) = struct_member(key, n)?;
    let mut fields: Vec<MemberSubfield<'_>> = n
        .member_fields
        .iter()
        .filter(|((r, o, _, _), name)| *r == root && *o == offset && *name != member)
        .map(|((_, _, byte_offset, bits), name)| MemberSubfield {
            byte_offset: *byte_offset,
            bits: *bits,
            name: name.as_str(),
        })
        .collect();
    if fields.is_empty() {
        return None;
    }
    fields.sort_unstable();
    let whole = fmt_slot(key, n, SlotSpace::Persistent);
    let prefix = whole.strip_suffix(member.as_str())?.to_string();
    Some(PackedMember { prefix, fields })
}

fn member_field_ty(bits: u32) -> String {
    match bits {
        1 => "bool".to_string(),
        160 => "address".to_string(),
        b if b.is_multiple_of(8) => format!("uint{b}"),
        b => format!("uint{}", b.div_ceil(8) * 8),
    }
}

fn single_member_ty(key: ExprId, n: &Names) -> Option<String> {
    if n.member_fields.is_empty() || n.memory == Memory::Framed {
        return None;
    }
    let (root, offset, member) = struct_member(key, n)?;
    let mut narrow_bits: Option<u32> = None;
    for ((r, o, byte_off, bits), name) in &n.member_fields {
        if *r == root && *o == offset {
            if name != member {
                return None;
            }
            if *byte_off == 0 {
                if *bits == 1 {
                    return Some("bool".to_string());
                }
                narrow_bits = Some(narrow_bits.map_or(*bits, |b| b.min(*bits)));
            }
        }
    }
    narrow_bits.map(member_field_ty)
}

/* A slot several variables share has no name of its own in a file. Read whole it is the
variables side by side, and a write of the whole word is a write to each of them. */
fn whole_packed(key: ExprId, n: &Names) -> Option<String> {
    let shared = sharing(key, n);
    if !shared.is_empty() {
        let word = |(offset, bits, name, ty): &(u32, u32, &String, &str)| {
            let number = match *ty {
                "bool" => format!("uint256({name} ? 1 : 0)"),
                "address" => format!("uint256(uint160({name}))"),
                ty if ty.starts_with("int") && *bits < 256 => {
                    format!("uint256(uint{bits}({name}))")
                }
                ty if ty.starts_with("bytes") && *bits < 256 => {
                    format!("uint256(uint{bits}({name}))")
                }
                _ => format!("uint256({name})"),
            };
            match offset {
                0 => number,
                _ => format!("{number} << {}", 8 * offset),
            }
        };
        let parts: Vec<String> = shared.iter().map(word).collect();
        return Some(format!("({})", parts.join(" | ")));
    }
    let packed = sharing_member(key, n)?;
    let word = |field: &MemberSubfield<'_>| {
        let full = format!("{}{}", packed.prefix, field.name);
        let number = match field.bits {
            1 => format!("uint256({full} ? 1 : 0)"),
            160 => format!("uint256(uint160({full}))"),
            _ => format!("uint256({full})"),
        };
        match field.byte_offset {
            0 => number,
            offset => format!("{number} << {}", 8 * offset),
        }
    };
    let parts: Vec<String> = packed.fields.iter().map(word).collect();
    Some(format!("({})", parts.join(" | ")))
}

pub fn fmt_slot_read(key: ExprId, n: &Names, space: SlotSpace) -> String {
    if space == SlotSpace::Persistent && n.memory != Memory::Framed {
        if let Some(packed) = whole_packed(key, n) {
            return packed;
        }
    }
    fmt_slot(key, n, space)
}

fn packed_store(key: ExprId, val: ExprId, n: &Names) -> Option<String> {
    let shared = sharing(key, n);
    let first = shared.first()?.2;
    /* The word is worked out once, before any of the variables is given its part. Worked
    out again for each, it would read the variables the line has already written. */
    let held = format!("word_{first}");
    let plain =
        expr::as_const(val).is_some_and(|c| c.is_zero()) || n.temp_of.borrow().contains_key(&val);
    let whole = match plain {
        true => fmt_prec(val, P_SHIFT + 1, n),
        false => held.clone(),
    };
    let given = |(offset, bits, name, ty): &(u32, u32, &String, &str)| {
        let part = match (offset, plain) {
            (0, true) => fmt_expr(val, n),
            (0, false) => whole.clone(),
            _ => format!("{whole} >> {}", 8 * offset),
        };
        let value = match *ty {
            "bool" => format!("uint8({part}) != 0"),
            "address" => format!("address(uint160({part}))"),
            "" => format!("uint{bits}({part})"),
            ty if ty.starts_with("int") && *bits < 256 => format!("{ty}(uint{bits}({part}))"),
            ty if ty.starts_with("bytes") && *bits < 256 => format!("{ty}(uint{bits}({part}))"),
            ty => format!("{ty}({part})"),
        };
        format!("{name} = {value};")
    };
    let writes: Vec<String> = shared.iter().map(given).collect();
    let writes = writes.join(" ");
    Some(match plain {
        true => writes,
        false => format!("{{ uint256 {held} = {}; {writes} }}", fmt_number(val, 0, n)),
    })
}

fn packed_member_store(key: ExprId, val: ExprId, n: &Names) -> Option<String> {
    let packed = sharing_member(key, n)?;
    let first = packed.fields.first()?.name;
    let held = format!("word_{first}");
    let plain =
        expr::as_const(val).is_some_and(|c| c.is_zero()) || n.temp_of.borrow().contains_key(&val);
    let whole = match plain {
        true => fmt_prec(val, P_SHIFT + 1, n),
        false => held.clone(),
    };
    let given = |field: &MemberSubfield<'_>| {
        let part = match (field.byte_offset, plain) {
            (0, true) => fmt_expr(val, n),
            (0, false) => whole.clone(),
            (offset, _) => format!("{whole} >> {}", 8 * offset),
        };
        let value = match field.bits {
            1 => format!("uint8({part}) != 0"),
            160 => format!("address(uint160({part}))"),
            b if b.is_multiple_of(8) => format!("uint{b}({part})"),
            b => format!("uint{}({part})", b.div_ceil(8) * 8),
        };
        format!("{}{} = {value};", packed.prefix, field.name)
    };
    let writes: Vec<String> = packed.fields.iter().map(given).collect();
    let writes = writes.join(" ");
    Some(match plain {
        true => writes,
        false => format!("{{ uint256 {held} = {}; {writes} }}", fmt_number(val, 0, n)),
    })
}

// A flag is not ordered for a compiler, nor is an address against a number.
fn fmt_ordered(e: ExprId, other: ExprId, n: &Names) -> String {
    let flag = is_bool(e, n) && !expr::is_const(e);
    let lone = is_address(e, n) && !is_address(other, n);
    // A signed value ordered as it stands would be ordered by its sign.
    let typed = matches!(shown_as(e, n), TextType::Signed(_) | TextType::Bytes(_));
    match (flag || lone, typed) {
        (true, _) => as_word(e, n),
        (false, true) => fmt_number(e, P_CMP + 1, n),
        (false, false) => fmt_prec(e, P_CMP + 1, n),
    }
}

// A hash is thirty-two bytes to a compiler, and a number wherever this text uses it.
fn hash_word(text: String) -> String {
    format!("uint256({text})")
}

fn handed_word(e: ExprId, n: &Names) -> Option<String> {
    n.handed.get(&e).map(|number| format!("s{number}_0"))
}

fn declared_as(var: ExprId, n: &Names) -> &'static str {
    match (n.bools.contains(&var), n.addresses.contains(&var)) {
        (true, _) => "bool",
        (false, true) => "address",
        (false, false) => "uint256",
    }
}

/* A value two paths give is declared once, with one type. In a file for a compiler
every path gives it as that type. */
pub fn fmt_assigned(var: ExprId, val: ExprId, n: &Names) -> String {
    if let Some(word) = handed_word(val, n) {
        return word;
    }
    if !matches!(expr::node(var), Node::Var(_)) {
        return fmt_expr(val, n);
    }
    match (declared_as(var, n), expr::as_const(val)) {
        ("bool", Some(c)) => (!c.is_zero()).to_string(),
        ("bool", None) => fmt_cond(val, n),
        ("address", _) => as_address(val, n),
        _ => fmt_number(val, 0, n),
    }
}

// A merged value is an address when every path gives it one, or gives it nothing.
pub fn note_address_vars(l: &Lifted, n: &mut Names) {
    let mut given: HashMap<ExprId, Vec<ExprId>> = HashMap::new();
    for (var, val) in l.edge_assigns.values().flatten() {
        given.entry(*var).or_default().push(*val);
    }
    for s in l.nodes.iter().flat_map(|nd| &nd.stmts) {
        if let Stmt::Assign { var, value } = s {
            given.entry(*var).or_default().push(*value);
        }
    }
    loop {
        let empty = |v: &ExprId| expr::as_const(*v).is_some_and(|c| c.is_zero());
        let fits = |vals: &Vec<ExprId>| {
            vals.iter().all(|v| is_address(*v, n) || empty(v))
                && vals.iter().any(|v| is_address(*v, n))
        };
        let new = |var: &ExprId| !n.addresses.contains(var) && !n.bools.contains(var);
        let found: Vec<ExprId> = given
            .iter()
            .filter(|(var, vals)| new(var) && fits(vals))
            .map(|(var, _)| *var)
            .collect();
        if found.is_empty() {
            return;
        }
        n.addresses.extend(found);
    }
}

fn zero_of(e: ExprId, n: &Names) -> &'static str {
    match is_address(e, n) {
        true => "address(0)",
        false => "0",
    }
}

fn as_address(e: ExprId, n: &Names) -> String {
    match expr::as_const(e) {
        Some(c) if c.is_zero() => "address(0)".to_string(),
        Some(c) => format!("address({})", c.to_hex_padded(20)),
        None if is_address(e, n) => fmt_expr(e, n),
        None => format!("address(uint160({}))", fmt_expr(e, n)),
    }
}

fn as_word(e: ExprId, n: &Names) -> String {
    if is_address(e, n) {
        return format!("uint256(uint160({}))", fmt_expr(e, n));
    }
    match is_bool(e, n) && !expr::is_const(e) {
        true => format!("({} ? 1 : 0)", fmt_expr(e, n)),
        false => fmt_expr(e, n),
    }
}

/* A word for memory, from a value the header gives another type. A number as long as an
address is read by a compiler as one, so it is stated as the number it is. */
fn stored_word(e: ExprId, n: &Names) -> String {
    let fixed = expr::as_const(e)
        .filter(|c| c.to_hex().len() == 42)
        .map(literal_word);
    fixed.unwrap_or_else(|| fmt_number(e, 0, n))
}

fn literal_word(c: U256) -> String {
    let number = c.to_hex();
    match number.len() == 42 {
        true => format!("uint256(uint160({number}))"),
        false => number,
    }
}

fn width_of(ty: &str) -> Option<u32> {
    match ty {
        "address" => Some(160),
        "bool" => Some(8),
        _ => ty.strip_prefix("uint").and_then(|d| d.parse().ok()),
    }
}

fn as_type(ty: &str, e: ExprId, n: &Names) -> String {
    let sized = |prefix: &str| {
        ty.strip_prefix(prefix)
            .is_some_and(|d| d.parse::<u32>().is_ok())
    };
    // A cast the text already makes to this type is not made twice.
    let made = || {
        let text = fmt_expr(e, n);
        let inner = text
            .strip_prefix(ty)
            .and_then(|rest| rest.strip_prefix('('))?;
        (solidity::close_of(inner) == Some(inner.len().checked_sub(1)?)).then_some(text)
    };
    match ty {
        "address" => as_address(e, n),
        "bool" if expr::is_const(e) => (expr::as_const(e) != Some(U256::ZERO)).to_string(),
        "bool" if is_bool(e, n) => fmt_expr(e, n),
        "bool" => format!("{} != 0", fmt_number(e, P_EQ + 1, n)),
        // A narrower unsigned number is taken as a word without a cast.
        "uint256" | "uint" => fmt_unsigned(e, n),
        _ if declared_type(e, n) == Some(ty) && !held_as_word(e, n) => fmt_expr(e, n),
        _ => made().unwrap_or_else(|| match ty {
            _ if ty.starts_with("int") && matches!(shown_as(e, n), TextType::Signed(_)) => {
                let text = fmt_expr(e, n);
                if held_as_word(e, n) {
                    match ty {
                        "int256" | "int" => format!("int256({text})"),
                        _ => format!("{ty}(int256({text}))"),
                    }
                } else {
                    format!("{ty}({text})")
                }
            }
            "int256" | "int" => match expr::as_const(e) {
                Some(c) if c.bits() >= 256 => format!("int256(uint256({}))", fmt_number(e, 0, n)),
                _ => format!("int256({})", fmt_number(e, 0, n)),
            },
            _ if sized("int") => match expr::as_const(e) {
                Some(c) if c.bits() >= 256 => {
                    format!("{ty}(int256(uint256({})))", fmt_number(e, 0, n))
                }
                _ => format!("{ty}(int256({}))", fmt_number(e, 0, n)),
            },
            "bytes32" => match expr::as_const(e) {
                Some(c) if c.is_zero() => "bytes32(0)".to_string(),
                Some(c) => format!("bytes32({})", c.to_hex_padded(32)),
                None => format!("bytes32({})", fmt_number(e, 0, n)),
            },
            _ if sized("bytes") => match expr::as_const(e) {
                Some(c) if c.is_zero() => format!("{ty}(0)"),
                Some(c) => format!("{ty}(bytes32({}))", c.to_hex_padded(32)),
                None => format!("{ty}(bytes32({}))", fmt_number(e, 0, n)),
            },
            _ => match (expr::as_const(e), width_of(ty)) {
                (Some(c), Some(bits)) if c.bits() > bits => {
                    format!("{ty}(uint256({}))", fmt_unsigned(e, n))
                }
                _ => format!("{ty}({})", fmt_unsigned(e, n)),
            },
        }),
    }
}

pub fn fmt_cond(cond: ExprId, n: &Names) -> String {
    if let Some(text) = difference_test(cond, n) {
        return text;
    }
    if is_bool(cond, n) {
        fmt_expr(cond, n)
    } else {
        format!("{} != {}", fmt_prec(cond, P_EQ + 1, n), zero_of(cond, n))
    }
}

fn difference_test(cond: ExprId, n: &Names) -> Option<String> {
    let (inner, sym) = match expr::node(cond) {
        Node::Op(op::ISZERO, v) => (v[0], "=="),
        _ => (cond, "!="),
    };
    let Node::Op(op::SUB | op::XOR, v) = expr::node(inner) else {
        return None;
    };
    let (left, right) = match expr::as_const(v[0]).is_some() && expr::as_const(v[1]).is_none() {
        true => (v[1], v[0]),
        false => (v[0], v[1]),
    };
    Some(format!(
        "{} {sym} {}",
        fmt_prec(left, P_EQ + 1, n),
        fmt_prec(right, P_EQ + 1, n)
    ))
}

pub fn event_placeholder_name(topic0: U256) -> String {
    let b = topic0.to_be_bytes();
    format!("Event_{:08x}", u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
}

// solc's ABI size checks are signed compares on a value that cannot be negative.
fn size_compare(o: u8, a: ExprId, b: ExprId, n: &Names) -> Option<String> {
    let k = expr::as_const(b)?;
    let (base, c) = expr::split_offset(a);
    let base = base?;
    let name = fmt_expr(base, n);
    if name != "msg.data.length" && name != "returndatasize()" {
        return None;
    }
    let bound = k.wrapping_sub(c);
    if bound.bits() > 64 {
        return None;
    }
    let sym = if o == op::SLT { "<" } else { ">" };
    Some(format!("{} {} {}", name, sym, bound.low_u64()))
}

pub type Blocks = HashMap<Option<ExprId>, Vec<(U256, u32)>>;

pub(crate) fn is_free_pointer(off: ExprId) -> bool {
    expr::as_const(off) == Some(U256::from_u64(FREE_POINTER))
}

#[must_use]
pub fn number_blocks(l: &Lifted) -> Blocks {
    let mut starts: Vec<ExprId> = l.entry_free_pointer().into_iter().collect();
    let mut seen: HashSet<ExprId> = HashSet::new();
    let mut note_loads = |roots: Vec<ExprId>, starts: &mut Vec<ExprId>| {
        let mut found: Vec<(u32, ExprId)> = Vec::new();
        let mut stack = roots;
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Node::MLoad(off, version) = expr::node(x) {
                if is_free_pointer(off) {
                    found.push((version, x));
                }
            }
            stack.extend(expr::children(x));
        }
        found.sort_unstable();
        starts.extend(found.into_iter().map(|(_, x)| x));
    };
    for nd in &l.nodes {
        for st in &nd.stmts {
            note_loads(crate::lift::stmt_exprs(st), &mut starts);
            if let Stmt::MStore {
                off,
                val,
                width: 32,
                ..
            } = st
            {
                if is_free_pointer(*off) {
                    starts.push(*val);
                }
            }
        }
        note_loads(crate::lift::term_exprs(&nd.term), &mut starts);
    }
    note_loads(
        l.edge_assigns
            .values()
            .flatten()
            .map(|(_, val)| *val)
            .collect(),
        &mut starts,
    );
    let mut blocks = Blocks::new();
    let mut number = 0;
    for start in starts {
        let (base, offset) = expr::split_offset(start);
        // Solidity before 0.4.22 starts its free memory at 0x60.
        if base.is_none() && offset < U256::from_u64(0x60) {
            continue;
        }
        let at = blocks.entry(base).or_default();
        if !at.iter().any(|(o, _)| *o == offset) {
            number += 1;
            at.push((offset, number));
        }
    }
    blocks
}

pub(crate) fn block_ref(e: ExprId, n: &Names) -> Option<(u32, U256)> {
    let blocks = n.blocks.as_ref()?;
    let (base, offset) = expr::split_offset(e);
    blocks
        .get(&base)?
        .iter()
        .filter(|(start, _)| *start <= offset)
        .max_by_key(|(start, _)| *start)
        .map(|(start, number)| (*number, offset.wrapping_sub(*start)))
}

fn fmt_block_ref(number: u32, offset: U256) -> String {
    if offset.is_zero() {
        format!("ptr{number}")
    } else {
        format!("ptr{number} + {}", offset.to_decimal())
    }
}

/* A word whose first four bytes alone are set, stored where the data of a call starts, is
the selector of that call. The word itself is what the store writes, so the name says
only which function the four bytes stand for. */
fn stored_selector(off: ExprId, val: ExprId, n: &Names) -> Option<String> {
    let word = expr::as_const(val).filter(|_| n.call_starts.contains(&off))?;
    let selector = (word >> 224).low_u64() as u32;
    let bare = selector != 0 && (word & expr::mask_bits(224)).is_zero();
    let sig = sigs::function(selector).filter(|_| bare)?;
    Some(format!("bytes32({}.selector)", sigs::name_of(&sig)))
}

// Memory holds words, so a value of another type is stored as the word it is.
fn fmt_stored_word(val: ExprId, n: &Names) -> String {
    match (expr::as_const(val), block_ref(val, n)) {
        (Some(_), Some((number, offset))) if offset.is_zero() => format!("ptr{number}"),
        // Vyper's places are shown as values of their own, which keep their types.
        _ if n.layout == MappingLayout::Vyper && n.memory != Memory::Framed => fmt_expr(val, n),
        _ => fmt_number(val, 0, n),
    }
}

#[derive(Clone, Debug)]
pub struct BlockLiteral {
    pub first: usize,
    pub rest: Vec<usize>,
    pub text: String,
}

// Blocks do not overlap, so the stores to one may be gathered past stores to others.
#[must_use]
pub fn block_literals(stmts: &[Stmt], hidden: &HashSet<usize>, n: &Names) -> Vec<BlockLiteral> {
    let word_of = |s: &Stmt| -> Option<(u32, u64, ExprId)> {
        let Stmt::MStore {
            off,
            val,
            width: 32,
            ..
        } = s
        else {
            return None;
        };
        let (number, offset) = block_ref(*off, n).filter(|(k, _)| !n.scalars.contains_key(k))?;
        let aligned =
            offset.fits_u64() && offset.low_u64().is_multiple_of(32) && offset.low_u64() < 32 * 64;
        let reads_memory = expr::contains(*val, &|x| matches!(x, Node::MLoad(..)));
        (aligned && !reads_memory).then(|| (number, offset.low_u64() / 32, *val))
    };
    /* A test that reads no memory says the same before a store as after it, and when it
    fails the store is undone with all else. The stores on its two sides are one run. */
    let reads = kind::MLOAD | kind::KECCAK_MEM | kind::COPIED_WORD;
    let passed = |s: &Stmt| {
        matches!(s, Stmt::Require { .. })
            && !crate::lift::stmt_exprs(s)
                .iter()
                .any(|e| expr::holds(*e, reads))
    };
    let live: Vec<usize> = (0..stmts.len()).filter(|i| !hidden.contains(i)).collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < live.len() {
        let mut end = at;
        let stored = |i: usize| word_of(&stmts[live[i]]).is_some();
        while end < live.len() && (stored(end) || (end > at && passed(&stmts[live[end]]))) {
            end += 1;
        }
        let mut by_block: BTreeMap<u32, Vec<(usize, u64, ExprId)>> = BTreeMap::new();
        for i in &live[at..end] {
            if let Some((number, index, val)) = word_of(&stmts[*i]) {
                by_block.entry(number).or_default().push((*i, index, val));
            }
        }
        for (number, words) in by_block {
            let mut sorted = words.clone();
            sorted.sort_by_key(|(_, index, _)| *index);
            let dense = sorted
                .iter()
                .map(|(_, index, _)| *index)
                .eq(0..sorted.len() as u64);
            if sorted.len() < 2 || !dense {
                continue;
            }
            let raw: Vec<ExprId> = sorted.iter().map(|(_, _, v)| *v).collect();
            let text = decode_plain_string(&raw)
                .filter(|_| {
                    expr::as_const(raw[0])
                        .and_then(|l| l.as_usize())
                        .is_some_and(|l| l.div_ceil(32) == raw.len() - 1)
                })
                .map(|t| format!("\"{t}\""));
            // In a file a block is written a word at a time, into memory it has taken.
            if text.is_none() {
                continue;
            }
            let values: Vec<String> = match text {
                Some(t) => vec![t],
                None => raw.iter().map(|v| fmt_stored_word(*v, n)).collect(),
            };
            let mut indices: Vec<usize> = words.iter().map(|(i, _, _)| *i).collect();
            indices.sort_unstable();
            out.push(BlockLiteral {
                first: indices[0],
                rest: indices[1..].to_vec(),
                text: format!("ptr{number} = memory({});", values.join(", ")),
            });
        }
        at = end.max(at + 1);
    }
    out
}

const WORD: u64 = 32;

/* One word of a block the function keeps to itself. A block of one word is a local
value. A longer one is a struct in memory, as it was for the author, which keeps the
function within the few values a compiler can reach at once. */
fn scalar_word(off: ExprId, n: &Names) -> Option<String> {
    let (number, offset) = block_ref(off, n)?;
    let words = *n.scalars.get(&number)?;
    let index = offset.low_u64() / WORD;
    let whole = offset.fits_u64() && offset.low_u64().is_multiple_of(WORD) && index < words;
    match (whole, words) {
        (false, _) => None,
        (true, 1) => Some(format!("s{number}_0")),
        (true, _) => Some(format!("s{number}.w{index}")),
    }
}

pub fn fmt_mem_word(off: ExprId, n: &Names) -> String {
    if let Some(name) = scalar_word(off, n) {
        return name;
    }
    if n.layout != MappingLayout::Vyper {
        return format!("mem[{}]", fmt_place(off, n));
    }
    let local = |c: U256| {
        (c.fits_u64() && c.low_u64() >= 2 * WORD && c.low_u64().is_multiple_of(WORD))
            .then(|| format!("loc_{:x}", c.low_u64()))
    };
    let scaled = |e: ExprId| match expr::node(e) {
        Node::Op(op::MUL, v) => [(v[0], v[1]), (v[1], v[0])]
            .into_iter()
            .find(|(_, by)| expr::as_const(*by) == Some(U256::from_u64(WORD)))
            .map(|(index, _)| index),
        Node::Op(op::SHL, v) if expr::as_const(v[0]) == Some(U256::from_u64(5)) => Some(v[1]),
        _ => None,
    };
    let named = match expr::split_offset(off) {
        (None, c) => local(c),
        (Some(base), c) => local(c)
            .zip(scaled(base))
            .map(|(name, index)| format!("{name}[{}]", fmt_expr(index, n))),
    };
    named.unwrap_or_else(|| format!("mem[{}]", fmt_place(off, n)))
}

// A place is spelled the way a store to it spells it, so one buffer has one spelling.
fn fmt_mem_at(e: ExprId, n: &Names) -> String {
    let e = framed_at(e, n);
    match (expr::as_const(e), block_ref(e, n)) {
        (Some(_), Some((number, offset))) => fmt_block_ref(number, offset),
        (Some(c), None) if !c.is_zero() && c.bits() <= 64 => c.to_hex(),
        _ => fmt_expr(e, n),
    }
}

pub fn fmt_mem_range(off: ExprId, len: ExprId, n: &Names) -> String {
    if n.memory == Memory::Framed {
        return fmt_bytes_range(off, len, n);
    }
    let start = fmt_mem_at(off, n);
    let end = expr::op2(op::ADD, off, len);
    let (past, from) = expr::split_offset(end);
    match past {
        Some(past) if expr::as_const(off) == Some(from) && block_ref(off, n).is_some() => {
            format!("mem[{start}:{start} + {}]", fmt_prec(past, P_ADD, n))
        }
        _ => format!("mem[{start}:{}]", fmt_mem_at(end, n)),
    }
}

/* Memory the file may write to: a block it has taken, or whatever an address that was
handed to it points at. A block not taken yet is free memory, where a compiler puts
values of its own between two lines of the text, and a fixed address is scratch space it
uses as well. A write to either is left in the notation no compiler reads. */
fn owned_memory(off: ExprId, n: &Names) -> bool {
    if n.layout == MappingLayout::Vyper {
        return n.memory == Memory::Framed;
    }
    // The words below the first block are the compiler's own in any file.
    if n.memory == Memory::Numbered {
        return expr::as_const(off).is_none_or(|at| at >= U256::from_u64(FIRST_BLOCK));
    }
    let within = block_ref(off, n).map(|(number, _)| number);
    match (
        within.or_else(|| block_started(off, n)),
        expr::split_offset(off).0,
    ) {
        (Some(number), _) => n.taken.borrow().contains(&number) || n.open.contains(&number),
        // Where the code knows the start of free memory as a number, a sum on a number
        // past that start is a place in its own layout of memory, which a file has not.
        (None, base) => {
            let laid_out = n.blocks.as_ref().is_some_and(|b| b.contains_key(&None));
            let past = expr::split_offset(off).1 >= U256::from_u64(0x80);
            base.is_some() && !(laid_out && past)
        }
    }
}

/* A compiler before 0.8 copies a `bytes`, text or array argument to a fixed place in
memory before the function's own code runs. A file declares such an argument as held in
memory, the compiler makes the copy, and the place is the argument's own. This is the
block and the argument, for the store that writes the length of the copy. */
fn held_argument(off: ExprId, val: ExprId, n: &Names) -> Option<(u32, u32)> {
    let (number, at) = block_ref(off, n).filter(|_| expr::is_const(off))?;
    let Node::CallDataLoad(length_at) = expr::node(val) else {
        return None;
    };
    let (place, past) = expr::split_offset(length_at);
    let Node::CallDataLoad(head) = expr::node(place?) else {
        return None;
    };
    let index = calldata_word_index(head).filter(|_| !n.in_helper)?;
    let ty = n.param_types.get(&index)?;
    let copied = dynamic_type(ty) && !ty.starts_with('(');
    (copied && at.is_zero() && past == U256::from_u64(4)).then_some((number, index))
}

// The rest of that copy: the bytes, and the word of zeros old code puts after them.
fn held_copy(to: ExprId, n: &Names) -> bool {
    let at = expr::konst(expr::split_offset(to).1);
    let block = block_ref(at, n).filter(|(k, _)| n.held.borrow().contains(k));
    block.is_some_and(|(_, within)| within == U256::from_u64(32))
}

fn block_started(e: ExprId, n: &Names) -> Option<u32> {
    match (block_ref(e, n), expr::node(e)) {
        (Some((number, at)), _) if at.is_zero() => Some(number),
        (_, Node::Op(op::ADD, v)) => v.iter().find_map(|x| block_started(*x, n)),
        _ => None,
    }
}

/* The code takes a block by moving the start of free memory past it. A file does the
same, so the block is memory nothing else is put in, and names the block by a value of
its own. A block the function keeps as local values needs no memory. */
fn fmt_taken(val: ExprId, n: &Names) -> Option<String> {
    let (number, end) = taking(val, n)?;
    if n.scalars.contains_key(&number) || n.ahead.borrow_mut().remove(&number) {
        return None;
    }
    n.taken.borrow_mut().insert(number);
    Some(format!("ptr{number} = _free(); _take({end});"))
}

fn taking(val: ExprId, n: &Names) -> Option<(u32, String)> {
    let blocks = n.blocks.as_ref()?;
    let (base, to) = expr::split_offset(val);
    let before = blocks.get(&base).into_iter().flatten();
    let fixed = before
        .filter(|(start, _)| *start < to)
        .max_by_key(|(start, _)| *start);
    match (fixed, expr::node(val)) {
        (Some((start, number)), _) => {
            let size = to.wrapping_sub(*start).to_decimal();
            Some((*number, format!("ptr{number} + {size}")))
        }
        // The size is worked out as the code runs: the new start is the block plus it.
        (None, Node::Op(op::ADD, v)) => {
            let number = v.iter().find_map(|x| block_started(*x, n))?;
            Some((number, fmt_op(op::ADD, &v, n).0))
        }
        _ => None,
    }
}

/* A new array has its length written a step before its block is taken. The writes
between the two touch that block alone, so a file can state the taking first. */
pub fn taking_ahead(stmts: &[Stmt], i: usize, n: &Names) -> Option<String> {
    let target = |s: &Stmt| match s {
        Stmt::MStore { off, .. } if !is_free_pointer(*off) => Some(*off),
        Stmt::Copy { dest, .. } => Some(*dest),
        _ => None,
    };
    let block = |at: ExprId| {
        let within = block_ref(at, n).map(|(number, _)| number);
        within.or_else(|| block_started(at, n))
    };
    let number = block(target(&stmts[i])?)?;
    if n.taken.borrow().contains(&number) {
        return None;
    }
    let writes = stmts[i..].iter();
    let writes = writes.take_while(|s| target(s).and_then(block) == Some(number));
    match stmts.get(i + writes.count())? {
        Stmt::MStore { off, val, .. } if is_free_pointer(*off) => {
            let found = taking(*val, n).filter(|(taken, _)| *taken == number);
            let stated = found.and_then(|_| fmt_taken(*val, n))?;
            n.ahead.borrow_mut().insert(number);
            Some(stated)
        }
        _ => None,
    }
}

/* Code that builds a value in free memory and takes the block when it is done writes
before it takes. A file takes the block first, where its length is fixed, so that
nothing a compiler makes between two lines can land in it. This is the taking, stated
ahead of the first write, or nothing where the block is taken already. */
fn taken_ahead(off: ExprId, n: &Names) -> String {
    let known = block_ref(off, n).and_then(|(number, _)| Some((number, *n.lengths.get(&number)?)));
    match known.filter(|(number, _)| !n.scalars.contains_key(number)) {
        Some((number, length)) if n.taken.borrow_mut().insert(number) => {
            n.ahead.borrow_mut().insert(number);
            format!("ptr{number} = _free(); _take(ptr{number} + {length}); ")
        }
        _ => String::new(),
    }
}

pub fn note_block_lengths(l: &Lifted, n: &mut Names) {
    let Some(blocks) = n.blocks.as_ref() else {
        return;
    };
    let mut lengths: HashMap<u32, Option<u64>> = HashMap::new();
    let (mut ever_taken, mut laid_out) = (HashSet::new(), HashSet::new());
    for s in l.nodes.iter().flat_map(|nd| &nd.stmts) {
        if let Stmt::Call { in_off, .. } = s {
            laid_out.extend(block_ref(*in_off, n).filter(|(_, at)| at.is_zero()));
        }
        let Stmt::MStore { off, val, .. } = s else {
            continue;
        };
        if !is_free_pointer(*off) {
            continue;
        }
        ever_taken.extend(taking(*val, n).map(|(number, _)| number));
        let (base, to) = expr::split_offset(*val);
        let before = blocks.get(&base).into_iter().flatten();
        let taken = before
            .filter(|(start, _)| *start < to)
            .max_by_key(|(start, _)| *start);
        if let Some((start, number)) = taken {
            let length = to.wrapping_sub(*start);
            let fixed = length.fits_u64().then(|| length.low_u64());
            let known = lengths.entry(*number).or_insert(fixed);
            *known = known.filter(|k| Some(*k) == fixed);
        }
    }
    // What a function gives back or fails with is laid out the same way, and read as
    // the function ends.
    for nd in &l.nodes {
        if let Term::Return {
            off, data: None, ..
        }
        | Term::Revert {
            off, data: None, ..
        } = &nd.term
        {
            laid_out.extend(block_ref(*off, n).filter(|(_, at)| at.is_zero()));
        }
    }
    n.lengths = lengths
        .into_iter()
        .filter_map(|(number, length)| Some((number, length?)))
        .collect();
    let open = laid_out.into_iter().map(|(number, _)| number);
    n.open = open.filter(|k| !ever_taken.contains(k)).collect();
}

pub fn fmt_mem_read(off: ExprId, n: &Names) -> String {
    let raw = (n.layout != MappingLayout::Vyper || n.memory == Memory::Framed)
        && scalar_word(off, n).is_none();
    match raw {
        true => format!("_memory({})", fmt_mem_off(off, n)),
        false => fmt_mem_word(off, n),
    }
}

fn fmt_bytes_range(off: ExprId, len: ExprId, n: &Names) -> String {
    match bytes_value(off, len) {
        Some(pointer) => format!("_bytes({})", fmt_mem_off(pointer, n)),
        None => format!("_range({}, {})", fmt_mem_off(off, n), fmt_expr(len, n)),
    }
}

/* A place worked out from the call alone may be any place: in a block the text names
elsewhere, or among the words a compiler keeps for itself. Text that reads or writes
there says what the code says only in memory laid out as the code's is, so the place is
marked with a name no file declares and the function stays exact. */
pub fn fmt_mem_off(off: ExprId, n: &Names) -> String {
    let named = n.memory == Memory::Named && n.layout != MappingLayout::Vyper;
    let in_block = block_ref(off, n).is_some() || block_started(off, n).is_some();
    match named && !in_block && expr::holds_no_pointer(off) {
        true => format!("anywhere({})", fmt_place(off, n)),
        false => fmt_place(off, n),
    }
}

fn fmt_place(off: ExprId, n: &Names) -> String {
    let off = framed_at(off, n);
    match (expr::as_const(off), block_ref(off, n)) {
        (Some(_), Some((number, offset))) => fmt_block_ref(number, offset),
        (Some(c), None) if c.bits() <= 64 => c.to_hex(),
        _ => fmt_expr(off, n),
    }
}

fn fmt_signed(e: ExprId, n: &Names) -> String {
    if let Some(c) = expr::as_const(e) {
        return fmt_int_const(c);
    }
    match shown_as(e, n) {
        TextType::Signed(_) => {
            let text = fmt_prec(e, P_UNARY, n);
            match held_as_word(e, n) {
                true => format!("int256({text})"),
                false => text,
            }
        }
        _ => format!("int256({})", fmt_number(e, 0, n)),
    }
}

pub fn packed_read(e: ExprId) -> Option<(U256, u32, u32)> {
    fn shifted_slot(e: ExprId) -> Option<(U256, u32)> {
        match expr::node(e) {
            Node::SLoad(k, false, _) => Some((expr::as_const(k)?, 0)),
            Node::Op(op::SHR, w) => {
                let s = expr::as_const(w[0])?;
                if let Node::SLoad(k, false, _) = expr::node(w[1]) {
                    if s.fits_u64() && s.low_u64() % 8 == 0 && s.low_u64() < 256 {
                        return Some((expr::as_const(k)?, s.low_u64() as u32));
                    }
                }
                None
            }
            Node::Op(op::DIV, w) => {
                let d = expr::as_const(w[1])?;
                if let Node::SLoad(k, false, _) = expr::node(w[0]) {
                    if d.is_power_of_two() && d.trailing_zeros() % 8 == 0 && d.trailing_zeros() > 0
                    {
                        return Some((expr::as_const(k)?, d.trailing_zeros()));
                    }
                }
                None
            }
            _ => None,
        }
    }
    match expr::node(e) {
        Node::Op(op::AND, v) => {
            let m = expr::as_const(v[1])?;
            if !m.is_low_mask() {
                return None;
            }
            let (k, s) = shifted_slot(v[0])?;
            let bits = m.bits();
            /* A field is a whole number of bytes or one flag bit. A mask of any other
            width takes part of a field, and naming that part would hide the mask. */
            if s + bits <= 256 && (bits == 1 || bits.is_multiple_of(8)) {
                Some((k, s / 8, bits))
            } else {
                None
            }
        }
        Node::Op(op::SIGNEXTEND, v) => {
            let nb = expr::as_const(v[0])?;
            if !nb.fits_u64() || nb.low_u64() >= 31 {
                return None;
            }
            let (k, s) = shifted_slot(v[1])?;
            let bits = 8 * (nb.low_u64() as u32 + 1);
            if s + bits <= 256 {
                Some((k, s / 8, bits))
            } else {
                None
            }
        }
        Node::Op(op::SHR, _) | Node::Op(op::DIV, _) => {
            let (k, s) = shifted_slot(e)?;
            if s > 0 {
                Some((k, s / 8, 256 - s))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn packed_write(key: ExprId, val: ExprId) -> Option<(U256, u32, u32, ExprId)> {
    let k = expr::as_const(key)?;
    let read = |e: ExprId| match expr::node(e) {
        Node::SLoad(kk, false, _) => expr::as_const(kk),
        _ => None,
    };
    packed_write_of(k, val, &read)
}

/* A second write to a slot keeps bytes of the word the first one stored, which is no
longer a read of the slot. The printer shows that word by the slot's name, so a write
that keeps it is a write to one variable all the same. */
fn packed_write_shown(key: ExprId, val: ExprId, n: &Names) -> Option<(U256, u32, u32, ExprId)> {
    let k = expr::as_const(key)?;
    let name = fmt_slot(key, n, SlotSpace::Persistent);
    let read = |e: ExprId| match expr::node(e) {
        Node::SLoad(kk, false, _) => expr::as_const(kk),
        _ => (fmt_expr(e, n) == name).then_some(k),
    };
    packed_write_of(k, val, &read)
}

fn packed_write_of(
    k: U256,
    val: ExprId,
    read: &dyn Fn(ExprId) -> Option<U256>,
) -> Option<(U256, u32, u32, ExprId)> {
    if let Node::Op(op::AND, w) = expr::node(val) {
        if let (kk, Some(keep)) = (read(w[0]), expr::as_const(w[1])) {
            if kk == Some(k) {
                let field = !keep;
                let s = field.trailing_zeros();
                let shifted = field >> s;
                if !field.is_zero() && shifted.is_low_mask() && s % 8 == 0 {
                    return Some((k, s / 8, shifted.bits(), expr::konst(U256::ZERO)));
                }
            }
        }
    }
    let Node::Op(op::OR, v) = expr::node(val) else {
        return None;
    };
    for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
        let Node::Op(op::AND, w) = expr::node(a) else {
            continue;
        };
        let (Some(kk), Some(keep)) = (read(w[0]), expr::as_const(w[1])) else {
            continue;
        };
        if kk != k {
            continue;
        }
        let field = !keep;
        if field.is_zero() {
            continue;
        }
        let s = field.trailing_zeros();
        let shifted = field >> s;
        if !shifted.is_low_mask() || s % 8 != 0 {
            continue;
        }
        let bits = shifted.bits();
        let mut value = if s == 0 {
            b
        } else {
            match expr::node(b) {
                Node::Op(op::SHL, x) if expr::as_const(x[0]) == Some(U256::from_u64(s as u64)) => {
                    x[1]
                }
                Node::Op(op::MUL, x)
                    if expr::as_const(x[1])
                        .is_some_and(|c| c.is_power_of_two() && c.trailing_zeros() == s) =>
                {
                    x[0]
                }
                Node::Const(c) => expr::konst(c >> s),
                _ => expr::op2(op::SHR, expr::konst_u64(s as u64), b),
            }
        };
        if let Node::Op(op::AND, x) = expr::node(value) {
            if expr::as_const(x[1]) == Some(expr::mask_bits(bits)) {
                value = x[0];
            }
        }
        return Some((k, s / 8, bits, value));
    }
    None
}

// Only when the declared type fills exactly the cleared bytes.
// Then the kept bytes are known to be zero and the mask is noise.
pub fn element_write(key: ExprId, val: ExprId, n: &Names) -> Option<(U256, ExprId)> {
    let root = element_root(key)?;
    let width_bits = element_width(n.elem_types.get(&root)?)?;
    let kept_mask = |e: ExprId| -> Option<U256> {
        let Node::Op(op::AND, w) = expr::node(e) else {
            return None;
        };
        // The word kept can be the one an earlier write stored, shown by the same name.
        let same = |a: ExprId| match expr::node(a) {
            Node::SLoad(k, false, _) if k == key => true,
            _ => fmt_expr(a, n) == fmt_slot(key, n, SlotSpace::Persistent),
        };
        [(w[0], w[1]), (w[1], w[0])]
            .into_iter()
            .find_map(|(a, b)| expr::as_const(b).filter(|_| same(a)))
    };
    let keeps = |e: ExprId| kept_mask(e).is_some_and(|m| !m == expr::mask_bits(width_bits));
    match expr::node(val) {
        Node::Op(op::OR, v) if keeps(v[1]) => Some((root, v[0])),
        Node::Op(op::OR, v) if keeps(v[0]) => Some((root, v[1])),
        _ if keeps(val) => Some((root, expr::konst(U256::ZERO))),
        _ => None,
    }
}

fn element_typed_load(e: ExprId, n: &Names) -> Option<ExprId> {
    let Node::Op(op::AND, v) = expr::node(e) else {
        return None;
    };
    for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
        let (Node::SLoad(key, false, _), Some(m)) = (expr::node(a), expr::as_const(b)) else {
            continue;
        };
        if !m.is_low_mask() {
            continue;
        }
        let root = element_root(key)?;
        let width = element_width(n.elem_types.get(&root)?)?;
        if m.bits() == width {
            return Some(a);
        }
    }
    None
}

pub fn element_width(ty: &str) -> Option<u32> {
    match ty {
        "bool" => Some(8),
        "address" => Some(160),
        t => t.strip_prefix("uint")?.parse().ok(),
    }
}

pub fn element_root(key: ExprId) -> Option<U256> {
    match expr::node(key) {
        Node::Keccak(words, 0) if words.len() == 2 => words
            .iter()
            .find_map(|w| expr::as_const(*w).filter(|c| c.bits() <= 32)),
        Node::Keccak(words, 0) if words.len() == 1 => expr::as_const(words[0]),
        Node::Op(op::ADD, v) => v.iter().find_map(|a| match expr::node(*a) {
            Node::Keccak(w, 0) if w.len() == 1 => expr::as_const(w[0]),
            Node::Const(c) => array_element(c).map(|(s, _)| s),
            _ => None,
        }),
        Node::Const(c) => array_element(c).map(|(s, _)| s),
        _ => None,
    }
}

fn slot_name(s: U256, n: &Names, space: SlotSpace) -> String {
    // The names belong to storage. A transient slot with the same number is another place.
    if let Some(name) = n.storage.get(&s).filter(|_| space == SlotSpace::Persistent) {
        return name.clone();
    }
    let prefix = match space {
        SlotSpace::Persistent => "stor",
        SlotSpace::Transient => "tstor",
    };
    if s.bits() <= 32 {
        format!("{}_{}", prefix, s.to_decimal())
    } else {
        format!("{}_{}", prefix, s.to_hex())
    }
}

fn base_name(e: ExprId, n: &Names, space: SlotSpace) -> String {
    match expr::as_const(e) {
        Some(c) if array_element(c).is_none() => slot_name(c, n, space),
        _ => fmt_slot_no_len(e, n, space),
    }
}

fn strip_mapping_layers(mut ty: &str, mut depth: usize) -> Option<&str> {
    while depth > 0 {
        let rest = ty.strip_prefix("mapping(")?.strip_suffix(')')?;
        let (_, val) = rest.split_once(" => ")?;
        ty = val.trim();
        depth -= 1;
    }
    Some(ty)
}

fn is_mapping_dyn_array_head(e: ExprId, n: &Names) -> bool {
    if expr::is_const(e) {
        return false;
    }
    let Some(path) = crate::ssa::slot_path(e, n.layout) else {
        return false;
    };
    if path.steps.is_empty()
        || !path
            .steps
            .iter()
            .all(|s| matches!(s, crate::ssa::Step::Key(_)))
    {
        return false;
    }
    let Some(ty) = n.storage_types.get(&path.root) else {
        return false;
    };
    strip_mapping_layers(ty, path.steps.len()).is_some_and(|inner| inner.ends_with("[]"))
}

fn struct_array_stride(slot: U256, n: &Names) -> Option<u64> {
    if n.struct_depth.get(&slot) != Some(&1)
        || (!n.dyn_arrays.contains(&slot) && !n.array_bases.contains(&slot))
    {
        return None;
    }
    let max_off = n
        .members
        .keys()
        .filter(|(r, _)| *r == slot)
        .map(|(_, o)| *o)
        .max()?;
    (max_off > 0).then_some(max_off + 1)
}

fn div_stride(idx: ExprId, extra: i64, stride: u64) -> Option<(ExprId, u64)> {
    fn terms(e: ExprId, out: &mut Vec<ExprId>) {
        match expr::node(e) {
            Node::Op(op::ADD, v) => v.iter().for_each(|t| terms(*t, out)),
            _ => out.push(e),
        }
    }
    let mut all = Vec::new();
    terms(idx, &mut all);
    let mut c_sum = if extra >= 0 {
        U256::from_u64(extra as u64)
    } else {
        U256::ZERO.wrapping_sub(U256::from_u64(extra.unsigned_abs()))
    };
    let mut rest = Vec::new();
    for t in all {
        if let Some(c) = expr::as_const(t) {
            c_sum = c_sum.wrapping_add(c);
        } else {
            rest.push(t);
        }
    }
    if !c_sum.fits_u64() {
        return None;
    }
    let c_u64 = c_sum.low_u64();
    let q = c_u64 / stride;
    let off = c_u64 % stride;
    match rest.as_slice() {
        [] => Some((expr::konst(U256::from_u64(q)), off)),
        [only] => {
            let stride_u256 = U256::from_u64(stride);
            let base = match expr::node(*only) {
                Node::Op(op::MUL, v) if expr::as_const(v[0]) == Some(stride_u256) => Some(v[1]),
                Node::Op(op::MUL, v) if expr::as_const(v[1]) == Some(stride_u256) => Some(v[0]),
                Node::Op(op::SHL, v)
                    if stride.is_power_of_two()
                        && expr::as_const(v[0])
                            == Some(U256::from_u64(stride.trailing_zeros() as u64)) =>
                {
                    Some(v[1])
                }
                _ => None,
            }?;
            let index = if q == 0 {
                base
            } else {
                expr::op2(op::ADD, base, expr::konst(U256::from_u64(q)))
            };
            Some((index, off))
        }
        _ => None,
    }
}

/* A slot that is a mapping's value slot plus i * k plus c, with c below k, is field c of
element i in a list of records k slots long. The sum may come in any order and nesting. */
fn record_field(e: ExprId) -> Option<(ExprId, ExprId, U256)> {
    fn terms(e: ExprId, out: &mut Vec<ExprId>) {
        match expr::node(e) {
            Node::Op(op::ADD, v) => v.iter().for_each(|t| terms(*t, out)),
            _ => out.push(e),
        }
    }
    let mut all = Vec::new();
    terms(e, &mut all);
    let hashed = |t: &ExprId| matches!(expr::node(*t), Node::Keccak(w, 0) if w.len() == 2);
    let [record] = all.iter().copied().filter(hashed).collect::<Vec<_>>()[..] else {
        return None;
    };
    let mut field = U256::ZERO;
    let mut scaled = None;
    for t in all.into_iter().filter(|t| *t != record) {
        match (expr::as_const(t), expr::node(t)) {
            (Some(c), _) => field = field.wrapping_add(c),
            (None, Node::Op(op::MUL, v)) if scaled.is_none() => {
                let pairs = [(v[0], v[1]), (v[1], v[0])].into_iter();
                let mut found = pairs.filter_map(|(i, k)| Some((i, expr::as_const(k)?)));
                scaled = Some(found.find(|(_, k)| k > &U256::ONE)?);
            }
            _ => return None,
        }
    }
    let (i, k) = scaled?;
    (field < k).then_some((record, i, field))
}

fn struct_member(e: ExprId, n: &Names) -> Option<(U256, u64, &String)> {
    if n.struct_depth.is_empty() {
        return None;
    }
    let path = crate::ssa::slot_path(e, n.layout)?;
    let depth = *n.struct_depth.get(&path.root)?;
    let selects = |steps: &[crate::ssa::Step]| {
        steps.len() == depth
            && steps
                .iter()
                .all(|s| !matches!(s, crate::ssa::Step::Offset(_)))
    };
    let offset = match path.steps.split_last() {
        Some((crate::ssa::Step::Offset(o), element)) if selects(element) => *o,
        Some((crate::ssa::Step::Index(idx), [])) if depth == 1 => {
            if let Some(stride) = struct_array_stride(path.root, n) {
                div_stride(*idx, 0, stride)?.1
            } else {
                0
            }
        }
        _ if selects(&path.steps) => 0,
        _ => return None,
    };
    let name = n.members.get(&(path.root, offset))?;
    Some((path.root, offset, name))
}

fn member_field_read(e: ExprId, n: &Names) -> Option<String> {
    if n.member_fields.is_empty() {
        return None;
    }
    let field = crate::ssa::field_read(e)?;
    if field.signed {
        return None;
    }
    member_field(field.key, field.bit_offset, field.bits, n)
}

fn member_field(key: ExprId, bit_offset: u32, bits: u32, n: &Names) -> Option<String> {
    let (root, offset, member) = struct_member(key, n)?;
    let name = n.member_fields.get(&(root, offset, bit_offset / 8, bits))?;
    let whole = fmt_slot(key, n, SlotSpace::Persistent);
    Some(format!("{}{}", whole.strip_suffix(member.as_str())?, name))
}

fn member_field_with_ty(
    key: ExprId,
    bit_offset: u32,
    bits: u32,
    n: &Names,
) -> Option<(String, String)> {
    let (root, offset, member) = struct_member(key, n)?;
    let byte_off = bit_offset / 8;
    let name = n.member_fields.get(&(root, offset, byte_off, bits))?;
    let whole = fmt_slot(key, n, SlotSpace::Persistent);
    let full = format!("{}{}", whole.strip_suffix(member.as_str())?, name);
    let is_bool = name == member
        && byte_off == 0
        && n.member_fields
            .get(&(root, offset, 0, 1))
            .is_some_and(|b| b == member);
    let ty = if is_bool {
        "bool".to_string()
    } else {
        member_field_ty(bits)
    };
    Some((full, ty))
}

fn fmt_slot_no_len(e: ExprId, n: &Names, space: SlotSpace) -> String {
    let text = fmt_slot_path(e, n, space);
    match struct_member(e, n) {
        Some((_, 0, name))
            if space == SlotSpace::Persistent && !text.ends_with(&format!(".{name}")) =>
        {
            format!("{text}.{name}")
        }
        _ => text,
    }
}

pub fn fmt_slot(e: ExprId, n: &Names, space: SlotSpace) -> String {
    /* Framed code hashes a key after its slot, where a mapping a file declares hashes it
    before, and it tests the place in a list itself, where a file would test it against
    a length the code never states. So a slot that is worked out, or that lies inside a
    list, is shown as the slot the code goes to, which a file can state. */
    let worked_out = match expr::as_const(e) {
        Some(c) => array_element(c).is_some(),
        None => true,
    };
    if n.memory == Memory::Framed && worked_out {
        let prefix = match space {
            SlotSpace::Persistent => "stor",
            SlotSpace::Transient => "tstor",
        };
        return format!("{prefix}[{}]", fmt_expr(e, n));
    }
    let text = fmt_slot_no_len(e, n, space);
    if space == SlotSpace::Persistent && is_mapping_dyn_array_head(e, n) {
        return format!("{text}.length");
    }
    text
}

fn fmt_slot_path(e: ExprId, n: &Names, space: SlotSpace) -> String {
    let prefix = match space {
        SlotSpace::Persistent => "stor",
        SlotSpace::Transient => "tstor",
    };
    if let Some(c) = expr::as_const(e) {
        if let Some(name) = n.storage.get(&c).filter(|_| space == SlotSpace::Persistent) {
            if n.dyn_arrays.contains(&c) {
                return format!("{}.length", name);
            }
            return name.clone();
        }
        if let Some((s, k)) = array_element(c) {
            if space == SlotSpace::Persistent {
                if let Some(stride) = struct_array_stride(s, n) {
                    let idx = k / stride;
                    let off = k % stride;
                    if let Some(member) = n.members.get(&(s, off)) {
                        return format!("{}[{idx}].{member}", slot_name(s, n, space));
                    }
                }
            }
            return format!("{}[{}]", slot_name(s, n, space), k);
        }
        return if c.bits() <= 32 {
            format!("{}_{}", prefix, c.to_decimal())
        } else {
            format!("{}_{}", prefix, c.to_hex())
        };
    }
    match expr::node(e) {
        Node::Keccak(words, 0) if words.len() == 2 => {
            let (key, slot) = match n.layout {
                MappingLayout::Vyper => (words[1], words[0]),
                MappingLayout::Solidity => (words[0], words[1]),
            };
            format!("{}[{}]", base_name(slot, n, space), fmt_expr(key, n))
        }
        Node::Keccak(words, 0) if words.len() == 1 => {
            if space == SlotSpace::Persistent {
                if let Some(s) = expr::as_const(words[0]) {
                    if struct_array_stride(s, n).is_some() {
                        if let Some(member) = n.members.get(&(s, 0)) {
                            return format!("{}[0].{member}", base_name(words[0], n, space));
                        }
                    }
                }
            }
            format!("{}[0]", base_name(words[0], n, space))
        }
        Node::Op(op::ADD, v) => {
            let (base, idx) = (v[0], v[1]);
            if let Some((record, i, field)) = record_field(e) {
                if struct_member(e, n).is_none() {
                    let path = fmt_slot_path(record, n, space);
                    return format!("{path}[{}].field{}", fmt_expr(i, n), field.to_decimal());
                }
            }
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some((s, k)) = expr::as_const(a).and_then(hashed_slot) {
                    if space == SlotSpace::Persistent {
                        if let Some(stride) = struct_array_stride(s, n) {
                            if let Some((idx_expr, off)) = div_stride(b, k, stride) {
                                if let Some(member) = n.members.get(&(s, off)) {
                                    return format!(
                                        "{}[{}].{member}",
                                        slot_name(s, n, space),
                                        fmt_expr(idx_expr, n)
                                    );
                                }
                            }
                        }
                    }
                    return format!(
                        "{}[{}]",
                        slot_name(s, n, space),
                        offset_index(&fmt_expr(b, n), k)
                    );
                }
            }
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if let (Some(c), true) = (expr::as_const(a), is_plain_index(b)) {
                    if let Some((root, off)) = fixed_array_base(c, &n.array_bases) {
                        let idx_s = if off.is_zero() {
                            fmt_expr(b, n)
                        } else {
                            format!("{} + {}", fmt_expr(b, n), off.to_decimal())
                        };
                        return format!("{}[{}]", slot_name(root, n, space), idx_s);
                    }
                }
            }
            match expr::node(base) {
                Node::Keccak(words, 0) if words.len() == 1 => {
                    if space == SlotSpace::Persistent {
                        if let Some(s) = expr::as_const(words[0]) {
                            if let Some(stride) = struct_array_stride(s, n) {
                                if let Some((idx_expr, off)) = div_stride(idx, 0, stride) {
                                    if let Some(member) = n.members.get(&(s, off)) {
                                        return format!(
                                            "{}[{}].{member}",
                                            base_name(words[0], n, space),
                                            fmt_expr(idx_expr, n)
                                        );
                                    }
                                }
                            }
                        }
                    }
                    format!("{}[{}]", base_name(words[0], n, space), fmt_expr(idx, n))
                }
                Node::Keccak(words, 0) if words.len() == 2 => {
                    let path = fmt_slot_path(base, n, space);
                    match (struct_member(e, n), expr::as_const(idx)) {
                        (Some((_, _, name)), _) => format!("{path}.{name}"),
                        (None, Some(field)) => format!("{path}.field{}", field.to_decimal()),
                        (None, None) => format!("{path}[{}]", fmt_expr(idx, n)),
                    }
                }
                _ => format!("{}[{}]", prefix, fmt_expr(e, n)),
            }
        }
        _ => format!("{}[{}]", prefix, fmt_expr(e, n)),
    }
}

fn env_name(o: u8, seq: u32, n: &Names) -> String {
    match o {
        op::ADDRESS => "address(this)".into(),
        op::ORIGIN => "tx.origin".into(),
        op::CALLER => "msg.sender".into(),
        op::CALLVALUE => "msg.value".into(),
        op::CALLTOKENVALUE => "msg.tokenvalue".into(),
        op::CALLTOKENID => "msg.tokenid".into(),
        op::CALLDATASIZE => "msg.data.length".into(),
        op::CODESIZE => "address(this).code.length".into(),
        op::GASPRICE => "tx.gasprice".into(),
        op::RETURNDATASIZE => "returndatasize()".into(),
        op::COINBASE => "block.coinbase".into(),
        op::TIMESTAMP => "block.timestamp".into(),
        op::NUMBER => "block.number".into(),
        op::PREVRANDAO => "block.prevrandao".into(),
        op::GASLIMIT => "block.gaslimit".into(),
        op::CHAINID => "block.chainid".into(),
        op::SELFBALANCE => "address(this).balance".into(),
        op::BASEFEE => "block.basefee".into(),
        op::BLOBBASEFEE => "block.blobbasefee".into(),
        op::GAS
            if n.gas_named
                .borrow()
                .contains(&expr::intern(Node::Env(o, seq))) =>
        {
            format!("gasleft_{}", n.seq(seq))
        }
        op::GAS => format!("gasleft_{}()", n.seq(seq)),
        op::MSIZE => format!("msize_{}()", n.seq(seq)),
        op::PC => "pc".into(),
        _ => format!("{}()", op::name(o).to_lowercase()),
    }
}

fn dynamic_type(ty: &str) -> bool {
    ty == "bytes" || ty == "string" || ty.ends_with(']') || ty.starts_with('(')
}

// A word of the call data a function header declares by name with a type of one word.
fn named_word(off: ExprId, n: &Names) -> bool {
    let index = calldata_word_index(off).filter(|_| !n.in_helper);
    let declared = index.and_then(|i| n.param_types.get(&i));
    declared.is_some_and(|ty| !dynamic_type(ty))
}

fn copy_source(kind: u8) -> &'static str {
    match kind {
        op::CALLDATACOPY => "msg.data",
        op::CODECOPY => "address(this).code",
        op::RETURNDATACOPY => "returndata",
        op::EXTCODECOPY => "extcode",
        op::MCOPY => "mem",
        _ => "copied",
    }
}

pub fn field_name(e: ExprId, n: &Names) -> Option<String> {
    member_field_read(e, n).or_else(|| {
        let field = packed_read(e).filter(|_| !n.fields.is_empty())?;
        n.fields.get(&field).cloned()
    })
}

fn fmt_inner(e: ExprId, n: &Names) -> (String, u8) {
    if let Some(text) = field_name(e, n) {
        return (text, P_PRIMARY);
    }
    if let Some(load) = element_typed_load(e, n) {
        return (fmt_expr(load, n), P_PRIMARY);
    }
    if !expr::is_const(e) {
        if let Some((number, offset)) = block_ref(e, n) {
            let precedence = if offset.is_zero() { P_PRIMARY } else { P_ADD };
            return (fmt_block_ref(number, offset), precedence);
        }
    }
    match expr::node(e) {
        Node::Const(c) => (fmt_const(c), P_PRIMARY),
        Node::Env(op::RETURNDATASIZE, _) => ("_returndatasize()".into(), P_PRIMARY),
        Node::Env(o, seq) => (env_name(o, seq, n), P_PRIMARY),
        Node::Var(v) => (format!("v{}", n.var(v)), P_PRIMARY),
        Node::Arg(i) => (
            n.args
                .get(&i)
                .cloned()
                .unwrap_or_else(|| format!("arg{}", i)),
            P_PRIMARY,
        ),
        Node::Unknown(u) => (format!("unknown_{}", n.seq(u)), P_PRIMARY),
        /* For a compiler an argument of a dynamic type is the data itself, where the
        code has the place the data lies at. The place is read from the call data, as is
        any word of the call data that is not an argument of its own. */
        Node::CallDataLoad(off) if !named_word(off, n) => {
            (format!("_calldata({})", fmt_expr(off, n)), P_PRIMARY)
        }
        Node::CallDataLoad(off) => {
            // Inside a helper the name argN is taken by what the caller passed.
            if let Some(i) = calldata_word_index(off).filter(|_| !n.in_helper) {
                return (
                    n.params
                        .get(&i)
                        .cloned()
                        .unwrap_or_else(|| format!("arg{}", i)),
                    P_PRIMARY,
                );
            }
            if expr::as_const(off) == Some(U256::ZERO) {
                return ("msg.data[0:32]".into(), P_PRIMARY);
            }
            (format!("calldata[{}]", fmt_expr(off, n)), P_PRIMARY)
        }
        Node::MLoad(off, _) if n.answers.borrow().contains_key(&off) => {
            let (seq, at) = n.answers.borrow()[&off];
            (format!("_word(returned_{}, {at})", n.seq(seq)), P_PRIMARY)
        }
        /* A read of memory through an address is written as one. It reads what the file
        itself put there, so it only gives the word the code read where the memory was
        laid out the same way, as it is for a value a compiler made. */
        Node::MLoad(off, _) => (fmt_mem_read(off, n), P_PRIMARY),
        Node::SLoad(key, false, _) if whole_packed(key, n).is_some() => {
            (whole_packed(key, n).unwrap_or_default(), P_PRIMARY)
        }
        Node::SLoad(key, transient, _) => (
            fmt_slot(key, n, SlotSpace::from_transient(transient)),
            P_PRIMARY,
        ),
        Node::Keccak(..) if expr::pieces(e).is_some() => {
            let pieces = expr::pieces(e).unwrap_or_default();
            /* Where every piece is a whole word, abi.encode says so whatever the type of
            each value. Packed, an address or a short number would read as fewer bytes. */
            let whole = pieces.iter().all(|p| p.1 == 32);
            let part = |p: &(ExprId, u8)| match (whole, p.1) {
                (true, _) => fmt_expr(p.0, n),
                (false, 32) => fmt_whole_word(p.0, n),
                (false, _) => fmt_piece(p, n),
            };
            let parts: Vec<String> = pieces.iter().map(part).collect();
            let encoder = match whole {
                true => "abi.encode",
                false => "abi.encodePacked",
            };
            (
                hash_word(format!("keccak256({encoder}({}))", parts.join(", "))),
                P_PRIMARY,
            )
        }
        Node::Keccak(words, tail) => {
            let mut parts: Vec<String> = Vec::new();
            for (i, w) in words.iter().enumerate() {
                if tail > 0 && i == words.len() - 1 {
                    parts.push(format!("bytes{}({})", tail, fmt_expr(*w, n)));
                } else if tail > 0 {
                    parts.push(fmt_whole_word(*w, n));
                } else {
                    parts.push(fmt_expr(*w, n));
                }
            }
            let encoder = match tail {
                0 => "abi.encode",
                _ => "abi.encodePacked",
            };
            (
                hash_word(format!("keccak256({encoder}({}))", parts.join(", "))),
                P_PRIMARY,
            )
        }
        Node::KeccakMem(off, len, _) => {
            /* Memory hashed as it lies is hashed where it lies. Copied out to be
            hashed, the copy would land in free memory, which is often the very place
            the code laid the bytes out. */
            let hashed = match bytes_value(off, len) {
                Some(_) => format!("keccak256({})", fmt_bytes_range(off, len, n)),
                None => format!("_keccak({}, {})", fmt_mem_off(off, n), fmt_expr(len, n)),
            };
            (hash_word(hashed), P_PRIMARY)
        }
        Node::CallResult(seq) => (format!("success_{}", n.seq(seq)), P_PRIMARY),
        Node::CreateResult(seq) => (format!("deployed_{}", n.seq(seq)), P_PRIMARY),
        Node::ReturnData(seq, off) => (
            format!("_word(returned_{}, {})", n.seq(seq), fmt_expr(off, n)),
            P_PRIMARY,
        ),
        // A word copied from memory is spelled like the store that wrote it.
        Node::CopiedWord(op::MCOPY, src, _) => (fmt_mem_read(src, n), P_PRIMARY),
        Node::CopiedWord(op::CALLDATACOPY, src, _) => {
            (format!("_calldata({})", fmt_expr(src, n)), P_PRIMARY)
        }
        Node::CopiedWord(op::CODECOPY, src, _) if n.memory == Memory::Framed => {
            let fixed = expr::as_const(src).filter(|c| c.fits_u64());
            let word = match fixed {
                Some(at) => code_word(at.low_u64(), n),
                None => {
                    let (from, at) = fmt_code_place(src, n);
                    format!("_coded({from}, {at})")
                }
            };
            (word, P_PRIMARY)
        }
        // What came back from a call is read where it lies, by a call that copies the
        // word out and hands it over with nothing in between.
        Node::CopiedWord(op::RETURNDATACOPY, src, _) => (
            format!("_returned_word({})", fmt_number(src, 0, n)),
            P_PRIMARY,
        ),
        Node::CopiedWord(kind, src, _) => (
            format!("{}[{}]", copy_source(kind), fmt_expr(src, n)),
            P_PRIMARY,
        ),
        Node::IntRet(seq, j) => (format!("ret_{}_{}", n.seq(seq), j), P_PRIMARY),
        /* A division no test guards gives nothing when it divides by nothing. A file's
        own division fails there even where it is told not to test, so the machine's is
        asked for by name. */
        Node::Op(o @ (op::DIV | op::MOD | op::SDIV | op::SMOD), v) if n.unchecked(e) => {
            let name = match o {
                op::DIV => "_div",
                op::MOD => "_mod",
                op::SDIV => "_sdiv",
                _ => "_smod",
            };
            let divided = format!(
                "{name}({}, {})",
                fmt_number(v[0], 0, n),
                fmt_number(v[1], 0, n)
            );
            (divided, P_PRIMARY)
        }
        /* A product by a power of two that nothing tests moves bits, and is cut as a
        shift is. It is given its own brackets: a shift binds looser than the sum a
        product usually stands in. */
        Node::Op(op::MUL, v) if n.unchecked(e) => match shifted_by(&v) {
            Some((value, by)) => {
                let shown = format!("({} << {by})", fmt_number(value, P_SHIFT, n));
                (shown, P_PRIMARY)
            }
            None => (format!("unchecked({})", fmt_bare(e, 0, n)), P_PRIMARY),
        },
        Node::Op(..) if n.unchecked(e) => (format!("unchecked({})", fmt_bare(e, 0, n)), P_PRIMARY),
        Node::Op(o, v) => {
            if let (op::ADD | op::SUB | op::MUL, Some(bits)) = (o, n.signed_type(e)) {
                return fmt_signed_step(o, &v, bits, n);
            }
            if let (op::ADD | op::MUL, Some(bits)) = (o, n.narrow_type(e)) {
                return fmt_narrow_step(o, &v, bits, n);
            }
            fmt_op(o, &v, n)
        }
    }
}

/* A sum the code tests as a signed number is a sum of signed numbers, of the width the
test holds it to. On words it would be tested as an unsigned one. */
fn fmt_signed_step(o: u8, v: &[ExprId], bits: u32, n: &Names) -> (String, u8) {
    let ty = format!("int{bits}");
    let (sign, prec) = match o {
        op::ADD => ("+", P_ADD),
        op::SUB => ("-", P_ADD),
        _ => ("*", P_MUL),
    };
    let part = |x: ExprId| match expr::as_const(x) {
        Some(c) => format!("{ty}({})", fmt_int_const(c)),
        None => as_type(&ty, x, n),
    };
    if o == op::SUB && expr::as_const(v[0]) == Some(U256::ZERO) {
        return (format!("-{}", part(v[1])), P_UNARY);
    }
    (format!("{} {sign} {}", part(v[0]), part(v[1])), prec)
}

fn fmt_narrow_step(o: u8, v: &[ExprId], bits: u32, n: &Names) -> (String, u8) {
    let (number, fixed) = match expr::is_const(v[0]) {
        true => (v[1], v[0]),
        false => (v[0], v[1]),
    };
    let ty = format!("uint{bits}");
    let (sign, prec) = match o {
        op::ADD => ("+", P_ADD),
        _ => ("*", P_MUL),
    };
    let fixed = match expr::is_const(fixed) {
        true => fmt_prec(fixed, prec + 1, n),
        false => as_type(&ty, fixed, n),
    };
    (format!("{} {sign} {fixed}", as_type(&ty, number, n)), prec)
}

/* Inside the marker of an unchecked operator an operand that is unchecked too needs no
marker of its own. One that is checked has to say so, or it would read as unchecked. */
fn fmt_bare(e: ExprId, outer: u8, n: &Names) -> String {
    // A value that goes by a name is printed by it, whatever it was worked out from.
    let named = n.aliases.contains_key(&e)
        || n.stale.borrow().contains_key(&e)
        || n.forwarded.borrow().contains_key(&e)
        || n.temp_of.borrow().contains_key(&e);
    if named || !n.unchecked(e) {
        return fmt_number(e, outer, n);
    }
    if let Some((s, p)) = n.bare.borrow().get(&e) {
        return paren(s.clone(), *p, outer);
    }
    let Node::Op(o, v) = expr::node(e) else {
        return fmt_prec(e, outer, n);
    };
    let operand = |x: ExprId, prec: u8| match expr::node(x) {
        Node::Op(op::ADD | op::SUB | op::MUL | op::DIV | op::SDIV | op::MOD | op::SMOD, _)
            if n.arithmetic(x) == Some(Arithmetic::Tested)
                && n.temp_of.borrow().get(&x).is_none() =>
        {
            format!("checked({})", fmt_expr(x, n))
        }
        _ => fmt_bare(x, prec, n),
    };
    let (sign, p) = match o {
        op::ADD => ("+", P_ADD),
        op::SUB => ("-", P_ADD),
        op::MUL => ("*", P_MUL),
        op::DIV => ("/", P_MUL),
        op::MOD => ("%", P_MUL),
        _ => {
            let (s, p) = fmt_op(o, &v, n);
            return paren(s, p, outer);
        }
    };
    let s = format!("{} {sign} {}", operand(v[0], p), operand(v[1], p + 1));
    n.bare.borrow_mut().insert(e, (s.clone(), p));
    paren(s, p, outer)
}

fn fmt_op(o: u8, v: &[ExprId], n: &Names) -> (String, u8) {
    /* Framed code divides as the machine does, where a division by nothing gives
    nothing. A file's own division fails there, so the machine's is asked for by name
    unless the divisor is a number that is not zero. */
    let by_number = v
        .get(1)
        .and_then(|d| expr::as_const(*d))
        .is_some_and(|c| !c.is_zero());
    let machine = match o {
        op::DIV => Some("_div"),
        op::MOD => Some("_mod"),
        op::SDIV => Some("_sdiv"),
        op::SMOD => Some("_smod"),
        _ => None,
    };
    if let Some(name) = machine.filter(|_| n.memory == Memory::Framed && v.len() == 2 && !by_number)
    {
        let divided = format!("{name}({}, {})", as_word(v[0], n), as_word(v[1], n));
        return (divided, P_PRIMARY);
    }
    match (o, v.len()) {
        (op::ISZERO, 1) => {
            let a = v[0];
            if let Node::Op(io, iv) = expr::node(a) {
                match io {
                    op::EQ => {
                        if let Some((b, truth)) = bool_against_const(iv[0], iv[1], n) {
                            return if truth {
                                (format!("!{}", fmt_prec(b, P_UNARY, n)), P_UNARY)
                            } else {
                                (fmt_prec(b, P_PRIMARY, n), P_PRIMARY)
                            };
                        }
                        return (
                            format!(
                                "{} != {}",
                                fmt_eq_lhs(iv[0], iv[1], n),
                                fmt_eq_rhs(iv[0], iv[1], P_EQ + 1, n)
                            ),
                            P_EQ,
                        );
                    }
                    op::LT => {
                        return (
                            format!(
                                "{} >= {}",
                                fmt_ordered(iv[0], iv[1], n),
                                fmt_ordered(iv[1], iv[0], n)
                            ),
                            P_CMP,
                        )
                    }
                    op::GT => {
                        return (
                            format!(
                                "{} <= {}",
                                fmt_ordered(iv[0], iv[1], n),
                                fmt_ordered(iv[1], iv[0], n)
                            ),
                            P_CMP,
                        )
                    }
                    op::SLT | op::SGT if size_compare(io, iv[0], iv[1], n).is_some() => {
                        let Some(s) = size_compare(io, iv[0], iv[1], n) else {
                            unreachable!("guard checked size_compare")
                        };
                        return (
                            s.replacen(
                                if io == op::SLT { " < " } else { " > " },
                                if io == op::SLT { " >= " } else { " <= " },
                                1,
                            ),
                            P_CMP,
                        );
                    }
                    op::SLT => {
                        return (
                            format!("{} >= {}", fmt_signed(iv[0], n), fmt_signed(iv[1], n)),
                            P_CMP,
                        )
                    }
                    op::SGT => {
                        return (
                            format!("{} <= {}", fmt_signed(iv[0], n), fmt_signed(iv[1], n)),
                            P_CMP,
                        )
                    }
                    _ => {}
                }
            }
            if let Node::Op(op::ISZERO, iv) = expr::node(a) {
                if !is_bool(iv[0], n) {
                    let zero = zero_of(iv[0], n);
                    return (format!("{} != {zero}", fmt_prec(iv[0], P_EQ + 1, n)), P_EQ);
                }
                return (fmt_prec(iv[0], P_PRIMARY, n), P_PRIMARY);
            }
            if is_bool(a, n) {
                (format!("!{}", fmt_prec(a, P_UNARY, n)), P_UNARY)
            } else {
                let zero = zero_of(a, n);
                (format!("{} == {zero}", fmt_prec(a, P_EQ + 1, n)), P_EQ)
            }
        }
        (op::NOT, 1) => (format!("~{}", fmt_number(v[0], P_UNARY, n)), P_UNARY),
        (op::CLZ, 1) => (format!("clz({})", fmt_expr(v[0], n)), P_PRIMARY),
        (op::BALANCE, 1 | 2) => (
            format!("{}.balance", fmt_prec(v[0], P_PRIMARY, n)),
            P_PRIMARY,
        ),
        (op::EXTCODESIZE, 1 | 2) => (
            format!("{}.code.length", fmt_prec(v[0], P_PRIMARY, n)),
            P_PRIMARY,
        ),
        (op::EXTCODEHASH, 1 | 2) => (
            format!("{}.codehash", fmt_prec(v[0], P_PRIMARY, n)),
            P_PRIMARY,
        ),
        (op::BLOCKHASH, 1) => (format!("blockhash({})", fmt_expr(v[0], n)), P_PRIMARY),
        // What one of Tron's two withdrawals gave back, under the number of its call.
        (op::WITHDRAWREWARD | op::WITHDRAWEXPIREUNFREEZE, 1) => match expr::node(v[0]) {
            Node::CallResult(seq) => (format!("withdrawn_{}", n.seq(seq)), P_PRIMARY),
            _ => (fmt_prec(v[0], P_PRIMARY, n), P_PRIMARY),
        },
        (op::ISCONTRACT, 1 | 2) => (
            format!("{}.isContract", fmt_prec(v[0], P_PRIMARY, n)),
            P_PRIMARY,
        ),
        (op::TOKENBALANCE, 2 | 3) => (
            format!(
                "{}.tokenBalance({})",
                fmt_prec(v[0], P_PRIMARY, n),
                fmt_expr(v[1], n)
            ),
            P_PRIMARY,
        ),
        (op::FREEZEEXPIRETIME, 2 | 3) => (
            format!(
                "{}.freezeExpireTime({})",
                fmt_prec(v[0], P_PRIMARY, n),
                fmt_expr(v[1], n)
            ),
            P_PRIMARY,
        ),
        (op::BLOBHASH, 1) => (format!("blobhash({})", fmt_expr(v[0], n)), P_PRIMARY),
        (op::ADD, 2) => (
            format!(
                "{} + {}",
                fmt_number(v[0], P_ADD, n),
                fmt_number(v[1], P_ADD + 1, n)
            ),
            P_ADD,
        ),
        (op::SUB, 2) => (
            format!(
                "{} - {}",
                fmt_number(v[0], P_ADD, n),
                fmt_number(v[1], P_ADD + 1, n)
            ),
            P_ADD,
        ),
        (op::MUL, 2) => (
            format!(
                "{} * {}",
                fmt_number(v[0], P_MUL, n),
                fmt_number(v[1], P_MUL + 1, n)
            ),
            P_MUL,
        ),
        (op::DIV, 2) => (
            format!(
                "{} / {}",
                fmt_number(v[0], P_MUL, n),
                fmt_number(v[1], P_MUL + 1, n)
            ),
            P_MUL,
        ),
        (op::MOD, 2) => (
            format!(
                "{} % {}",
                fmt_number(v[0], P_MUL, n),
                fmt_number(v[1], P_MUL + 1, n)
            ),
            P_MUL,
        ),
        (op::SDIV, 2) => (
            format!("{} / {}", fmt_signed(v[0], n), fmt_signed(v[1], n)),
            P_MUL,
        ),
        (op::SMOD, 2) => (
            format!("{} % {}", fmt_signed(v[0], n), fmt_signed(v[1], n)),
            P_MUL,
        ),
        (op::EXP, 2) => (
            format!(
                "{} ** {}",
                fmt_number(v[0], P_EXP + 1, n),
                fmt_number(v[1], P_EXP, n)
            ),
            P_EXP,
        ),
        (op::LT, 2) => (
            format!(
                "{} < {}",
                fmt_ordered(v[0], v[1], n),
                fmt_ordered(v[1], v[0], n)
            ),
            P_CMP,
        ),
        (op::GT, 2) => (
            format!(
                "{} > {}",
                fmt_ordered(v[0], v[1], n),
                fmt_ordered(v[1], v[0], n)
            ),
            P_CMP,
        ),
        (op::SLT, 2) | (op::SGT, 2) => match size_compare(o, v[0], v[1], n) {
            Some(s) => (s, P_CMP),
            None if o == op::SLT => (
                format!("{} < {}", fmt_signed(v[0], n), fmt_signed(v[1], n)),
                P_CMP,
            ),
            None => (
                format!("{} > {}", fmt_signed(v[0], n), fmt_signed(v[1], n)),
                P_CMP,
            ),
        },
        (op::EQ, 2) => {
            if let Some((b, truth)) = bool_against_const(v[0], v[1], n) {
                return if truth {
                    (fmt_prec(b, P_PRIMARY, n), P_PRIMARY)
                } else {
                    (format!("!{}", fmt_prec(b, P_UNARY, n)), P_UNARY)
                };
            }
            (
                format!(
                    "{} == {}",
                    fmt_eq_lhs(v[0], v[1], n),
                    fmt_eq_rhs(v[0], v[1], P_EQ + 1, n)
                ),
                P_EQ,
            )
        }
        (op::AND, 2) if logical(v, n) => (
            format!(
                "{} && {}",
                fmt_prec(v[0], P_LAND, n),
                fmt_prec(v[1], P_LAND + 1, n)
            ),
            P_LAND,
        ),
        (op::OR, 2) if logical(v, n) => (
            format!(
                "{} || {}",
                fmt_prec(v[0], P_LOR, n),
                fmt_prec(v[1], P_LOR + 1, n)
            ),
            P_LOR,
        ),
        (op::AND, 2) => {
            if let Some(shown) = selector_shown(expr::intern(Node::Op(op::AND, v.to_vec()))) {
                return (shown.into(), P_PRIMARY);
            }
            if let Some(m) = expr::as_const(v[1]) {
                if m.is_low_mask() {
                    let bits = m.bits();
                    if bits == 160 && is_address(v[0], n) {
                        return (fmt_prec(v[0], P_PRIMARY, n), P_PRIMARY);
                    }
                    if bits == 160 {
                        return (
                            format!("address(uint160({}))", fmt_unsigned(v[0], n)),
                            P_PRIMARY,
                        );
                    }
                    if bits % 8 == 0 && bits < 256 {
                        return (
                            format!("uint{}({})", bits, fmt_unsigned(v[0], n)),
                            P_PRIMARY,
                        );
                    }
                }
            }
            (
                format!(
                    "{} & {}",
                    fmt_number(v[0], P_AND, n),
                    fmt_number(v[1], P_AND + 1, n)
                ),
                P_AND,
            )
        }
        (op::OR, 2) => (
            format!(
                "{} | {}",
                fmt_number(v[0], P_OR, n),
                fmt_number(v[1], P_OR + 1, n)
            ),
            P_OR,
        ),
        (op::XOR, 2) => (
            format!(
                "{} ^ {}",
                fmt_number(v[0], P_XOR, n),
                fmt_number(v[1], P_XOR + 1, n)
            ),
            P_XOR,
        ),
        // A shift in a type narrower than a word would drop what it moves past the type.
        (op::SHL, 2) => (
            format!(
                "{} << {}",
                fmt_number(v[1], P_SHIFT, n),
                fmt_number(v[0], P_SHIFT + 1, n)
            ),
            P_SHIFT,
        ),
        (op::SHR, 2) => {
            if let Some(shown) = selector_shown(expr::intern(Node::Op(op::SHR, v.to_vec()))) {
                return (shown.into(), P_PRIMARY);
            }
            // A signed value shifted as it stands would keep its sign.
            (
                format!(
                    "{} >> {}",
                    fmt_number(v[1], P_SHIFT, n),
                    fmt_number(v[0], P_SHIFT + 1, n)
                ),
                P_SHIFT,
            )
        }
        (op::SAR, 2) => (
            format!(
                "{} >> {}",
                fmt_signed(v[1], n),
                fmt_number(v[0], P_SHIFT + 1, n)
            ),
            P_SHIFT,
        ),
        (op::BYTE, 2) => (
            format!(
                "_byte({}, {})",
                fmt_number(v[0], 0, n),
                fmt_number(v[1], 0, n)
            ),
            P_PRIMARY,
        ),
        (op::SIGNEXTEND, 2) => {
            if let Some(k) = expr::as_const(v[0]) {
                if k < U256::from_u64(31) {
                    // A word is made signed at its own width before it is cut.
                    let bits = 8 * (k.low_u64() + 1);
                    let cut = match shown_as(v[1], n) {
                        TextType::Signed(_) => {
                            let text = fmt_expr(v[1], n);
                            match held_as_word(v[1], n) {
                                true => format!("int{bits}(int256({text}))"),
                                false => format!("int{bits}({text})"),
                            }
                        }
                        _ => format!("int{bits}(int256({}))", fmt_number(v[1], 0, n)),
                    };
                    return (cut, P_PRIMARY);
                }
            }
            (
                format!("signextend({}, {})", fmt_expr(v[0], n), fmt_expr(v[1], n)),
                P_PRIMARY,
            )
        }
        (op::ADDMOD, 3) => (
            format!(
                "addmod({}, {}, {})",
                fmt_expr(v[0], n),
                fmt_expr(v[1], n),
                fmt_expr(v[2], n)
            ),
            P_PRIMARY,
        ),
        (op::MULMOD, 3) => (
            format!(
                "mulmod({}, {}, {})",
                fmt_expr(v[0], n),
                fmt_expr(v[1], n),
                fmt_expr(v[2], n)
            ),
            P_PRIMARY,
        ),
        _ => {
            let args: Vec<String> = v.iter().map(|x| fmt_expr(*x, n)).collect();
            (
                format!("{}({})", op::name(o).to_lowercase(), args.join(", ")),
                P_PRIMARY,
            )
        }
    }
}

fn bool_against_const(a: ExprId, b: ExprId, n: &Names) -> Option<(ExprId, bool)> {
    for (x, c) in [(a, b), (b, a)] {
        if let Some(k) = expr::as_const(c) {
            if is_bool(x, n) && !expr::is_const(x) {
                if k == U256::ONE {
                    return Some((x, true));
                }
                if k.is_zero() {
                    return Some((x, false));
                }
            }
        }
    }
    None
}

fn low_160_of(lhs: ExprId, rhs: ExprId) -> bool {
    let mask = Some(expr::mask_bits(160));
    matches!(expr::node(lhs), Node::Op(op::AND, v) if v[0] == rhs && expr::as_const(v[1]) == mask)
}

/* A word compared with its own low 160 bits is a test of its range. Cast to an address on
both sides it would hold for every word. */
fn fmt_eq_lhs(lhs: ExprId, rhs: ExprId, n: &Names) -> String {
    // Held against a selector the code is written with, the four bytes stay four bytes
    // and the other side is written as four.
    if is_selector_expr(lhs) && expr::is_const(rhs) {
        return "msg.sig".to_string();
    }
    // A flag held against a number is held against it as the number it is.
    let mixed = is_bool(lhs, n) != is_bool(rhs, n) || low_160_of(rhs, lhs);
    match low_160_of(lhs, rhs) {
        true => format!("uint256(uint160({}))", fmt_expr(rhs, n)),
        false if mixed || unlike(lhs, rhs, n) => fmt_number(lhs, P_EQ + 1, n),
        false => fmt_prec(lhs, P_EQ + 1, n),
    }
}

// Two values a compiler will not hold against each other as they stand: a signed one or
// a run of bytes against anything that is not the same.
fn unlike(a: ExprId, b: ExprId, n: &Names) -> bool {
    let typed = |s: TextType| matches!(s, TextType::Signed(_) | TextType::Bytes(_));
    let (a, b) = (shown_as(a, n), shown_as(b, n));
    a != b && (typed(a) || typed(b))
}

fn fmt_eq_rhs(lhs: ExprId, rhs: ExprId, prec: u8, n: &Names) -> String {
    // A compiler takes the test either way round, and the cast has to stay on the cut.
    if low_160_of(rhs, lhs) {
        return format!("uint256(uint160({}))", fmt_expr(lhs, n));
    }
    if is_selector_expr(lhs) {
        if let Some(c) = expr::as_const(rhs) {
            // Masked where the call data holds it, a selector is the constant's high four bytes.
            let c = if selector_in_place(lhs) { c >> 224 } else { c };
            let sel = c.low_u64() as u32;
            let s = c.to_hex_padded(4).to_string();
            return match sigs::function(sel) {
                Some(sig) => format!("{} /* {} */", s, sig),
                None => s,
            };
        }
    }
    if is_address(lhs, n) && !is_address(rhs, n) && !low_160_of(lhs, rhs) {
        return as_address(rhs, n);
    }
    if unlike(lhs, rhs, n) || is_bool(lhs, n) != is_bool(rhs, n) {
        return fmt_number(rhs, prec, n);
    }
    fmt_prec(rhs, prec, n)
}

pub fn leading_selector(word0: ExprId, len: Option<usize>) -> Option<u32> {
    let first_bytes = len.map(|l| l.min(32)).unwrap_or(32) as u32;
    if first_bytes < 4 {
        return None;
    }
    let from_const = |c: U256| -> Option<u32> {
        let sel = (c >> (8 * (first_bytes - 4))).low_u64() as u32;
        if sel == 0 {
            None
        } else {
            Some(sel)
        }
    };
    if let Some(c) = expr::as_const(word0) {
        return from_const(c);
    }
    if first_bytes == 32 {
        if let Node::Op(op::OR, v) = expr::node(word0) {
            for (x, y) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some(c) = expr::as_const(x) {
                    if (c & expr::mask_bits(224)).is_zero() && expr::value_bits(y) <= 224 {
                        return from_const(c);
                    }
                }
            }
        }
    }
    None
}

pub fn fmt_payload(words: &[ExprId], len: Option<U256>, n: &Names, kind: PayloadKind) -> String {
    if words.is_empty() {
        return String::new();
    }
    let lenu = len.and_then(|l| l.as_usize());
    if let Some(sel) = leading_selector(words[0], lenu) {
        let top4_only = lenu.map_or(
            expr::as_const(words[0]).is_none_or(|c| (c & expr::mask_bits(224)).is_zero()),
            |l| l >= 4 && (l - 4) % 32 == 0,
        );
        if kind == PayloadKind::Revert && top4_only {
            if sel == SEL_ERROR {
                if let Some(s) = decode_string_payload(words, lenu) {
                    return format!("\"{}\"", s);
                }
            }
            if sel == SEL_PANIC && words.len() >= 2 {
                if let Some(code) = expr::as_const(shifted_word_len(words, 0, lenu)) {
                    return format!("Panic({})", panic_name(code.low_u64()));
                }
            }
            let nargs = lenu
                .map(|l| l.saturating_sub(4) / 32)
                .unwrap_or(words.len().saturating_sub(1));
            let word = |i: usize| shifted_word_len(words, i, lenu);
            let known = sigs::error(sel).filter(|sig| sigs::params_of(sig).len() == nargs);
            if let Some(sig) = known {
                sigs::failure_printed(&sig);
                let types = sigs::params_of(&sig);
                let typed = |i: usize| match types.get(i) {
                    Some(ty) => as_type(ty, word(i), n),
                    None => fmt_expr(word(i), n),
                };
                let args: Vec<String> = (0..nargs).map(typed).collect();
                return format!("{}({})", sigs::name_of(&sig), args.join(", "));
            }
            let args: Vec<String> = (0..nargs).map(|i| as_word(word(i), n)).collect();
            return format!("CustomError_{:08x}({})", sel, args.join(", "));
        }
    }
    if kind == PayloadKind::Return
        && words.len() >= 3
        && expr::as_const(words[0]) == Some(U256::from_u64(32))
    {
        if let Some(len) = expr::as_const(words[1]).and_then(|l| l.as_usize()) {
            if len > 0
                && len <= 32 * (words.len() - 2)
                && lenu.is_none_or(|l| l == 64 + len.div_ceil(32) * 32)
            {
                let mut bytes = Vec::new();
                for w in &words[2..] {
                    match expr::as_const(*w) {
                        Some(c) => bytes.extend_from_slice(&c.to_be_bytes()),
                        None => {
                            bytes.clear();
                            break;
                        }
                    }
                }
                if bytes.len() >= len {
                    bytes.truncate(len);
                    if bytes.iter().all(|b| (0x20..0x7f).contains(b)) {
                        return format!("\"{}\"", escape(&String::from_utf8_lossy(&bytes)));
                    }
                }
            }
        }
    }
    let parts: Vec<String> = words.iter().map(|w| fmt_expr(*w, n)).collect();
    parts.join(", ")
}

pub fn shifted_word_len(words: &[ExprId], i: usize, len: Option<usize>) -> ExprId {
    let align = |j: usize| -> ExprId {
        let w = words
            .get(j)
            .copied()
            .unwrap_or_else(|| expr::konst(U256::ZERO));
        match len {
            Some(l) if j == words.len() - 1 && l % 32 != 0 => {
                expr::op2(op::SHL, expr::konst_u64(8 * (32 - (l % 32)) as u64), w)
            }
            _ => w,
        }
    };
    let hi = align(i);
    let lo = align(i + 1);
    expr::op2(
        op::OR,
        expr::op2(op::SHL, expr::konst_u64(32), hi),
        expr::op2(op::SHR, expr::konst_u64(224), lo),
    )
}

const PANICS: [(u64, &str); 10] = [
    (0x00, "generic"),
    (0x01, "assert failed"),
    (0x11, "arithmetic overflow"),
    (0x12, "division by zero"),
    (0x21, "invalid enum value"),
    (0x22, "invalid storage byte array"),
    (0x31, "pop on empty array"),
    (0x32, "array index out of bounds"),
    (0x41, "memory allocation too large"),
    (0x51, "uninitialized function pointer"),
];

fn panic_name(code: u64) -> String {
    let known = PANICS.iter().find(|(c, _)| *c == code);
    known.map_or_else(|| format!("{code:#x}"), |(_, name)| name.to_string())
}

/* A compiler takes a text reason in a require and nothing else. Every other failure is
written as the statement that makes it. */
pub fn failure(reason: &str) -> String {
    if reason.starts_with('"') {
        return format!("revert({reason});");
    }
    let Some((name, rest)) = reason.split_once('(') else {
        let word = reason.strip_prefix("0x").filter(|w| w.len() <= 8);
        return match word.and_then(|w| u32::from_str_radix(w, 16).ok()) {
            Some(selector) => format!("_fail(abi.encodeWithSelector(bytes4({selector:#010x})));"),
            None => format!("revert({reason});"),
        };
    };
    let given = rest.strip_suffix(')').unwrap_or(rest);
    if name == "Panic" {
        let named = PANICS.iter().find(|(_, n)| *n == given).map(|(c, _)| *c);
        let code = named.or_else(|| u64::from_str_radix(given.trim_start_matches("0x"), 16).ok());
        return format!("_panic({:#04x});", code.unwrap_or(0));
    }
    match name.strip_prefix("CustomError_") {
        Some(selector) if given.is_empty() => {
            format!("_fail(abi.encodeWithSelector(bytes4(0x{selector})));")
        }
        Some(selector) => {
            format!("_fail(abi.encodeWithSelector(bytes4(0x{selector}), {given}));")
        }
        None => format!("revert {reason};"),
    }
}

fn known_bits(e: ExprId, asked: U256) -> Option<U256> {
    if let Some(word) = expr::as_const(e) {
        return Some(word & asked);
    }
    if (expr::may_bits(e) & asked).is_zero() {
        return Some(U256::ZERO);
    }
    let by = |amount: ExprId| expr::as_const(amount).and_then(|k| k.as_usize());
    match expr::node(e) {
        Node::Op(op::OR, v) => {
            let mut parts = v.iter().map(|x| known_bits(*x, asked));
            parts.try_fold(U256::ZERO, |all, part| Some(all | part?))
        }
        Node::Op(op::SHL, v) => {
            let k = by(v[0]).filter(|k| *k < 256)? as u32;
            Some(known_bits(v[1], asked >> k)? << k)
        }
        Node::Op(op::SHR, v) => {
            let k = by(v[0]).filter(|k| *k < 256)? as u32;
            Some(known_bits(v[1], asked << k)? >> k)
        }
        _ => None,
    }
}

pub fn decode_string_payload(words: &[ExprId], payload_len: Option<usize>) -> Option<String> {
    let offset = expr::as_const(shifted_word_len(words, 0, payload_len))?;
    if offset != U256::from_u64(0x20) {
        return None;
    }
    let len = expr::as_const(shifted_word_len(words, 1, payload_len))?.as_usize()?;
    if len > 1024 {
        return None;
    }
    let mut bytes = Vec::new();
    let mut i = 2;
    while bytes.len() < len {
        // The text can end inside a word whose other bytes are whatever memory held.
        let left = (len - bytes.len()).min(32) as u32;
        let asked = !expr::mask_bits(8 * (32 - left));
        let w = known_bits(shifted_word_len(words, i, payload_len), asked)?;
        bytes.extend_from_slice(&w.to_be_bytes());
        i += 1;
        if i > words.len() + 1 {
            break;
        }
    }
    bytes.truncate(len);
    Some(escape(&String::from_utf8_lossy(&bytes)))
}

pub fn decode_plain_string(words: &[ExprId]) -> Option<String> {
    let len = expr::as_const(*words.first()?)?.as_usize()?;
    if len == 0 || len > 1024 || words.len() < 2 {
        return None;
    }
    let mut bytes = Vec::new();
    for w in &words[1..] {
        bytes.extend_from_slice(&expr::as_const(*w)?.to_be_bytes());
        if bytes.len() >= len {
            break;
        }
    }
    if bytes.len() < len {
        return None;
    }
    bytes.truncate(len);
    if !bytes
        .iter()
        .all(|b| *b >= 0x20 && *b < 0x7f || *b == b'\n' || *b == b'\t')
    {
        return None;
    }
    Some(escape(&String::from_utf8_lossy(&bytes)))
}

// The bytes of a literal the code keeps in itself say more than where it keeps them.
fn code_text(kind: u8, src: ExprId, len: ExprId, n: &Names) -> Option<String> {
    let at = expr::as_const(src)?.as_usize()?;
    let len = expr::as_const(len)?.as_usize()?;
    let bytes = n.code.get(at..at.checked_add(len)?)?;
    let text = |b: &u8| *b >= 0x20 && *b < 0x7f || *b == b'\n' || *b == b'\t';
    (kind == op::CODECOPY && len >= 4 && bytes.iter().all(text))
        .then(|| escape(&String::from_utf8_lossy(bytes)))
}

pub fn escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            // The report puts expressions in code spans. A backtick from the bytecode would
            // close one and let the rest of the string through as markup.
            '`' => out.push_str("\\x60"),
            c if (c as u32) < 0x20 || c == '\u{fffd}' => {
                out.push_str(&format!("\\x{:02x}", c as u32 & 0xff))
            }
            c => out.push(c),
        }
    }
    out
}

pub fn fmt_call_output(off: ExprId, len: ExprId, n: &Names) -> String {
    let (at, len) = (fmt_mem_off(off, n), fmt_prec(len, P_CMP + 1, n));
    format!("_copy_returned({at}, 0x0, _returndatasize() < {len} ? _returndatasize() : {len});")
}

pub fn fmt_call_input(
    words: &[ExprId],
    in_len: Option<U256>,
    n: &Names,
) -> (Option<String>, Vec<String>) {
    if words.is_empty() {
        return (None, vec![]);
    }
    let in_len = in_len.and_then(|l| l.as_usize());
    if let Some(sel) = leading_selector(words[0], in_len) {
        let looks_like_selector = in_len.map_or(
            expr::as_const(words[0]).is_none_or(|c| (c & expr::mask_bits(224)).is_zero()),
            |l| l >= 4 && (l - 4) % 32 == 0,
        );
        if looks_like_selector {
            let nargs = in_len
                .map(|l| l.saturating_sub(4) / 32)
                .unwrap_or(words.len().saturating_sub(1));
            let args: Vec<String> = (0..nargs.min(words.len()))
                .map(|i| fmt_expr(shifted_word_len(words, i, in_len), n))
                .collect();
            let name = match sigs::function(sel) {
                Some(sig) => sigs::name_of(&sig).to_string(),
                None => format!("func_{:08x}", sel),
            };
            return (Some(name), args);
        }
    }
    (None, words.iter().map(|w| fmt_expr(*w, n)).collect())
}

/* Call data that is not a selector and whole words has no abi.encode form of its true
length. It is printed as packed bytes, each piece with its width. */
// Packed, a value cast to a narrower type reads as fewer bytes than the word that is hashed.
fn fmt_whole_word(e: ExprId, n: &Names) -> String {
    let text = fmt_expr(e, n);
    let cast = text.split_once('(').map_or("", |(cast, _)| cast);
    let width = cast.trim_start_matches(|c: char| c.is_ascii_alphabetic());
    let named = matches!(text.as_str(), "msg.sender" | "tx.origin" | "block.coinbase")
        || n.narrow.contains(&text);
    let narrow = named
        || match cast.strip_suffix(width) {
            Some("uint" | "int") => width != "256" && !width.is_empty(),
            Some("bytes") => width != "32" && !width.is_empty(),
            Some("address" | "bool") => width.is_empty(),
            _ => false,
        };
    // The compiler packs a bare literal into the fewest bytes that hold it.
    match narrow || expr::as_const(e).is_some() {
        true => format!("uint256({text})"),
        false => text,
    }
}

fn fmt_piece((e, width): &(ExprId, u8), n: &Names) -> String {
    let bits = 8 * u32::from(*width);
    match (expr::as_const(*e), expr::node(*e)) {
        _ if *width == 32 => fmt_expr(*e, n),
        (Some(c), _) => format!("bytes{width}({})", c.to_hex_padded(usize::from(*width))),
        (None, Node::Op(op::SHR, v)) if expr::as_const(v[0]) == Some(U256::from(256 - bits)) => {
            format!("bytes{width}({})", fmt_expr(v[1], n))
        }
        // Packed, an address is its twenty bytes.
        (None, Node::Env(op::CALLER | op::ADDRESS | op::ORIGIN | op::COINBASE, _))
            if *width == 20 =>
        {
            fmt_expr(*e, n)
        }
        _ => match fmt_expr(*e, n) {
            cast if cast.starts_with(&format!("uint{bits}(")) => {
                format!("bytes{width}({cast})")
            }
            value => format!("bytes{width}(uint{bits}({value}))"),
        },
    }
}

fn fmt_call_pieces(
    pieces: &[(ExprId, u8)],
    n: &Names,
) -> (Option<String>, Vec<String>, &'static str) {
    let usual = pieces[0].1 == 4 && pieces[1..].iter().all(|(_, width)| *width == 32);
    // Packed, a whole word cast to a narrower type would read as fewer bytes than are sent.
    let piece = |p: &(ExprId, u8)| match (usual, p.1) {
        (false, 32) => fmt_whole_word(p.0, n),
        _ => fmt_piece(p, n),
    };
    let encoder = match usual && pieces.len() > 1 {
        true => "abi.encodeWithSelector",
        false => "abi.encodePacked",
    };
    match expr::as_const(pieces[0].0).filter(|_| usual) {
        Some(sel) => {
            let sel = sel.low_u64() as u32;
            let name = match sigs::function(sel) {
                Some(sig) => sigs::name_of(&sig).to_string(),
                None => format!("func_{sel:08x}"),
            };
            let args = pieces[1..].iter().map(|(e, _)| fmt_expr(*e, n)).collect();
            (Some(name), args, encoder)
        }
        None => (None, pieces.iter().map(piece).collect(), encoder),
    }
}

/* A call can be made by the name of its function where every argument is a value of the
type the signature names. A value that may be wider than its type is left as the word it
is, since a call by name would cut it. */
fn typed_arg(ty: &str, e: ExprId, n: &Names) -> Option<String> {
    let fits = |e: ExprId, bits: u32| expr::as_const(e).is_some_and(|c| c.bits() <= bits);
    match ty {
        "address" if is_address(e, n) || fits(e, 160) => Some(as_address(e, n)),
        "bool" if is_bool(e, n) || fits(e, 1) => Some(as_type("bool", e, n)),
        "uint256" => Some(as_word(e, n)),
        "int256" if !fits(e, 256) || fits(e, 255) => Some(format!("int256({})", as_word(e, n))),
        "bytes32" => match expr::as_const(e) {
            Some(c) => Some(format!("bytes32({})", c.to_hex_padded(32))),
            None if is_bool(e, n) => None,
            None => Some(format!("bytes32({})", as_word(e, n))),
        },
        // A narrow number is passed where the code already holds it cut to that width.
        narrow if narrow.starts_with("uint") => {
            let text = fmt_expr(e, n);
            let cast = text
                .strip_prefix(narrow)
                .and_then(|rest| rest.strip_prefix('('));
            let whole =
                cast.is_some_and(|inner| solidity::close_of(inner) == Some(inner.len() - 1));
            let bits = width_of(narrow).filter(|b| b % 8 == 0 && (8..256).contains(b))?;
            (whole || fits(e, bits)).then_some(text)
        }
        _ => None,
    }
}

fn typed_args(sig: &str, words: &[ExprId], n: &Names) -> Option<Vec<String>> {
    let params = sigs::params_of(sig);
    let typed = |(ty, e): (&String, &ExprId)| typed_arg(ty, *e, n);
    let given: Option<Vec<String>> = params.iter().zip(words).map(typed).collect();
    given.filter(|_| params.len() == words.len())
}

// The same for a call whose data was read back whole, where an argument can be a run
// of bytes as well as a word.
fn typed_values(sig: &str, values: &[crate::lift::Arg], n: &Names) -> Option<Vec<String>> {
    use crate::lift::Arg;
    let params = sigs::params_of(sig);
    let typed = |(ty, value): (&String, &Arg)| match value {
        Arg::Word(e) => typed_arg(ty, *e, n),
        Arg::List(_) => None,
        Arg::Bytes(..) | Arg::Copied { .. } => {
            let text = fmt_call_arg(value, n);
            let literal = text.starts_with('"');
            let bytes = ["hex\"", "abi.encode(", "msg.data[", "_bytes(", "_range("];
            let held = literal || (ty == "bytes" && bytes.iter().any(|b| text.starts_with(b)));
            let named = matches!(ty.as_str(), "bytes" | "string");
            (held && named && !text.contains(":+")).then_some(text)
        }
    };
    let given: Option<Vec<String>> = params.iter().zip(values).map(typed).collect();
    given.filter(|_| params.len() == values.len())
}

/* Tron's instructions that stake, vote and withdraw, in the words Tron's Solidity has
for them. `given` is what the instruction took off the stack, first taken first: the kind
of resource before the amount, and the account last. */
fn fmt_tron_call(
    kind: u8,
    given: Option<&[lift::Arg]>,
    result: ExprId,
    n: &Names,
) -> Option<String> {
    let word = |at: usize| match given?.get(at)? {
        lift::Arg::Word(e) => Some(fmt_expr(*e, n)),
        _ => None,
    };
    let account = |at: usize| match given?.get(at)? {
        lift::Arg::Word(e) => Some(format!("payable({})", as_address(*e, n))),
        _ => None,
    };
    let call = match kind {
        op::FREEZE => format!("{}.freeze({}, {})", account(2)?, word(1)?, word(0)?),
        op::UNFREEZE => format!("{}.unfreeze({})", account(1)?, word(0)?),
        op::VOTEWITNESS => {
            // The accounts voted for and the votes for each, as the places and lengths
            // of the two lists in memory.
            format!(
                "vote({}, {}, {}, {})",
                word(3)?,
                word(2)?,
                word(1)?,
                word(0)?
            )
        }
        op::WITHDRAWREWARD => "withdrawreward()".to_string(),
        op::FREEZEBALANCEV2 => format!("freezebalancev2({}, {})", word(1)?, word(0)?),
        op::UNFREEZEBALANCEV2 => format!("unfreezebalancev2({}, {})", word(1)?, word(0)?),
        op::CANCELALLUNFREEZEV2 => "cancelallunfreezev2()".to_string(),
        op::WITHDRAWEXPIREUNFREEZE => "withdrawexpireunfreeze()".to_string(),
        op::DELEGATERESOURCE => {
            format!(
                "{}.delegateResource({}, {})",
                account(2)?,
                word(1)?,
                word(0)?
            )
        }
        op::UNDELEGATERESOURCE => {
            format!(
                "{}.unDelegateResource({}, {})",
                account(2)?,
                word(1)?,
                word(0)?
            )
        }
        _ => return None,
    };
    let answer = match kind {
        op::WITHDRAWREWARD | op::WITHDRAWEXPIREUNFREEZE => {
            fmt_expr(expr::intern(Node::Op(kind, vec![result])), n)
        }
        _ => fmt_expr(result, n),
    };
    Some(format!("{answer} = {call};"))
}

fn precompile_name(addr: U256) -> Option<&'static str> {
    if !addr.fits_u64() {
        return None;
    }
    // Tron has two of its own where the EVM later put others.
    if let Some(tron) = crate::tron::built_in(addr.low_u64()).filter(|_| op::tron()) {
        return Some(tron);
    }
    Some(match addr.low_u64() {
        1 => "ecrecover",
        2 => "sha256",
        3 => "ripemd160",
        4 => "identity",
        5 => "modexp",
        6 => "bn256Add",
        7 => "bn256ScalarMul",
        8 => "bn256Pairing",
        9 => "blake2f",
        10 => "pointEvaluation",
        _ => return None,
    })
}

#[must_use]
pub fn bytes_value(off: ExprId, len: ExprId) -> Option<ExprId> {
    let Node::MLoad(pointer, _) = expr::node(len) else {
        return None;
    };
    (expr::add_const(pointer, U256::from_u64(32)) == off).then_some(pointer)
}

fn fmt_call_arg(arg: &crate::lift::Arg, n: &Names) -> String {
    use crate::lift::Arg;
    match arg {
        Arg::Word(e) => fmt_expr(*e, n),
        Arg::List(words) => {
            let items: Vec<String> = words.iter().map(|w| fmt_expr(*w, n)).collect();
            format!("[{}]", items.join(", "))
        }
        Arg::Bytes(len, words) => {
            let mut sized = vec![expr::konst_u64(*len)];
            sized.extend(words);
            let fixed: Option<Vec<U256>> = words.iter().map(|w| expr::as_const(*w)).collect();
            match (decode_plain_string(&sized), fixed) {
                (Some(text), _) => format!("\"{text}\""),
                (None, Some(consts)) => {
                    let bytes: Vec<u8> = consts.iter().flat_map(|c| c.to_be_bytes()).collect();
                    let digits: Vec<String> = bytes[..(*len as usize).min(bytes.len())]
                        .iter()
                        .map(|b| format!("{b:02x}"))
                        .collect();
                    format!("hex\"{}\"", digits.concat())
                }
                (None, None) if *len == 32 * words.len() as u64 => {
                    let items: Vec<String> = words.iter().map(|w| fmt_expr(*w, n)).collect();
                    format!("abi.encode({})", items.join(", "))
                }
                (None, None) => {
                    let items: Vec<String> = words.iter().map(|w| fmt_expr(*w, n)).collect();
                    format!("bytes{}(abi.encodePacked({}))", len, items.join(", "))
                }
            }
        }
        Arg::Copied { kind, src, len } => match *kind {
            op::MCOPY => fmt_bytes_range(*src, *len, n),
            _ => match code_text(*kind, *src, *len, n) {
                Some(text) => format!("\"{text}\""),
                // A stretch of the call data is a value a compiler knows, written from
                // its first byte to the one after its last.
                None if *kind == op::CALLDATACOPY => {
                    let from = fmt_expr(*src, n);
                    format!("msg.data[{from}:{from} + {}]", fmt_prec(*len, P_ADD + 1, n))
                }
                None => format!(
                    "{}[{}:+{}]",
                    copy_source(*kind),
                    fmt_expr(*src, n),
                    fmt_expr(*len, n)
                ),
            },
        },
    }
}

/* The first arguments of a call read off the words at the start of its data. An argument
made from a word of the data that no write is known for says nothing, so the list stops
before it. */
fn fmt_call_head(head: &[ExprId], in_off: ExprId, n: &Names) -> (Option<String>, Vec<String>) {
    let Some((sel, args)) = call_head(head, in_off) else {
        return (None, vec![]);
    };
    let name = match sigs::function(sel) {
        Some(sig) => sigs::name_of(&sig).to_string(),
        None => format!("func_{sel:08x}"),
    };
    (
        Some(name),
        args.into_iter().map(|arg| fmt_expr(arg, n)).collect(),
    )
}

// Without a selector the call prints as the memory it reads, so none of its head is given.
#[must_use]
pub fn call_head(head: &[ExprId], in_off: ExprId) -> Option<(u32, Vec<ExprId>)> {
    let sel = head.first().and_then(|w| leading_selector(*w, None))?;
    let (base, start) = expr::split_offset(in_off);
    let unwritten = |x: &Node| match x {
        Node::MLoad(at, _) => {
            let (b, o) = expr::split_offset(*at);
            b == base && o >= start
        }
        _ => false,
    };
    let args = (0..head.len().saturating_sub(1))
        .map(|i| shifted_word_len(head, i, None))
        .take_while(|arg| !expr::contains(*arg, &unwritten))
        .collect();
    Some((sel, args))
}

/* A compiler gives `send` and `transfer` no gas of their own. The EVM adds 2300 to a call
that carries value, and the compiler adds the same 2300 itself where the value is zero. */
pub fn only_stipend(gas: ExprId) -> bool {
    let stipend = Some(U256::from_u64(2300));
    let scaled = |v: &[ExprId]| v.iter().any(|part| expr::as_const(*part) == stipend);
    expr::as_const(gas) == stipend || matches!(expr::node(gas), Node::Op(op::MUL, v) if scaled(&v))
}

fn forwards_all_gas(gas: ExprId) -> bool {
    let left = |e: ExprId| matches!(expr::node(e), Node::Env(op::GAS, _));
    left(gas) || matches!(expr::node(gas), Node::Op(op::SUB, v) if left(v[0]))
}

/* The gas left is state, so a value read at one point is not the value at a later one.
Passing all gas to a call is the one use that needs no name. */
pub fn name_gas_reads(l: &Lifted, n: &Names) {
    let mut roots: Vec<ExprId> = l.edge_assigns.values().flatten().map(|(_, v)| *v).collect();
    let mut read: HashSet<ExprId> = HashSet::new();
    for nd in &l.nodes {
        for s in &nd.stmts {
            let exprs = crate::lift::stmt_exprs(s);
            match s {
                Stmt::Drop(e) if matches!(expr::node(*e), Node::Env(op::GAS, _)) => {
                    read.insert(*e);
                }
                Stmt::Call { gas, .. } if forwards_all_gas(*gas) => {
                    roots.extend(exprs.into_iter().filter(|e| e != gas))
                }
                _ => roots.extend(exprs),
            }
        }
        roots.extend(crate::lift::term_exprs(&nd.term));
    }
    let mut used: HashSet<ExprId> = HashSet::new();
    while let Some(e) = roots.pop() {
        if used.insert(e) {
            roots.extend(expr::children(e));
        }
    }
    read.retain(|e| used.contains(e));
    *n.gas_named.borrow_mut() = read;
}

/* A copy from where the call data ends reads zeros. Shown as a copy it reads as if it
brought data in, so whole words at fixed places are stated as the zeros they get. */
fn zero_words(kind: u8, dest: ExprId, src: ExprId, len: ExprId) -> Option<Vec<ExprId>> {
    let past_end = matches!(expr::node(src), Node::Env(op::CALLDATASIZE, _));
    let at = expr::as_const(dest).filter(|d| d.fits_u64())?.low_u64();
    let n = expr::as_const(len).filter(|l| l.fits_u64())?.low_u64();
    let whole = n > 0 && n <= 256 && n.is_multiple_of(32);
    (kind == op::CALLDATACOPY && past_end && whole)
        .then(|| (0..n / 32).map(|k| expr::konst_u64(at + 32 * k)).collect())
}

pub fn fmt_stmt(s: &Stmt, n: &Names) -> String {
    match s {
        Stmt::Assign { var, value } => {
            format!("{} = {};", fmt_expr(*var, n), fmt_assigned(*var, *value, n))
        }
        Stmt::MStore {
            off, val, width, ..
        } => {
            n.answers.borrow_mut().remove(off);
            // Memory kept by number is the code's own, and so is where it says free
            // memory starts, which the code may also move back.
            if is_free_pointer(*off) && n.memory == Memory::Numbered {
                return format!("_store(0x40, {});", fmt_number(*val, 0, n));
            }
            // A start worked out from the call alone is no block taken.
            let taken = !expr::holds_no_pointer(*val);
            // Only code that keeps the start of free memory there takes a block by this.
            if is_free_pointer(*off) && n.blocks.is_some() && taken {
                /* A start the blocks do not account for is still where free memory
                starts from here on, and what is taken later lies past it. Left out,
                the next block would be laid over the one this store closes. */
                let placed = taking(*val, n).is_some() || expr::is_const(*val);
                return match placed {
                    true => fmt_taken(*val, n).unwrap_or_default(),
                    false => format!("_take({});", fmt_expr(*val, n)),
                };
            }
            if let Some((number, index)) = held_argument(*off, *val, n) {
                n.taken.borrow_mut().insert(number);
                n.held.borrow_mut().insert(number);
                let name = n.params.get(&index).cloned();
                let name = name.unwrap_or_else(|| format!("arg{index}"));
                return format!("assembly {{ ptr{number} := {name} }}");
            }
            let zeroed = expr::as_const(*val) == Some(U256::ZERO) && !expr::is_const(*off);
            if zeroed && held_copy(*off, n) {
                return String::new();
            }
            let ahead = match scalar_word(*off, n) {
                Some(_) => String::new(),
                None => taken_ahead(*off, n),
            };
            if owned_memory(*off, n) && scalar_word(*off, n).is_none() {
                let store = match width {
                    1 => "_store8",
                    _ => "_store",
                };
                let (at, word) = (fmt_mem_off(*off, n), stored_word(*val, n));
                return format!("{ahead}{store}({at}, {word});");
            }
            if *width == 1 {
                format!("mem8[{}] = {};", fmt_place(*off, n), fmt_expr(*val, n))
            } else if let Some(selector) = stored_selector(*off, *val, n) {
                format!("{} = {selector};", fmt_mem_word(*off, n))
            } else if let Some(name) = scalar_word(*off, n) {
                let value = handed_word(*val, n).unwrap_or_else(|| as_word(*val, n));
                format!("{name} = {value};")
            } else {
                format!("{} = {};", fmt_mem_word(*off, n), fmt_stored_word(*val, n))
            }
        }
        Stmt::SStore {
            key,
            val,
            transient,
            ..
        } => {
            if !n.fields.is_empty() && !*transient {
                if let Some((k, off, bits, value)) = packed_write_shown(*key, *val, n) {
                    if let Some(name) = n.fields.get(&(k, off, bits)) {
                        let shown = match expr::as_const(value) {
                            Some(c) if n.bool_fields.contains(&(k, off, bits)) && c.is_zero() => {
                                "false".to_string()
                            }
                            Some(c)
                                if n.bool_fields.contains(&(k, off, bits)) && c == U256::ONE =>
                            {
                                "true".to_string()
                            }
                            _ => match n.field_types.get(&(k, off, bits)) {
                                Some(ty) => as_type(ty, value, n),
                                None => fmt_expr(value, n),
                            },
                        };
                        return format!("{} = {};", name, shown);
                    }
                }
            }
            if !*transient {
                // A variable narrower than its slot is stored by keeping the other bytes.
                // In source that is a plain assignment.
                if let Some((k, 0, bits, value)) = packed_write(*key, *val) {
                    let ty = n.storage_types.get(&k);
                    if let Some(ty) = ty.filter(|t| width_of(t) == Some(bits)) {
                        let name = fmt_slot(*key, n, SlotSpace::Persistent);
                        if k.fits_u64()
                            && !name.starts_with("stor_0x")
                            && !name.starts_with("stor[")
                        {
                            return format!("{name} = {};", as_type(ty, value, n));
                        }
                    }
                }
            }
            if let Some(writes) = packed_store(*key, *val, n).filter(|_| !*transient) {
                return writes;
            }
            if !*transient && !n.member_fields.is_empty() {
                if let Some(w) = crate::ssa::field_write(*key, *val) {
                    if let Some((field, ty)) = member_field_with_ty(*key, w.bit_offset, w.bits, n) {
                        return format!("{field} = {};", as_type(&ty, w.value, n));
                    }
                }
                if let Some(writes) = packed_member_store(*key, *val, n) {
                    return writes;
                }
                if let Some(ty) = single_member_ty(*key, n) {
                    return format!(
                        "{} = {};",
                        fmt_slot(*key, n, SlotSpace::Persistent),
                        as_type(&ty, *val, n)
                    );
                }
            }
            if !*transient {
                if let Some((root, value)) = element_write(*key, *val, n) {
                    let name = fmt_slot(*key, n, SlotSpace::Persistent);
                    if !name.starts_with("stor_0x") && !name.starts_with("stor[") {
                        let shown = match (
                            expr::as_const(value),
                            n.elem_types.get(&root).map(String::as_str),
                        ) {
                            (Some(c), Some("bool")) if c.is_zero() => "false".to_string(),
                            (Some(c), Some("bool")) if c == U256::ONE => "true".to_string(),
                            (_, Some(ty)) if !dynamic_type(ty) => as_type(ty, value, n),
                            _ => fmt_expr(value, n),
                        };
                        return format!("{name} = {shown};");
                    }
                }
                if n.memory != Memory::Framed {
                    if let Some(c) = expr::as_const(*key) {
                        if let Some(ty) = n.storage_types.get(&c).filter(|ty| ty.starts_with("int"))
                        {
                            return format!(
                                "{} = {};",
                                fmt_slot(*key, n, SlotSpace::Persistent),
                                as_type(ty, *val, n)
                            );
                        }
                    }
                }
            }
            format!(
                "{} = {};",
                fmt_slot(*key, n, SlotSpace::from_transient(*transient)),
                fmt_expr(*val, n)
            )
        }
        Stmt::Log {
            off,
            len,
            topics,
            data,
        } => {
            /* Code that logs a stretch of memory whose values the text could not read
            off logs just that: the stretch, under its topics. */
            let raw = data.is_none() && expr::as_const(*len) != Some(U256::ZERO);
            if raw {
                let mut given = vec![fmt_mem_off(*off, n), fmt_expr(*len, n)];
                given.extend(topics.iter().map(|t| as_word(*t, n)));
                return format!("_log{}({});", topics.len(), given.join(", "));
            }
            let first = topics.first().and_then(|t| expr::as_const(*t));
            let event = named_event(topics, n);
            let unnamed = first.is_some() && event.is_none();
            if event.is_none() && first.is_none() && topics.len() <= 4 {
                let mut topic_args: Vec<String> =
                    topics.iter().map(|t| fmt_number(*t, 0, n)).collect();
                return match data {
                    Some(words) if !words.is_empty() => {
                        let mut body = String::from("{ uint256 _log_at = _free();");
                        for (i, w) in words.iter().enumerate() {
                            let at = match i {
                                0 => "_log_at".to_string(),
                                _ => format!("_log_at + {}", 32 * i),
                            };
                            body.push_str(&format!(" _store({at}, {});", stored_word(*w, n)));
                        }
                        let mut given = vec!["_log_at".to_string(), fmt_number(*len, 0, n)];
                        given.append(&mut topic_args);
                        body.push_str(&format!(" _log{}({}); }}", topics.len(), given.join(", ")));
                        body
                    }
                    _ => {
                        let mut given = vec!["0".to_string(), "0".to_string()];
                        given.append(&mut topic_args);
                        format!("_log{}({});", topics.len(), given.join(", "))
                    }
                };
            }
            let types = event.map_or_else(Vec::new, |e| e.data_types());
            let declared = |i: usize| types.get(i);
            let data_args: Vec<String> = match data {
                Some(words) if unnamed => words.iter().map(|w| as_word(*w, n)).collect(),
                Some(words) if words.len() == types.len() => {
                    let typed = |(i, w): (usize, &ExprId)| match declared(i) {
                        Some(ty) => as_declared(ty, *w, n),
                        None => fmt_expr(*w, n),
                    };
                    words.iter().enumerate().map(typed).collect()
                }
                Some(words) => words.iter().map(|w| fmt_expr(*w, n)).collect(),
                None if expr::as_const(*len) != Some(U256::ZERO) => {
                    vec![fmt_mem_range(*off, *len, n)]
                }
                None => Vec::new(),
            };
            fmt_log_parts(topics, data_args, n)
        }
        Stmt::Call {
            kind,
            gas,
            addr,
            value,
            in_off,
            in_len,
            out_len: _,
            input,
            input_head,
            layout,
            args: decoded,
            result,
            ..
        } => {
            if let Some(staked) = fmt_tron_call(*kind, decoded.as_deref(), *result, n) {
                return staked;
            }
            let target = match expr::as_const(*addr).and_then(precompile_name) {
                Some(name) => name.to_string(),
                None => fmt_prec(*addr, P_PRIMARY, n),
            };
            let mut opts = Vec::new();
            match value.map(|v| (v, expr::node(v))) {
                Some((_, Node::Op(op::CALLTOKEN, sent))) => {
                    opts.push(format!("tokenValue: {}", fmt_expr(sent[0], n)));
                    opts.push(format!("tokenId: {}", fmt_expr(sent[1], n)));
                }
                Some((v, _)) if expr::as_const(v) != Some(U256::ZERO) => {
                    opts.push(format!("value: {}", fmt_expr(v, n)));
                }
                _ => {}
            }
            if !forwards_all_gas(*gas) {
                opts.push(format!("gas: {}", fmt_expr(*gas, n)));
            }
            let opts_s = if opts.is_empty() {
                String::new()
            } else {
                format!("{{{}}}", opts.join(", "))
            };
            let method = match *kind {
                op::CALL => "call",
                op::CALLCODE => "callcode",
                op::DELEGATECALL => "delegatecall",
                op::STATICCALL => "staticcall",
                _ => "call",
            };
            // The built-in that copies memory reads as the copy printed after it.
            let copy = expr::as_const(*addr) == Some(U256::from_u64(crate::interp::IDENTITY));
            let known = !copy && (input.is_some() || layout.is_some());
            let partial = !copy && !known && !n.payload_overrides.borrow().contains_key(in_off);
            let tail = expr::as_const(*in_len).map_or(0, |l| (l.low_u64() % 32) as u8);
            let aligned = |words: &[ExprId]| -> Vec<(ExprId, u8)> {
                let last = words.len() - 1;
                let width = |i: usize| if i == last { tail } else { 32 };
                words
                    .iter()
                    .enumerate()
                    .map(|(i, w)| (*w, width(i)))
                    .collect()
            };
            let usual = layout
                .as_deref()
                .filter(|l| l[0].1 == 4 && l[1..].iter().all(|(_, width)| *width == 32));
            /* Code that ors the selector into the first word leaves no piece of four
            bytes. The words then still give the call when the selector is taken off. */
            let (fname, mut args, encoder) = match (usual, input) {
                _ if copy => (None, vec![], "abi.encode"),
                (Some(pieces), _) => fmt_call_pieces(pieces, n),
                (None, Some(words)) => match fmt_call_input(words, expr::as_const(*in_len), n) {
                    (None, _) if layout.is_some() || (tail != 0 && !words.is_empty()) => {
                        fmt_call_pieces(&layout.clone().unwrap_or_else(|| aligned(words)), n)
                    }
                    (fname, args) => (fname, args, "abi.encode"),
                },
                (None, None) if partial => {
                    let (fname, args) = fmt_call_head(input_head, *in_off, n);
                    (fname, args, "abi.encode")
                }
                (None, None) => (None, vec![], "abi.encode"),
            };
            let whole = decoded.as_ref().filter(|_| fname.is_some());
            if let Some(decoded) = whole {
                args = decoded.iter().map(|a| fmt_call_arg(a, n)).collect();
            } else if partial && fname.is_some() {
                args.push("...".to_string());
            }
            let selector = call_selector(layout.as_deref(), input.as_deref(), input_head);
            let named = selector.and_then(sigs::function);
            let typed = match (whole, usual, named) {
                (Some(values), _, Some(sig)) => {
                    typed_values(&sig, values, n).map(|given| (sig.to_string(), given))
                }
                (None, Some(pieces), Some(sig)) if !partial => {
                    let words: Vec<ExprId> = pieces[1..].iter().map(|(e, _)| *e).collect();
                    typed_args(&sig, &words, n).map(|given| (sig.to_string(), given))
                }
                _ => None,
            };
            let payload = match (&fname, known) {
                // Only the head of the data is known, and a file has to send all of it.
                (Some(_), _) if partial && whole.is_none() => fmt_bytes_range(*in_off, *in_len, n),
                (Some(_), _) if typed.is_some() => {
                    let (sig, given) = typed.unwrap_or_default();
                    format!("abi.encodeWithSignature(\"{sig}\", {})", given.join(", "))
                        .replace(", )", ")")
                }
                // A compiler knows a selector by its four bytes, and by a name only for a
                // function declared where it can see it.
                (Some(_), _) if selector.is_some() => format!(
                    "abi.encodeWithSelector(bytes4({:#010x}), {})",
                    selector.unwrap_or(0),
                    args.join(", ")
                )
                .replace(", )", ")"),
                (Some(f), _) => format!(
                    "abi.encodeWithSelector({}.selector, {})",
                    f,
                    args.join(", ")
                )
                .replace(", )", ")"),
                (None, true) if args.is_empty() => "\"\"".into(),
                (None, true) => format!("{encoder}({})", args.join(", ")),
                (None, false) => {
                    if expr::as_const(*in_len) == Some(U256::ZERO) {
                        "\"\"".into()
                    } else if let Some(text) =
                        n.payload_overrides.borrow().get(in_off).filter(|_| !copy)
                    {
                        text.clone()
                    } else {
                        fmt_bytes_range(*in_off, *in_len, n)
                    }
                }
            };
            let bare = expr::as_const(*in_len) == Some(U256::ZERO);
            if let (op::CALL, true, Some(sent)) = (*kind, bare && only_stipend(*gas), value) {
                let (flag, to) = (fmt_expr(*result, n), as_address(*addr, n));
                return format!("{flag} = payable({to}).send({});", fmt_expr(*sent, n));
            }
            let answered = match expr::node(*result) {
                Node::CallResult(seq) if !copy && method != "callcode" => Some(seq),
                _ => None,
            };
            if let Some(seq) = answered {
                // One of Tron's own built-in contracts is said by name beside its number.
                let built_in = expr::as_const(*addr).filter(|a| op::tron() && a.fits_u64());
                let named = built_in.and_then(|a| crate::tron::built_in(a.low_u64()));
                return format!(
                    "({}, returned_{}) = {}.{method}{opts_s}({payload});{}",
                    fmt_expr(*result, n),
                    n.seq(seq),
                    as_address(*addr, n),
                    named.map_or(String::new(), |name| format!(" // {name}"))
                );
            }
            match fname {
                Some(f) if *kind == op::CALL || *kind == op::STATICCALL => {
                    format!(
                        "{} = {}.{}{}({}); // {}({})",
                        fmt_expr(*result, n),
                        target,
                        method,
                        opts_s,
                        payload,
                        f,
                        args.join(", ")
                    )
                }
                _ => format!(
                    "{} = {}.{}{}({});",
                    fmt_expr(*result, n),
                    target,
                    method,
                    opts_s,
                    payload
                ),
            }
        }
        Stmt::Create {
            kind,
            value,
            off,
            len,
            salt,
            result,
            ..
        } => {
            /* Code is made from where it lies in memory, with no copy that would have
            to go into free memory. */
            let made = fmt_expr(*result, n);
            let at = fmt_mem_off(*off, n);
            let (sent, size) = (fmt_number(*value, 0, n), fmt_number(*len, 0, n));
            match (kind, salt) {
                (&op::CREATE2, Some(salt)) => {
                    let salt = fmt_number(*salt, 0, n);
                    format!("{made} = _create2({sent}, {at}, {size}, {salt});")
                }
                _ => format!("{made} = _create({sent}, {at}, {size});"),
            }
        }
        Stmt::Copy {
            kind,
            dest,
            src,
            len,
            addr,
            ..
        } => {
            if let Some(words) = zero_words(*kind, *dest, *src, *len) {
                let zeroed: Vec<String> = words
                    .into_iter()
                    .map(|w| match owned_memory(w, n) {
                        true => format!("_store({}, 0);", fmt_mem_off(w, n)),
                        false => format!("{} = 0;", fmt_mem_word(w, n)),
                    })
                    .collect();
                return zeroed.join(" ");
            }
            let copier = match (*kind, addr) {
                (op::CALLDATACOPY, None) => Some("_copy_calldata"),
                (op::RETURNDATACOPY, None) => Some("_copy_returned"),
                (op::MCOPY, None) => Some("_copy"),
                _ => None,
            };
            if *kind == op::CALLDATACOPY && expr::is_const(*dest) && held_copy(*dest, n) {
                return String::new();
            }
            let ahead = match copier {
                Some(_) => taken_ahead(*dest, n),
                None => String::new(),
            };
            if n.memory == Memory::Framed && *kind == op::CODECOPY && addr.is_none() {
                return fmt_code_copy(*dest, *src, *len, n);
            }
            if *kind == op::CODECOPY && addr.is_none() && owned_memory(*dest, n) {
                if let Some(stores) = fmt_code_stores(*dest, *src, *len, n) {
                    return stores;
                }
            }
            if let Some(copier) = copier.filter(|_| owned_memory(*dest, n)) {
                // Only a copy within memory reads from a place in it.
                let from = match (*kind == op::MCOPY, n.memory == Memory::Framed) {
                    (true, _) => fmt_mem_off(*src, n),
                    (false, true) => fmt_expr(*src, n),
                    (false, false) => fmt_place(*src, n),
                };
                let to = fmt_mem_off(*dest, n);
                return format!("{ahead}{copier}({to}, {from}, {});", fmt_expr(*len, n));
            }
            let src_s = match addr {
                Some(a) => format!(
                    "{}.code[{}:+{}]",
                    fmt_prec(*a, P_PRIMARY, n),
                    fmt_expr(*src, n),
                    fmt_expr(*len, n)
                ),
                None if *kind == op::MCOPY => {
                    format!("mem[{}:+{}]", fmt_mem_at(*src, n), fmt_expr(*len, n))
                }
                None if code_text(*kind, *src, *len, n).is_some() => {
                    format!(
                        "\"{}\"",
                        code_text(*kind, *src, *len, n).unwrap_or_default()
                    )
                }
                None => format!(
                    "{}[{}:+{}]",
                    copy_source(*kind),
                    fmt_expr(*src, n),
                    fmt_expr(*len, n)
                ),
            };
            format!(
                "mem[{}:+{}] = {};",
                fmt_mem_at(*dest, n),
                fmt_expr(*len, n),
                src_s
            )
        }
        Stmt::Internal {
            callee,
            args,
            results,
            ..
        } => {
            // A number handed to a helper that uses it as a place is the block that starts there.
            let places = n.offsets.handed.get(callee);
            let place = |j: &usize| places.is_some_and(|p| p.contains(j));
            let declared = n.callee_params.get(callee);
            // The fixed place of an argument held in memory is that argument.
            let held = |x: &ExprId| {
                let fixed = block_ref(*x, n).filter(|_| expr::is_const(*x));
                let whole = fixed.filter(|(k, at)| at.is_zero() && n.held.borrow().contains(k));
                whole.map(|(k, _)| format!("ptr{k}"))
            };
            let shown = |(j, x): (usize, &ExprId)| match (held(x).or(handed_word(*x, n)), place(&j))
            {
                (Some(word), _) => word,
                (None, true) => fmt_stored_word(*x, n),
                (None, false) => match declared.and_then(|types| types.get(j)) {
                    Some(ty) => as_declared(ty, *x, n),
                    None => fmt_expr(*x, n),
                },
            };
            let a: Vec<String> = args.iter().enumerate().map(shown).collect();
            let call = format!("{}({})", n.callee_name(*callee), a.join(", "));
            /* A result every caller knows as a constant has no name here. Its place in
            the list stays empty so the others keep theirs. */
            let bound: Vec<String> = results
                .iter()
                .map(|r| match expr::is_const(*r) {
                    true => String::new(),
                    false => fmt_expr(*r, n),
                })
                .collect();
            match bound.as_slice() {
                all if all.iter().all(String::is_empty) => format!("{};", call),
                [one] => format!("{} = {};", one, call),
                _ => format!("({}) = {};", bound.join(", "), call),
            }
        }
        Stmt::Drop(e) if matches!(expr::node(*e), Node::Env(op::GAS, _)) => {
            match n.gas_named.borrow().contains(e) {
                true => format!("{} = gasleft();", fmt_expr(*e, n)),
                false => String::new(),
            }
        }
        Stmt::Drop(e) => format!("// ignored: {}", fmt_expr(*e, n)),
        Stmt::Require {
            cond,
            data,
            invalid,
        } => {
            // Printing the test first would leave its parts behind as unused temporaries.
            if !*invalid && is_hidden_require(*cond, data.as_deref(), n) {
                return String::new();
            }
            let c = fmt_cond(*cond, n);
            if *invalid {
                return format!("assert({});", c);
            }
            match data {
                Some(words) if !words.is_empty() => {
                    let len = leading_selector(words[0], None)
                        .map(|_| U256::from_u64(4 + 32 * (words.len() as u64 - 1)));
                    let p = fmt_payload(words, len, n, PayloadKind::Revert);
                    if p == "Panic(assert failed)" {
                        format!("assert({});", c)
                    } else if expr::as_const(*cond).is_some_and(|c| c.is_zero()) {
                        failure(&p)
                    } else if !p.starts_with('"') {
                        let failed = fmt_cond(expr::op1(op::ISZERO, *cond), n);
                        format!("if ({failed}) {}", failure(&p))
                    } else if p.starts_with('"') || p.starts_with("Panic(") {
                        format!("require({}, {});", c, p)
                    } else {
                        format!(
                            "if ({}) revert {};",
                            fmt_expr(expr::op1(op::ISZERO, *cond), n),
                            p
                        )
                    }
                }
                _ => format!("require({});", c),
            }
        }
    }
}

fn strip_outer_parens(s: &str) -> &str {
    let b = s.as_bytes();
    if b.len() < 2 || b[0] != b'(' || b[b.len() - 1] != b')' {
        return s;
    }
    let mut depth = 0i32;
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 && i != b.len() - 1 {
                    return s;
                }
            }
            _ => {}
        }
    }
    &s[1..s.len() - 1]
}

fn call_selector(
    layout: Option<&[(ExprId, u8)]>,
    input: Option<&[ExprId]>,
    head: &[ExprId],
) -> Option<u32> {
    let piece = layout.and_then(|l| l.first()).map(|(e, _)| *e);
    let word = input.and_then(|w| w.first()).copied();
    let start = piece.or(word).or(head.first().copied())?;
    // Some code ors the selector into a word that also holds the start of the first
    // argument, and the word is then no constant.
    let Some(first) = expr::as_const(start) else {
        return leading_selector(start, None);
    };
    let high = first.bits() > 32;
    Some(if high { first >> 224 } else { first }.low_u64() as u32)
}

// The failure of a call handed on as it came: its data copied to memory and given as
// this call's own.
pub fn bubbled(stmts: &[Stmt], off: ExprId, len: ExprId) -> bool {
    let whole = matches!(expr::node(len), Node::Env(op::RETURNDATASIZE, _));
    let copied = stmts.iter().any(|st| match st {
        Stmt::Copy {
            kind: op::RETURNDATACOPY,
            dest,
            src,
            len: n,
            ..
        } => *dest == off && *n == len && expr::as_const(*src) == Some(U256::ZERO),
        _ => false,
    });
    whole && copied
}

/* A reason that is a string already in memory: its length is read from where the
string lies and its bytes are copied from the word after. What is printed is the place
it lies at, which a function taking the reason has as an argument. */
fn held_string(stmts: &[Stmt], at: &dyn Fn(ExprId) -> Option<U256>, n: &Names) -> Option<String> {
    let length = stmts.iter().rev().find_map(|st| match st {
        Stmt::MStore {
            off,
            val,
            width: 32,
            ..
        } if at(*off) == Some(U256::from_u64(36)) => Some(*val),
        _ => None,
    })?;
    let Node::MLoad(lies_at, _) = expr::node(length) else {
        return None;
    };
    // The bytes go across from the word after the length to the word after the length
    // written. Some code moves the first word by itself and the rest in a loop, so a
    // move that starts further in still counts, as long as it keeps the two in step.
    let (base, start) = expr::split_offset(lies_at);
    let in_step = |dest: ExprId, src: ExprId| {
        let (from, read) = expr::split_offset(src);
        let written = at(dest).map(|w| w.wrapping_sub(U256::from_u64(68)));
        from == base && written == Some(read.wrapping_sub(start).wrapping_sub(U256::from_u64(32)))
    };
    let copied = stmts.iter().any(|st| match st {
        Stmt::Copy {
            kind: op::MCOPY,
            dest,
            src,
            ..
        } => in_step(*dest, *src),
        Stmt::MStore {
            off,
            val,
            width: 32,
            ..
        } => matches!(expr::node(*val), Node::MLoad(src, _) if in_step(*off, src)),
        _ => false,
    });
    copied.then(|| fmt_expr(lies_at, n))
}

const ERROR_STRING: u64 = 0x08c3_79a0;
const LONGEST_REASON: usize = 1024;

/* The reason a revert gives, read back from the stores that wrote it. A reason longer
than a word is copied out of the code, or stored a word at a time, and the printer then
shows the revert as a range of memory. In source it is one string. */
pub fn error_string(stmts: &[Stmt], off: ExprId, n: &Names) -> Option<String> {
    let (base, start) = expr::split_offset(off);
    let at = |e: ExprId| {
        let (b, c) = expr::split_offset(e);
        (b == base).then(|| c.wrapping_sub(start))
    };
    let stored = |rel: usize| {
        stmts.iter().rev().find_map(|st| match st {
            Stmt::MStore {
                off,
                val,
                width: 32,
                ..
            } if at(*off) == Some(U256::from(rel)) => expr::as_const(*val),
            _ => None,
        })
    };
    let named = stored(0)? >> 224 == U256::from_u64(ERROR_STRING);
    if !named || stored(4)? != U256::from_u64(32) {
        return None;
    }
    if let Some(text) = held_string(stmts, &at, n) {
        return Some(format!("revert(_string({text}));"));
    }
    let length = stored(36)?.as_usize().filter(|l| *l <= LONGEST_REASON)?;
    let copied = stmts.iter().rev().find_map(|st| match st {
        Stmt::Copy {
            kind,
            dest,
            src,
            len,
            addr: None,
            ..
        } if at(*dest) == Some(U256::from_u64(68))
            && expr::as_const(*len) == Some(U256::from(length)) =>
        {
            code_text(*kind, *src, *len, n)
        }
        _ => None,
    });
    if let Some(text) = copied {
        return Some(format!("revert(\"{text}\");"));
    }
    let mut bytes = Vec::new();
    for word in 0..length.div_ceil(32) {
        bytes.extend(stored(68 + 32 * word)?.to_be_bytes());
    }
    bytes.truncate(length);
    let text = |b: &u8| *b >= 0x20 && *b < 0x7f;
    let shown = bytes
        .iter()
        .all(text)
        .then(|| escape(&String::from_utf8_lossy(&bytes)))?;
    Some(format!("revert(\"{shown}\");"))
}

fn flag_or(j: usize, v: ExprId, n: &Names) -> String {
    if let Some(word) = handed_word(v, n) {
        return word;
    }
    // Framed code gives back the word it holds, whatever type the value has.
    if n.memory == Memory::Framed {
        return as_word(v, n);
    }
    if let Some(ty) = n.return_types.get(j) {
        return as_declared(ty, v, n);
    }
    let flag = n.bool_returns.get(j).copied() == Some(true);
    match expr::as_const(v) {
        Some(c) if flag && c.is_zero() => "false".to_string(),
        Some(c) if flag && c == U256::ONE => "true".to_string(),
        _ => fmt_expr(v, n),
    }
}

pub fn fmt_term_halt(t: &Term, n: &Names) -> Option<String> {
    Some(match t {
        Term::Return { off, len, data } => match data {
            Some(words)
                if words.len() == n.bool_returns.len()
                    && expr::as_const(*len) == Some(U256::from(32 * words.len())) =>
            {
                let listed = words.iter().enumerate().map(|(j, v)| flag_or(j, *v, n));
                format!("return ({});", listed.collect::<Vec<_>>().join(", "))
            }
            Some(words) if !words.is_empty() => {
                let shown = fmt_payload(words, expr::as_const(*len), n, PayloadKind::Return);
                /* A function that hands back bytes or a list hands back more words than
                it declares values. The words are what the caller is given, so they are
                given as they lie, where a list of them would be no value of that type. */
                let laid_out = n.return_types.iter().any(|ty| dynamic_type(ty));
                match laid_out && !shown.starts_with('"') {
                    true => {
                        let word = |w: &ExprId| format!("uint256({})", fmt_number(*w, 0, n));
                        let all: Vec<String> = words.iter().map(word).collect();
                        let size = fmt_expr(*len, n);
                        format!("_returned(abi.encodePacked({}), {size});", all.join(", "))
                    }
                    false => format!("return ({});", strip_outer_parens(&shown)),
                }
            }
            Some(_) => "return;".into(),
            None => {
                if expr::as_const(*len) == Some(U256::ZERO) {
                    "return;".into()
                } else {
                    format!("_return({}, {});", fmt_mem_off(*off, n), fmt_expr(*len, n))
                }
            }
        },
        Term::Revert { off, len, data } => match data {
            Some(words) if !words.is_empty() => {
                let p = fmt_payload(words, expr::as_const(*len), n, PayloadKind::Revert);
                if p.starts_with('"')
                    || p.starts_with("Panic(")
                    || p.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    failure(&p)
                } else {
                    format!("revert({});", p)
                }
            }
            Some(_) => "revert();".into(),
            None => {
                if expr::as_const(*len) == Some(U256::ZERO) {
                    "revert();".into()
                } else {
                    format!("_revert({}, {});", fmt_mem_off(*off, n), fmt_expr(*len, n))
                }
            }
        },
        Term::Stop => "return;".into(),
        Term::ReturnDyn { ptr, .. } => format!("return {};", fmt_expr(*ptr, n)),
        Term::Invalid => "assert(false); // INVALID".into(),
        Term::SelfDestruct(a) => {
            format!("selfdestruct(payable({}));", as_address(*a, n))
        }
        Term::InternalReturn(vals) => {
            if vals.is_empty() {
                "return;".into()
            } else {
                format!(
                    "return ({});",
                    vals.iter()
                        .enumerate()
                        .map(|(j, v)| flag_or(j, *v, n))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        Term::Unresolved(t) => format!("jump({}); // unresolved target", fmt_expr(*t, n)),
        Term::CondJump { cond, target } => format!(
            "if ({}) jump({});",
            fmt_expr(*cond, n),
            fmt_expr(*target, n)
        ),
        Term::Infeasible => "// unreachable (invalid jump or stack underflow)".into(),
        _ => return None,
    })
}

pub fn label(l: &Lifted, node: usize) -> String {
    format!("L{:x}@{node}", l.nodes[node].pc)
}

/* One block is lifted once for each stack it is entered with, so its address alone does
not name a place. A label keeps the bare address while no other copy is a target too. */
pub fn name_labels(text: &str) -> String {
    let marked = |at: usize| -> Option<(usize, usize)> {
        let pc = text[..at].bytes().rev().take_while(u8::is_ascii_hexdigit);
        let start = at - pc.count();
        let node = text[at + 1..].bytes().take_while(u8::is_ascii_digit);
        let end = at + 1 + node.count();
        let begins = text[..start].ends_with('L')
            && !text[..start - 1].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
        (begins && start < at && end > at + 1).then_some((start, end))
    };
    let labels: Vec<(usize, usize)> = text
        .match_indices('@')
        .filter_map(|(at, _)| marked(at))
        .collect();
    let mut copies: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
    let parts = |(start, end): (usize, usize)| {
        let (pc, node) = text[start..end].split_once('@').expect("a marked label");
        (pc, node.parse::<usize>().unwrap_or(0))
    };
    for l in &labels {
        let (pc, node) = parts(*l);
        copies.entry(pc).or_default().insert(node);
    }
    let mut out = String::with_capacity(text.len());
    let mut from = 0;
    for l in labels {
        let (pc, node) = parts(l);
        out.push_str(&text[from..l.0]);
        out.push_str(pc);
        match copies[pc].iter().position(|n| *n == node) {
            Some(earlier) if earlier > 0 => out.push_str(&format!("_{}", earlier + 1)),
            _ => {}
        }
        from = l.1;
    }
    out.push_str(&text[from..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failure_is_written_as_the_statement_that_makes_it() {
        assert_eq!(failure("\"no\""), "revert(\"no\");");
        assert_eq!(failure("Panic(array index out of bounds)"), "_panic(0x32);");
        let unnamed = "_fail(abi.encodeWithSelector(bytes4(0xb838de96), a));";
        assert_eq!(failure("CustomError_b838de96(a)"), unnamed);
        assert_eq!(failure("Unauthorized()"), "revert Unauthorized();");
    }

    #[test]
    fn outer_parens_are_stripped_only_when_they_wrap_everything() {
        assert_eq!(strip_outer_parens("(a, b)"), "a, b");
        assert_eq!(strip_outer_parens("(uint8(x))"), "uint8(x)");
        assert_eq!(strip_outer_parens("uint8(x)"), "uint8(x)");
        assert_eq!(strip_outer_parens("(a) + (b)"), "(a) + (b)");
        assert_eq!(strip_outer_parens(""), "");
    }

    #[test]
    fn whole_packed_and_packed_store_cast_signed_fields_via_uint() {
        let mut n = Names::default();
        let slot12 = U256::from_u64(12);
        n.fields.insert((slot12, 0, 8), "phase".into());
        n.field_types.insert((slot12, 0, 8), "uint8".into());
        n.fields.insert((slot12, 1, 8), "flagA".into());
        n.field_types.insert((slot12, 1, 8), "bool".into());
        n.fields.insert((slot12, 4, 16), "sshort".into());
        n.field_types.insert((slot12, 4, 16), "int16".into());

        let key = expr::konst(slot12);
        let read = whole_packed(key, &n).expect("packed read");
        assert!(read.contains("uint256(flagA ? 1 : 0) << 8"), "{read}");
        assert!(read.contains("uint256(uint16(sshort)) << 32"), "{read}");
        assert!(!read.contains("uint256(sshort)"), "{read}");

        let val = expr::intern(Node::Arg(0));
        let write = packed_store(key, val, &n).expect("packed write");
        assert!(
            write.contains("sshort = int16(uint16(word_phase >> 32));"),
            "{write}"
        );
        assert!(!write.contains("= int16(word_phase >> 32)"), "{write}");
    }

    #[test]
    fn as_type_formats_bytes32_and_int256_constants_validly() {
        let n = Names::default();
        let min_i256 = expr::konst(U256::ONE << 255);
        let hex_min = "0x8000000000000000000000000000000000000000000000000000000000000000";
        assert_eq!(
            as_type("bytes32", min_i256, &n),
            format!("bytes32({hex_min})")
        );
        assert_eq!(
            as_type("bytes1", min_i256, &n),
            format!("bytes1(bytes32({hex_min}))")
        );
        assert_eq!(
            as_type("bytes32", expr::konst(U256::ZERO), &n),
            "bytes32(0)"
        );
        assert_eq!(as_type("int256", min_i256, &n), "int256(uint256(2**255))");
    }

    #[test]
    fn packed_struct_subslot_rmw_and_narrowing_cast() {
        let mut n = Names::default();
        let root = U256::from_u64(1);
        n.storage.insert(root, "wides".into());
        n.struct_depth.insert(root, 1);
        n.members.insert((root, 0), "field0".into());
        n.members.insert((root, 1), "field1".into());
        n.members.insert((root, 2), "field2".into());
        n.member_fields.insert((root, 1, 0, 128), "field1_0".into());
        n.member_fields
            .insert((root, 1, 16, 128), "field1_16".into());
        n.member_fields.insert((root, 2, 0, 160), "field2".into());

        let caller = expr::intern(Node::Env(op::CALLER, 0));
        let base = expr::intern(Node::Keccak(vec![caller, expr::konst(root)], 0));
        let slot1 = expr::op2(op::ADD, base, expr::konst(U256::ONE));
        let slot2 = expr::op2(op::ADD, base, expr::konst(U256::from_u64(2)));

        let sload1 = expr::intern(Node::SLoad(slot1, false, 0));
        let read_s = fmt_expr(sload1, &n);
        assert_eq!(
            read_s,
            "(uint256(wides[msg.sender].field1_0) | uint256(wides[msg.sender].field1_16) << 128)"
        );
        assert!(!read_s.contains(".field1 "), "{read_s}");

        let arg0 = expr::intern(Node::Arg(0));
        let rmw = Stmt::SStore {
            key: slot1,
            val: arg0,
            transient: false,
            gen: 1,
        };
        let rmw_s = fmt_stmt(&rmw, &n);
        assert!(
            rmw_s.contains("wides[msg.sender].field1_0 = uint128(word_field1_0);"),
            "{rmw_s}"
        );
        assert!(
            rmw_s.contains("wides[msg.sender].field1_16 = uint128(word_field1_0 >> 128);"),
            "{rmw_s}"
        );
        assert!(!rmw_s.contains(".field1 ="), "{rmw_s}");

        let keep_low = expr::op2(op::AND, sload1, expr::konst(expr::mask_bits(128)));
        let shifted = expr::op2(op::SHL, expr::konst(U256::from_u64(128)), arg0);
        let single = Stmt::SStore {
            key: slot1,
            val: expr::op2(op::OR, keep_low, shifted),
            transient: false,
            gen: 2,
        };
        let single_s = fmt_stmt(&single, &n);
        assert_eq!(single_s, "wides[msg.sender].field1_16 = uint128(arg0);");

        let zero_addr = Stmt::SStore {
            key: slot2,
            val: expr::konst(U256::ZERO),
            transient: false,
            gen: 3,
        };
        assert_eq!(
            fmt_stmt(&zero_addr, &n),
            "wides[msg.sender].field2 = address(0);"
        );
    }

    #[test]
    fn fmt_slot_path_respects_mapping_layout_strictly() {
        let mut n = Names {
            layout: MappingLayout::Solidity,
            ..Names::default()
        };
        let caller = expr::intern(Node::Env(op::CALLER, 0));
        let outer = expr::intern(Node::Keccak(
            vec![caller, expr::konst(U256::from_u64(2))],
            0,
        ));
        let inner = expr::intern(Node::Keccak(vec![expr::konst(U256::ONE), outer], 0));
        assert_eq!(
            fmt_slot(inner, &n, SlotSpace::Persistent),
            "stor_2[msg.sender][1]"
        );

        n.layout = MappingLayout::Vyper;
        let vyper_slot = expr::intern(Node::Keccak(
            vec![expr::konst(U256::from_u64(2)), caller],
            0,
        ));
        assert_eq!(
            fmt_slot(vyper_slot, &n, SlotSpace::Persistent),
            "stor_2[msg.sender]"
        );
    }

    #[test]
    fn dead_memory_stores_skips_elimination_when_msize_present() {
        let off = expr::konst(U256::from_u64(0x80));
        let s0 = Stmt::MStore {
            off,
            val: expr::konst(U256::ONE),
            width: 32,
            gen: 1,
        };
        let s1 = Stmt::MStore {
            off,
            val: expr::konst(U256::from_u64(2)),
            width: 32,
            gen: 2,
        };
        let empty = HashSet::new();
        assert!(dead_memory_stores(&[s0.clone(), s1.clone()], &empty).contains(&0));

        let msize = expr::intern(Node::Env(op::MSIZE, 0));
        let s2 = Stmt::Assign {
            var: expr::intern(Node::Var(1)),
            value: msize,
        };
        assert!(dead_memory_stores(&[s0, s1, s2], &empty).is_empty());
    }

    #[test]
    fn narrow_sdiv_whole_slot_int256_store_and_anonymous_log() {
        let mut n = Names::default();
        n.arg_types.insert(0, "int64".into());
        n.arg_types.insert(1, "int64".into());
        let a0 = expr::intern(Node::Arg(0));
        let a1 = expr::intern(Node::Arg(1));
        let div = expr::op2(op::SDIV, a0, a1);
        assert_eq!(shown_as(div, &n), TextType::Signed(64));
        assert_eq!(fmt_number(div, 0, &n), "uint256(int256(arg0 / arg1))");

        let slot2 = U256::from_u64(2);
        n.storage_types.insert(slot2, "int256".into());
        let v = expr::intern(Node::Var(1));
        let store = Stmt::SStore {
            key: expr::konst(slot2),
            val: v,
            transient: false,
            gen: 1,
        };
        assert_eq!(fmt_stmt(&store, &n), "stor_2 = int256(v1);");

        let log = Stmt::Log {
            off: expr::konst(U256::from_u64(0x80)),
            len: expr::konst(U256::from_u64(32)),
            topics: vec![v],
            data: Some(vec![expr::intern(Node::Var(2))]),
        };
        let log_s = fmt_stmt(&log, &n);
        assert!(log_s.contains("_free()"), "{log_s}");
        assert!(log_s.contains("_store(_log_at, v2)"), "{log_s}");
        assert!(log_s.contains("_log1(_log_at, 32, v1)"), "{log_s}");
    }

    #[test]
    fn mapping_dyn_array_length_and_struct_array_stride() {
        let mut n = Names::default();
        let slot13 = U256::from_u64(13);
        n.storage.insert(slot13, "perUser".into());
        n.storage_types
            .insert(slot13, "mapping(address => uint256[])".into());
        let caller = expr::intern(Node::Env(op::CALLER, 0));
        let head = expr::intern(Node::Keccak(vec![caller, expr::konst(slot13)], 0));
        assert_eq!(
            fmt_slot(head, &n, SlotSpace::Persistent),
            "perUser[msg.sender].length"
        );
        let elem0 = expr::intern(Node::Keccak(vec![head], 0));
        assert_eq!(
            fmt_slot(elem0, &n, SlotSpace::Persistent),
            "perUser[msg.sender][0]"
        );

        let slot2 = U256::from_u64(2);
        n.storage.insert(slot2, "items".into());
        n.dyn_arrays.insert(slot2);
        n.struct_depth.insert(slot2, 1);
        n.members.insert((slot2, 0), "field0".into());
        n.members.insert((slot2, 1), "field1".into());
        let i = expr::intern(Node::Arg(0));
        let scaled = expr::op2(op::SHL, expr::konst(U256::ONE), i);
        let off1 = expr::op2(op::ADD, scaled, expr::konst(U256::ONE));
        let base = expr::intern(Node::Keccak(vec![expr::konst(slot2)], 0));
        let item_price = expr::op2(op::ADD, base, off1);
        assert_eq!(
            fmt_slot(item_price, &n, SlotSpace::Persistent),
            "items[arg0].field1"
        );
    }

    #[test]
    fn stays_in_a_word_does_not_exempt_wide_hash_plus_dynamic_index() {
        let mut n = Names::default();
        let mut blocks = Blocks::new();
        blocks.insert(None, vec![(U256::from_u64(0x80), 1)]);
        n.blocks = Some(blocks);
        let arg0 = expr::intern(Node::Arg(0));
        let hash_base = expr::konst(U256([
            0xb64bfe7fe36bd19b,
            0x28e8600b4aa8c65c,
            0x39ae7d344fd709f2,
            0x8a35acfbc15ff81a,
        ]));
        let dyn_slot = expr::op2(op::ADD, arg0, hash_base);
        let small_step_slot = expr::op2(op::ADD, arg0, expr::konst(U256::from_u64(2)));
        n.offsets.slots.insert(dyn_slot);
        n.offsets.slots.insert(small_step_slot);
        assert!(n.in_memory(expr::konst(U256::from_u64(160))));
        assert!(!n.in_memory(hash_base));
        assert!(!n.stays_in_a_word(dyn_slot));
        assert!(n.stays_in_a_word(small_step_slot));
    }

    #[test]
    fn packed_write_keeps_upper_bit_mask_on_undeclared_hashed_slot() {
        let mut n = Names::default();
        let hashed = U256([
            0xb64bfe7fe36bd19b,
            0x28e8600b4aa8c65c,
            0x39ae7d344fd709f2,
            0x8a35acfbc15ff81a,
        ]);
        let small = U256::from_u64(5);
        n.storage_types.insert(hashed, "uint64".into());
        n.storage_types.insert(small, "uint64".into());
        let mask64 = expr::mask_bits(64);
        let arg0 = expr::intern(Node::Arg(0));

        let hashed_key = expr::konst(hashed);
        let hashed_load = expr::intern(Node::SLoad(hashed_key, false, 0));
        let hashed_val = expr::op2(
            op::OR,
            expr::op2(op::AND, hashed_load, expr::konst(!mask64)),
            expr::op2(op::AND, arg0, expr::konst(mask64)),
        );
        let hashed_store = Stmt::SStore {
            key: hashed_key,
            val: hashed_val,
            transient: false,
            gen: 1,
        };
        let hashed_s = fmt_stmt(&hashed_store, &n);
        let temps = n
            .take_temps()
            .into_iter()
            .map(|(k, v)| format!("{k} = {v}"))
            .collect::<Vec<_>>()
            .join("\n");
        let combined = format!("{temps}\n{hashed_s}");
        assert!(
            combined.contains("0xffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000"),
            "{combined}"
        );

        let small_key = expr::konst(small);
        let small_load = expr::intern(Node::SLoad(small_key, false, 0));
        let small_val = expr::op2(
            op::OR,
            expr::op2(op::AND, small_load, expr::konst(!mask64)),
            expr::op2(op::AND, arg0, expr::konst(mask64)),
        );
        let small_store = Stmt::SStore {
            key: small_key,
            val: small_val,
            transient: false,
            gen: 2,
        };
        assert_eq!(fmt_stmt(&small_store, &n), "stor_5 = uint64(arg0);");
    }

    #[test]
    fn sdiv_with_int_min_or_neg_one_requires_checked_op() {
        let mut checked = Checked::default();
        let s1 = expr::intern(Node::Var(1));
        let div_site = (0, 1);
        checked.divisors.insert(s1, vec![div_site]);
        let min_div = expr::op2(op::SDIV, expr::konst(U256::ONE << 255), s1);
        let neg_one_div = expr::op2(op::SDIV, s1, expr::konst(U256::MAX));
        let safe_dividend = expr::op2(op::SDIV, expr::konst(U256::from_u64(10)), s1);
        let safe_divisor = expr::op2(op::SDIV, s1, expr::konst(U256::from_u64(2)));

        assert!(!checked.told_by(vec![min_div]).contains(&div_site));
        assert!(checked.told_by(vec![safe_dividend]).contains(&div_site));

        let n = Names {
            checked: Some(checked),
            ..Names::default()
        };

        assert_eq!(n.arithmetic(min_div), Some(Arithmetic::Untested));
        assert!(n.test_sites(min_div).is_empty());
        assert!(fmt_expr(min_div, &n).starts_with("_sdiv("));

        assert_eq!(n.arithmetic(neg_one_div), Some(Arithmetic::Untested));

        assert_eq!(n.arithmetic(safe_dividend), Some(Arithmetic::Tested));
        assert_eq!(n.test_sites(safe_dividend), vec![div_site]);

        assert_eq!(n.arithmetic(safe_divisor), Some(Arithmetic::Exempt));
    }

    #[test]
    fn overflow_guard_does_not_mark_folded_sub_checked() {
        let s4 = expr::intern(Node::Var(4));
        let sub1 = expr::op2(op::SUB, s4, expr::konst_u64(1));
        let sub2 = expr::op2(op::SUB, s4, expr::konst_u64(2));

        let mut above_zero = Checked::default();
        let sides = Sides {
            x: s4,
            y: expr::konst(U256::ZERO),
            site: None,
            signed: false,
            ordered: true,
            fails_above: true,
        };
        number_tested(&mut above_zero, &sides, U256::ZERO, PANIC_OVERFLOW);
        assert!(!above_zero.ops.contains_key(&sub1));

        let mut eq_zero = Checked::default();
        let sides_eq = Sides {
            fails_above: false,
            ordered: false,
            ..sides
        };
        number_tested(&mut eq_zero, &sides_eq, U256::ZERO, PANIC_OVERFLOW);
        assert!(eq_zero.ops.contains_key(&sub1));

        let mut above_one = Checked::default();
        let sides_one = Sides {
            y: expr::konst(U256::ONE),
            ..sides
        };
        number_tested(&mut above_one, &sides_one, U256::ONE, PANIC_OVERFLOW);
        assert!(!above_one.ops.contains_key(&sub2));
    }
}
