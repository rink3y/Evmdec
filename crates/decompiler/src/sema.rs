use crate::syntax::{
    self, Expr, ExprKind, File, Function, FunctionKind, Member, Mutability, Param, Place, Span,
    Stmt, StmtKind, TextKind, TypeName, UnitKind, Visibility,
};
use crate::{depth, keccak, U256};
use std::collections::HashMap;

/* What a compiler would refuse in a Solidity file, found without one. The rules are the
ones solc 0.8 applies to the text this program prints. Text the rules here do not cover
is reported as a fault too, so a file with no fault is one a compiler takes. */
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub span: Span,
    pub message: String,
    // The least a function has to be declared as for this fault to go away.
    pub needs: Option<Mutability>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Number {
    negative: bool,
    size: U256,
    // A hexadecimal literal is also a value of the bytes type of its own length.
    hex_bytes: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Quoted {
    bytes: usize,
    text: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Magic {
    Msg,
    Block,
    Tx,
    Abi,
    Info(Box<Ty>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty {
    Uint(u32),
    Int(u32),
    Bool,
    Address {
        payable: bool,
    },
    FixedBytes(u32),
    Bytes(Place),
    Text(Place),
    Array {
        item: Box<Ty>,
        length: Option<U256>,
        place: Place,
    },
    Mapping {
        key: Box<Ty>,
        value: Box<Ty>,
    },
    Struct {
        index: usize,
        place: Place,
    },
    Contract(usize),
    Number(Number),
    Quoted(Quoted),
    Tuple(Vec<Ty>),
    Magic(Magic),
}

const WORD: Ty = Ty::Uint(256);
const ADDRESS: Ty = Ty::Address { payable: false };

fn void() -> Ty {
    Ty::Tuple(Vec::new())
}

impl Number {
    fn of(size: U256) -> Number {
        Number {
            negative: false,
            size,
            hex_bytes: None,
        }
    }

    fn signed(negative: bool, size: U256) -> Number {
        Number {
            negative: negative && !size.is_zero(),
            size,
            hex_bytes: None,
        }
    }

    fn sum(self, other: Number) -> Option<Number> {
        if self.negative == other.negative {
            let (size, over) = self.size.overflowing_add(other.size);
            return (!over).then(|| Number::signed(self.negative, size));
        }
        Some(match self.size >= other.size {
            true => Number::signed(self.negative, self.size - other.size),
            false => Number::signed(other.negative, other.size - self.size),
        })
    }

    fn negated(self) -> Number {
        Number::signed(!self.negative, self.size)
    }

    fn product(self, other: Number) -> Option<Number> {
        let (low, high) = self.size.full_mul(other.size);
        high.is_zero()
            .then(|| Number::signed(self.negative != other.negative, low))
    }

    fn power(self, exponent: Number) -> Option<Number> {
        let odd = exponent.size.bit(0);
        let small = self.size <= U256::ONE && !exponent.size.is_zero();
        // No larger power of a number above one fits a word.
        let times = match small {
            true => 1,
            false => exponent.size.as_usize().filter(|n| *n <= 256)?,
        };
        let mut found = Number::of(U256::ONE);
        for _ in 0..times {
            found = found.product(Number::of(self.size))?;
        }
        (!exponent.negative).then(|| Number::signed(self.negative && odd, found.size))
    }

    // A quotient with a remainder is a fraction, which is followed no further here.
    fn quotient(self, other: Number) -> Option<Number> {
        let (whole, rest) = self.size.div_rem(other.size);
        let exact = !other.size.is_zero() && rest.is_zero();
        exact.then(|| Number::signed(self.negative != other.negative, whole))
    }

    fn remainder(self, other: Number) -> Option<Number> {
        let (_, rest) = self.size.div_rem(other.size);
        (!other.size.is_zero()).then(|| Number::signed(self.negative, rest))
    }

    fn shifted(self, left: bool, by: Number) -> Option<Number> {
        let by = by.size.as_usize().filter(|n| *n < 256 && !by.negative)? as u32;
        if left {
            let fits = self.size.bits() + by <= 256;
            return fits.then(|| Number::signed(self.negative, self.size << by));
        }
        (!self.negative).then(|| Number::of(self.size >> by))
    }

    fn bits(self, op: &str, other: Number) -> Option<Number> {
        let size = match op {
            "&" => self.size & other.size,
            "|" => self.size | other.size,
            _ => self.size ^ other.size,
        };
        (!self.negative && !other.negative).then(|| Number::of(size))
    }

    fn fits(self, bits: u32, signed: bool) -> bool {
        let half = U256::ONE << (bits - 1);
        match (signed, self.negative) {
            (false, false) => self.size.bits() <= bits,
            (false, true) => false,
            (true, false) => self.size.bits() < bits,
            (true, true) => self.size <= half,
        }
    }

    fn mobile(self) -> Option<Ty> {
        let widths = (1..=32).map(|bytes| 8 * bytes);
        let fitting = |signed: bool| widths.clone().find(|bits| self.fits(*bits, signed));
        match self.negative {
            true => fitting(true).map(Ty::Int),
            false => fitting(false).map(Ty::Uint),
        }
    }

    fn shown(self) -> String {
        let sign = if self.negative { "-" } else { "" };
        format!("int_const {sign}{}", self.size.to_decimal())
    }
}

fn checksummed(digits: &str) -> bool {
    let lower = digits.to_ascii_lowercase();
    let hash = keccak::keccak256(lower.as_bytes());
    let nibble = |i: usize| (hash[i / 2] >> (4 * (1 - i % 2))) & 0xf;
    let cased = |(i, c): (usize, char)| match c.is_ascii_alphabetic() {
        true => c.is_ascii_uppercase() == (nibble(i) >= 8),
        false => true,
    };
    digits.chars().enumerate().all(cased)
}

fn literal(digits: &str, unit: Option<&str>) -> Result<Ty, String> {
    let plain = digits.replace('_', "");
    if let Some(hex) = plain.strip_prefix("0x") {
        if (39..=41).contains(&hex.len()) {
            return match hex.len() == 40 && checksummed(hex) {
                true => Ok(ADDRESS),
                false => Err("This looks like an address but has an invalid checksum.".into()),
            };
        }
        let size = U256::from_hex_str(hex).filter(|_| !hex.is_empty() && hex.len() <= 64);
        let size = size.ok_or("Hexadecimal number is too long or malformed.")?;
        let whole_bytes = (hex.len() % 2 == 0 && unit.is_none()).then_some(hex.len() as u32 / 2);
        let number = Number {
            hex_bytes: whole_bytes,
            ..Number::of(size)
        };
        return scaled(number, unit);
    }
    let (mantissa, exponent) = plain.split_once(['e', 'E']).unwrap_or((&plain, "0"));
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let fraction = fraction.trim_end_matches('0');
    let octal = whole.len() > 1 && whole.starts_with('0');
    let exponent: usize = exponent.parse().map_err(|_| "Invalid exponent.")?;
    if octal || exponent < fraction.len() || exponent > 77 {
        return Err("Invalid or fractional number literal.".into());
    }
    let digits = format!("{whole}{fraction}{}", "0".repeat(exponent - fraction.len()));
    let size = U256::from_dec_str(&digits).ok_or("Number literal is too large.")?;
    scaled(Number::of(size), unit)
}

fn scaled(number: Number, unit: Option<&str>) -> Result<Ty, String> {
    let factor = unit.and_then(|u| syntax::UNITS.iter().find(|(name, _)| *name == u));
    let scaled = match factor {
        Some((_, by)) => number.product(Number::of(U256::from_u64(*by))),
        None => Some(number),
    };
    scaled
        .map(Ty::Number)
        .ok_or_else(|| "Number literal is too large.".into())
}

fn quoted(raw: &str, kind: TextKind) -> Result<Quoted, String> {
    if kind == TextKind::Hex {
        let digits = raw.replace('_', "");
        let even = digits.len().is_multiple_of(2) && digits.chars().all(|c| c.is_ascii_hexdigit());
        return match even {
            true => Ok(Quoted {
                bytes: digits.len() / 2,
                text: false,
            }),
            false => Err("Expected even number of hex-nibbles.".into()),
        };
    }
    let mut bytes = 0;
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        let printable = c == ' ' || c.is_ascii_graphic();
        match c {
            '\\' => match chars.next() {
                Some('n' | 'r' | 't' | '\\' | '"' | '\'' | '0') => bytes += 1,
                Some('x') => {
                    let digits: String = chars.by_ref().take(2).collect();
                    if u8::from_str_radix(&digits, 16).is_err() || digits.len() != 2 {
                        return Err("Invalid escape sequence.".into());
                    }
                    bytes += 1;
                }
                _ => return Err("Invalid escape sequence.".into()),
            },
            _ if printable || kind == TextKind::Unicode => bytes += c.len_utf8(),
            _ => return Err("Invalid character in string.".into()),
        }
    }
    // An escaped byte can make the text no valid UTF-8, which only a string minds.
    Ok(Quoted {
        bytes,
        text: !raw.contains("\\x"),
    })
}

#[derive(Clone, Debug)]
struct Callable {
    params: Vec<Ty>,
    returns: Vec<Ty>,
    visibility: Visibility,
    mutability: Mutability,
}

#[derive(Clone, Debug, Default)]
struct StructInfo {
    name: String,
    fields: Vec<(String, Ty)>,
}

#[derive(Clone, Debug)]
struct StateVar {
    ty: Ty,
    constant: bool,
}

#[derive(Clone, Debug, Default)]
struct Symbols {
    structs: Vec<StructInfo>,
    contracts: Vec<(String, HashMap<String, Vec<Callable>>)>,
    variables: HashMap<String, StateVar>,
    functions: HashMap<String, Vec<Callable>>,
    events: HashMap<String, Vec<Vec<Ty>>>,
    errors: HashMap<String, Vec<Vec<Ty>>>,
    modifiers: HashMap<String, (Vec<Ty>, Mutability)>,
}

#[derive(Clone, Debug)]
struct Context {
    declared: Mutability,
    public: bool,
    returns: Vec<Ty>,
    modifier: bool,
    unchecked: bool,
    loops: usize,
    own_code: bool,
}

struct Checker<'a> {
    source: &'a str,
    version: (u32, u32, u32),
    symbols: Symbols,
    this: usize,
    faults: Vec<Fault>,
    scopes: Vec<HashMap<String, Ty>>,
    context: Context,
    // The most any expression seen so far needs. A modifier is read for this alone.
    reach: Mutability,
}

type Typed = Option<Ty>;

fn relocated(ty: &Ty, place: Place) -> Ty {
    match ty {
        Ty::Bytes(_) => Ty::Bytes(place),
        Ty::Text(_) => Ty::Text(place),
        Ty::Array { item, length, .. } => Ty::Array {
            item: Box::new(relocated(item, place)),
            length: *length,
            place,
        },
        Ty::Struct { index, .. } => Ty::Struct {
            index: *index,
            place,
        },
        other => other.clone(),
    }
}

fn place_of(ty: &Ty) -> Option<Place> {
    match ty {
        Ty::Bytes(place) | Ty::Text(place) => Some(*place),
        Ty::Array { place, .. } | Ty::Struct { place, .. } => Some(*place),
        Ty::Mapping { .. } => Some(Place::Storage),
        _ => None,
    }
}

fn value_type(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Uint(_)
            | Ty::Int(_)
            | Ty::Bool
            | Ty::Address { .. }
            | Ty::FixedBytes(_)
            | Ty::Contract(_)
    )
}

fn integer(ty: &Ty) -> bool {
    matches!(ty, Ty::Uint(_) | Ty::Int(_))
}

// The functions that hold the contract's code as this program translates it.
const OWN_CODE: [&str; 2] = ["_original", "_machine"];
const COMPARISONS: [&str; 6] = ["<", ">", "<=", ">=", "==", "!="];
const SHIFTS: [&str; 2] = ["<<", ">>"];

const YUL_WRITES: [&str; 13] = [
    "sstore",
    "tstore",
    "log0",
    "log1",
    "log2",
    "log3",
    "log4",
    "create",
    "create2",
    "call",
    "callcode",
    "delegatecall",
    "selfdestruct",
];
const YUL_READS: [&str; 26] = [
    "address",
    "selfbalance",
    "balance",
    "origin",
    "caller",
    "callvalue",
    "chainid",
    "basefee",
    "blobbasefee",
    "gas",
    "gasprice",
    "extcodesize",
    "extcodecopy",
    "extcodehash",
    "blockhash",
    "blobhash",
    "coinbase",
    "timestamp",
    "number",
    "prevrandao",
    "difficulty",
    "gaslimit",
    "staticcall",
    "sload",
    "tload",
    "pc",
];
const YUL_PURE: [&str; 43] = [
    "stop",
    "add",
    "sub",
    "mul",
    "div",
    "sdiv",
    "mod",
    "smod",
    "exp",
    "not",
    "lt",
    "gt",
    "slt",
    "sgt",
    "eq",
    "iszero",
    "and",
    "or",
    "xor",
    "byte",
    "shl",
    "shr",
    "sar",
    "addmod",
    "mulmod",
    "signextend",
    "keccak256",
    "pop",
    "mload",
    "mstore",
    "mstore8",
    "msize",
    "calldataload",
    "calldatasize",
    "calldatacopy",
    "codesize",
    "codecopy",
    "returndatasize",
    "returndatacopy",
    "mcopy",
    "return",
    "revert",
    "invalid",
];
const YUL_WORDS: [&str; 12] = [
    "let", "if", "switch", "case", "default", "for", "break", "continue", "leave", "function",
    "true", "false",
];
// Instructions the machine has had only since Cancun, which a compiler before 0.8.25
// does not build for unless told to.
const CANCUN: [&str; 5] = ["mcopy", "tload", "tstore", "blobhash", "blobbasefee"];

impl Checker<'_> {
    fn fault(&mut self, span: Span, message: impl Into<String>) {
        self.faults.push(Fault {
            span,
            message: message.into(),
            needs: None,
        });
    }

    fn refuse<T>(&mut self, span: Span, message: impl Into<String>) -> Option<T> {
        self.fault(span, message);
        None
    }

    fn since(&self, version: (u32, u32, u32)) -> bool {
        self.version >= version
    }

    fn shown(&self, ty: &Ty) -> String {
        let placed = |place: &Place| match place {
            Place::Storage => " storage ref",
            Place::Memory => " memory",
            Place::Calldata => " calldata",
        };
        match ty {
            Ty::Uint(bits) => format!("uint{bits}"),
            Ty::Int(bits) => format!("int{bits}"),
            Ty::Bool => "bool".into(),
            Ty::Address { payable: true } => "address payable".into(),
            Ty::Address { payable: false } => "address".into(),
            Ty::FixedBytes(bytes) => format!("bytes{bytes}"),
            Ty::Bytes(place) => format!("bytes{}", placed(place)),
            Ty::Text(place) => format!("string{}", placed(place)),
            Ty::Array {
                item,
                length,
                place,
            } => {
                let item = self.shown(&relocated(item, Place::Memory));
                let item = item.trim_end_matches(" memory");
                let length = length.map_or(String::new(), |n| n.to_decimal());
                format!("{item}[{length}]{}", placed(place))
            }
            Ty::Mapping { key, value } => {
                format!("mapping({} => {})", self.shown(key), self.shown(value))
            }
            Ty::Struct { index, place } => {
                let name = self.symbols.structs.get(*index).map_or("?", |s| &s.name);
                format!("struct {name}{}", placed(place))
            }
            Ty::Contract(index) => {
                let name = self.symbols.contracts.get(*index).map_or("?", |c| &c.0);
                format!("contract {name}")
            }
            Ty::Number(number) => number.shown(),
            Ty::Quoted(_) => "literal_string".into(),
            Ty::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(|t| self.shown(t)).collect();
                format!("tuple({})", parts.join(","))
            }
            Ty::Magic(_) => "magic".into(),
        }
    }

    fn mobile(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Number(number) => number.mobile(),
            Ty::Quoted(q) if q.text => Some(Ty::Text(Place::Memory)),
            Ty::Quoted(_) => Some(Ty::Bytes(Place::Memory)),
            Ty::Tuple(_) | Ty::Magic(_) => None,
            other => Some(other.clone()),
        }
    }

    fn same_shape(&self, a: &Ty, b: &Ty) -> bool {
        relocated(a, Place::Memory) == relocated(b, Place::Memory)
    }

    fn implicit(&self, from: &Ty, to: &Ty) -> bool {
        match (from, to) {
            (Ty::Uint(n), Ty::Uint(m)) | (Ty::Int(n), Ty::Int(m)) => n <= m,
            (Ty::Address { .. }, Ty::Address { payable: false }) => true,
            (Ty::FixedBytes(n), Ty::FixedBytes(m)) => n <= m,
            (Ty::Number(number), Ty::Uint(bits)) => number.fits(*bits, false),
            (Ty::Number(number), Ty::Int(bits)) => number.fits(*bits, true),
            (Ty::Number(number), Ty::FixedBytes(bytes)) => {
                number.size.is_zero() || number.hex_bytes == Some(*bytes)
            }
            (Ty::Quoted(q), Ty::FixedBytes(bytes)) => q.bytes <= *bytes as usize,
            (Ty::Quoted(_), Ty::Bytes(place)) => *place != Place::Calldata,
            (Ty::Quoted(q), Ty::Text(place)) => q.text && *place != Place::Calldata,
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.implicit(x, y))
            }
            _ => match (place_of(from), place_of(to)) {
                (Some(from_place), Some(to_place)) => {
                    let reachable = match to_place {
                        Place::Calldata => from_place == Place::Calldata,
                        Place::Storage => from_place == Place::Storage,
                        Place::Memory => true,
                    };
                    let mapping = matches!(from, Ty::Mapping { .. });
                    reachable && self.same_shape(from, to) && (!mapping || from == to)
                }
                _ => from == to,
            },
        }
    }

    fn explicit(&self, from: &Ty, to: &Ty) -> bool {
        if self.implicit(from, to) {
            return true;
        }
        match (from, to) {
            (Ty::Uint(_), Ty::Uint(_)) | (Ty::Int(_), Ty::Int(_)) => true,
            (Ty::Uint(n), Ty::Int(m)) | (Ty::Int(n), Ty::Uint(m)) => n == m,
            (Ty::Uint(160), Ty::Address { payable: false }) => true,
            (Ty::Address { payable }, Ty::Uint(160) | Ty::FixedBytes(20)) => {
                !payable || !self.since((0, 8, 0))
            }
            (Ty::Address { .. }, Ty::Address { .. }) => true,
            (Ty::FixedBytes(20), Ty::Address { payable: false }) => true,
            (Ty::Uint(bits), Ty::FixedBytes(bytes)) | (Ty::FixedBytes(bytes), Ty::Uint(bits)) => {
                *bits == 8 * bytes
            }
            (Ty::FixedBytes(_), Ty::FixedBytes(_)) => true,
            (Ty::Number(number), Ty::Address { payable }) => {
                number.size.is_zero() || (!payable && number.fits(160, false))
            }
            (Ty::Bytes(_), Ty::Text(_)) | (Ty::Text(_), Ty::Bytes(_)) => true,
            (Ty::Bytes(_), Ty::FixedBytes(_)) => self.since((0, 8, 5)),
            (Ty::Quoted(_), Ty::Bytes(_)) => true,
            (Ty::Address { .. }, Ty::Contract(_)) => true,
            (Ty::Contract(_), Ty::Address { payable: false }) => true,
            _ => false,
        }
    }

    fn common(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        let first = self.mobile(a).filter(|m| self.implicit(b, m));
        first.or_else(|| self.mobile(b).filter(|m| self.implicit(a, m)))
    }

    fn folded(&mut self, op: &str, a: Number, b: Number, span: Span) -> Typed {
        if COMPARISONS.contains(&op) {
            return Some(Ty::Bool);
        }
        let zero = b.size.is_zero();
        let found = match op {
            "+" => a.sum(b),
            "-" => a.sum(b.negated()),
            "*" => a.product(b),
            "/" if zero => return self.refuse(span, "Division by zero."),
            "%" if zero => return self.refuse(span, "Modulo zero."),
            "/" => a.quotient(b),
            "%" => a.remainder(b),
            "**" => a.power(b),
            "<<" => a.shifted(true, b),
            ">>" => a.shifted(false, b),
            "&" | "|" | "^" => a.bits(op, b),
            _ => None,
        };
        match found {
            Some(number) => Some(Ty::Number(number)),
            None => self.refuse(
                span,
                "The value of this constant expression is not followed.",
            ),
        }
    }

    fn binary(&mut self, op: &str, left: &Ty, right: &Ty, span: Span) -> Typed {
        let unsigned_amount = |ty: &Ty| match ty {
            Ty::Uint(_) => true,
            Ty::Number(number) => !number.negative,
            _ => false,
        };
        let comparison = COMPARISONS.contains(&op);
        let shift = SHIFTS.contains(&op);
        let logical = op == "&&" || op == "||";
        // Up to 0.8.25 a compiler refuses to divide by a zero it can read, whatever
        // is divided. Later ones leave the failure to the code.
        let by_nothing = matches!(right, Ty::Number(number) if number.size.is_zero());
        let divided = matches!(left, Ty::Uint(_) | Ty::Int(_));
        if by_nothing && divided && !self.since((0, 8, 26)) {
            match op {
                "/" => return self.refuse(span, "Division by zero."),
                "%" => return self.refuse(span, "Modulo zero."),
                _ => {}
            }
        }
        let found = match (left, right) {
            (Ty::Number(a), Ty::Number(b)) if !logical => return self.folded(op, *a, *b, span),
            (Ty::Number(a), Ty::Uint(_) | Ty::Int(_)) if shift || op == "**" => {
                let whole = if a.negative { Ty::Int(256) } else { WORD };
                unsigned_amount(right).then_some(whole)
            }
            (Ty::Number(_), Ty::Uint(_) | Ty::Int(_)) if !logical => {
                match self.common(left, right) {
                    Some(shared) => return self.binary(op, &shared, right, span),
                    None => None,
                }
            }
            (Ty::Uint(_) | Ty::Int(_), Ty::Uint(_) | Ty::Int(_) | Ty::Number(_)) if !logical => {
                match op {
                    "<<" | ">>" | "**" => unsigned_amount(right).then(|| left.clone()),
                    _ if comparison => self.common(left, right).map(|_| Ty::Bool),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => {
                        self.common(left, right).filter(integer)
                    }
                    _ => None,
                }
            }
            (Ty::FixedBytes(_), _) if shift => unsigned_amount(right).then(|| left.clone()),
            (Ty::FixedBytes(_), _) => {
                let shared = self.common(left, right);
                let shared = shared.filter(|c| matches!(c, Ty::FixedBytes(_)));
                match op {
                    _ if comparison => shared.map(|_| Ty::Bool),
                    "&" | "|" | "^" => shared,
                    _ => None,
                }
            }
            (Ty::Address { .. }, _) if comparison => self.common(left, right).map(|_| Ty::Bool),
            (Ty::Bool, Ty::Bool) if logical || op == "==" || op == "!=" => Some(Ty::Bool),
            _ => None,
        };
        if found.is_none() {
            let (left, right) = (self.shown(left), self.shown(right));
            let message = format!(
                "Built-in binary operator {op} cannot be applied to types {left} and {right}."
            );
            self.fault(span, message);
        }
        found
    }

    fn need(&mut self, level: Mutability, span: Span) {
        self.reach = self.reach.max(level);
        let declared = self.context.declared;
        if declared >= level || self.context.modifier {
            return;
        }
        let said = |m: Mutability| match m {
            Mutability::Pure => "pure",
            Mutability::View => "view",
            _ => "non-payable",
        };
        let message = match level {
            Mutability::View => {
                "Function declared as pure, but this expression (potentially) reads from the \
                 environment or state and thus requires \"view\"."
                    .to_string()
            }
            Mutability::Payable if !self.context.public => return,
            Mutability::Payable => "\"msg.value\" and \"callvalue()\" can only be used in payable \
                                    public functions. Make the function \"payable\" or use an \
                                    internal function to avoid this error."
                .to_string(),
            _ => format!(
                "Function declared as {}, but this expression (potentially) modifies the state \
                 and thus requires non-payable (the default) or payable.",
                said(declared)
            ),
        };
        self.faults.push(Fault {
            span,
            message,
            needs: Some(level),
        });
    }

    fn local(&self, name: &str) -> Option<&Ty> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    fn declare(&mut self, name: &str, ty: Ty, span: Span) {
        let taken = self
            .scopes
            .last()
            .is_some_and(|scope| scope.contains_key(name));
        if taken || syntax::reserved(name) {
            self.fault(span, "Identifier already declared.");
            return;
        }
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), ty);
        }
    }

    fn length(&mut self, e: &Expr) -> Option<U256> {
        match self.ty(e)? {
            Ty::Number(n) if !n.negative && !n.size.is_zero() => Some(n.size),
            _ => self.refuse(e.span, "Invalid array length, expected integer literal."),
        }
    }

    fn resolve(&mut self, name: &TypeName, place: Place, span: Span) -> Typed {
        match name {
            TypeName::Elementary(word) => Some(match word.as_str() {
                "address" => ADDRESS,
                "address payable" => Ty::Address { payable: true },
                "bool" => Ty::Bool,
                "string" => Ty::Text(place),
                "bytes" => Ty::Bytes(place),
                "uint" => WORD,
                "int" => Ty::Int(256),
                word => {
                    let sized = |prefix: &str| syntax::sized(word, prefix);
                    match (sized("uint"), sized("int"), sized("bytes")) {
                        (Some(bits), ..) => Ty::Uint(bits),
                        (_, Some(bits), _) => Ty::Int(bits),
                        (_, _, Some(bytes)) => Ty::FixedBytes(bytes),
                        _ => return self.refuse(span, "Expected type name"),
                    }
                }
            }),
            TypeName::Named(path) => {
                let own = path.rsplit('.').next().unwrap_or(path);
                let structs = self.symbols.structs.iter();
                if let Some(index) = structs.clone().position(|s| s.name == own) {
                    return Some(Ty::Struct { index, place });
                }
                let contracts = self.symbols.contracts.iter();
                match contracts.clone().position(|c| c.0 == *path) {
                    Some(index) => Some(Ty::Contract(index)),
                    None => self.refuse(span, "Identifier not found or not unique."),
                }
            }
            TypeName::Array(item, length) => {
                let item = self.resolve(item, place, span)?;
                let length = match length {
                    Some(length) => Some(self.length(length)?),
                    None => None,
                };
                if matches!(item, Ty::Mapping { .. }) && place != Place::Storage {
                    return self.refuse(span, "Type is only valid in storage.");
                }
                Some(Ty::Array {
                    item: Box::new(item),
                    length,
                    place,
                })
            }
            TypeName::Mapping(key, value) => {
                let key = self.resolve(key, Place::Memory, span)?;
                let value = self.resolve(value, Place::Storage, span)?;
                let keyed = value_type(&key) || matches!(key, Ty::Bytes(_) | Ty::Text(_));
                if !keyed || place != Place::Storage {
                    return self
                        .refuse(span, "Mapping is only valid in storage, with a plain key.");
                }
                Some(Ty::Mapping {
                    key: Box::new(key),
                    value: Box::new(value),
                })
            }
        }
    }

    fn placed(&mut self, param: &Param, default: Option<Place>) -> Typed {
        let ty = self.resolve(
            &param.ty,
            param.place.or(default).unwrap_or(Place::Memory),
            param.span,
        )?;
        let reference = place_of(&ty).is_some();
        match (reference, param.place.or(default)) {
            (true, None) => self.refuse(
                param.span,
                "Data location must be \"storage\", \"memory\" or \"calldata\" for variable, but \
                 none was given.",
            ),
            (false, Some(_)) if param.place.is_some() => self.refuse(
                param.span,
                "Data location can only be specified for array, struct or mapping types.",
            ),
            _ => Some(ty),
        }
    }

    fn name(&mut self, name: &str, span: Span) -> Typed {
        if let Some(ty) = self.local(name).cloned() {
            if place_of(&ty) == Some(Place::Storage) {
                self.need(Mutability::View, span);
            }
            return Some(ty);
        }
        if let Some(var) = self.symbols.variables.get(name) {
            let (ty, constant) = (var.ty.clone(), var.constant);
            if !constant {
                self.need(Mutability::View, span);
            }
            return Some(ty);
        }
        let magic = match name {
            "msg" => Magic::Msg,
            "block" => Magic::Block,
            "tx" => Magic::Tx,
            "abi" => Magic::Abi,
            "this" => {
                self.need(Mutability::View, span);
                return Some(Ty::Contract(self.this));
            }
            _ => return self.refuse(span, "Undeclared identifier."),
        };
        Some(Ty::Magic(magic))
    }

    fn type_named(&mut self, e: &Expr) -> Typed {
        match &e.kind {
            ExprKind::Type(name) => self.resolve(name, Place::Memory, e.span),
            ExprKind::Name(name) => {
                self.resolve(&TypeName::Named(name.clone()), Place::Memory, e.span)
            }
            ExprKind::Index(base, length) => {
                let item = self.type_named(base)?;
                let length = match length {
                    Some(length) => Some(self.length(length)?),
                    None => None,
                };
                Some(Ty::Array {
                    item: Box::new(item),
                    length,
                    place: Place::Memory,
                })
            }
            _ => self.refuse(e.span, "Expected type name"),
        }
    }

    fn member(&mut self, base: &Expr, name: &str, span: Span) -> Typed {
        let ty = self.ty(base)?;
        let view = |c: &mut Self, ty: Ty| {
            c.need(Mutability::View, span);
            Some(ty)
        };
        let found = match (&ty, name) {
            (Ty::Magic(Magic::Msg), "sender") => return view(self, ADDRESS),
            (Ty::Magic(Magic::Msg), "value") => {
                self.need(Mutability::View, span);
                self.need(Mutability::Payable, span);
                Some(WORD)
            }
            (Ty::Magic(Magic::Msg), "data") => Some(Ty::Bytes(Place::Calldata)),
            (Ty::Magic(Magic::Msg), "sig") => Some(Ty::FixedBytes(4)),
            (Ty::Magic(Magic::Block), "coinbase") => {
                return view(self, Ty::Address { payable: true })
            }
            (Ty::Magic(Magic::Block), "timestamp" | "number" | "gaslimit" | "chainid") => {
                return view(self, WORD)
            }
            (Ty::Magic(Magic::Block), "difficulty") => return view(self, WORD),
            (Ty::Magic(Magic::Block), "basefee") if self.since((0, 8, 7)) => {
                return view(self, WORD)
            }
            (Ty::Magic(Magic::Block), "prevrandao") if self.since((0, 8, 18)) => {
                return view(self, WORD)
            }
            (Ty::Magic(Magic::Block), "blobbasefee") if self.since((0, 8, 24)) => {
                return view(self, WORD)
            }
            (Ty::Magic(Magic::Tx), "origin") => return view(self, ADDRESS),
            (Ty::Magic(Magic::Tx), "gasprice") => return view(self, WORD),
            (Ty::Magic(Magic::Info(inner)), "max" | "min") if integer(inner) => {
                Some((**inner).clone())
            }
            (Ty::Address { .. }, "balance") => return view(self, WORD),
            (Ty::Address { .. }, "code") => return view(self, Ty::Bytes(Place::Memory)),
            (Ty::Address { .. }, "codehash") => return view(self, Ty::FixedBytes(32)),
            (Ty::Array { .. } | Ty::Bytes(_), "length") => Some(WORD),
            (Ty::FixedBytes(_), "length") => Some(Ty::Uint(8)),
            (Ty::Struct { index, place }, field) => {
                let fields = self.symbols.structs.get(*index).map(|s| &s.fields);
                let found = fields.and_then(|f| f.iter().find(|(name, _)| name == field));
                found.map(|(_, ty)| match ty {
                    Ty::Mapping { .. } => ty.clone(),
                    other => relocated(other, *place),
                })
            }
            _ => None,
        };
        if found.is_none() {
            let message = format!(
                "Member \"{name}\" not found or not visible after argument-dependent lookup in {}.",
                self.shown(&ty)
            );
            self.fault(span, message);
        }
        found
    }

    fn index(&mut self, base: &Expr, index: Option<&Expr>, span: Span) -> Typed {
        let ty = self.ty(base)?;
        let Some(index) = index else {
            return self.refuse(span, "Index expression cannot be omitted.");
        };
        let at = self.ty(index)?;
        let within = |limit: U256| match &at {
            Ty::Number(n) => n.size < limit,
            _ => true,
        };
        let (wanted, found, bound) = match &ty {
            Ty::Mapping { key, value } => ((**key).clone(), (**value).clone(), None),
            Ty::Array {
                item,
                length,
                place,
            } => {
                let item = match **item {
                    Ty::Mapping { .. } => (**item).clone(),
                    _ => relocated(item, *place),
                };
                (WORD, item, *length)
            }
            Ty::Bytes(_) => (WORD, Ty::FixedBytes(1), None),
            Ty::FixedBytes(bytes) => (WORD, Ty::FixedBytes(1), Some(U256::from(*bytes))),
            _ => {
                let message = format!(
                    "Indexed expression has to be a type, mapping or array (is {})",
                    self.shown(&ty)
                );
                return self.refuse(span, message);
            }
        };
        let key_fits = match &wanted {
            Ty::Bytes(_) | Ty::Text(_) => self.implicit(&at, &relocated(&wanted, Place::Memory)),
            _ => self.implicit(&at, &wanted),
        };
        if !key_fits {
            let message = format!(
                "Type {} is not implicitly convertible to expected type {}.",
                self.shown(&at),
                self.shown(&wanted)
            );
            return self.refuse(index.span, message);
        }
        if !bound.is_none_or(within) {
            return self.refuse(index.span, "Out of bounds array access.");
        }
        Some(found)
    }

    // Whether the place an expression names can be written, and the kind of place it is.
    fn target(&mut self, e: &Expr) -> Option<Place> {
        match &e.kind {
            ExprKind::Name(name) => {
                // Writing a local changes no slot, even where it points at one.
                if self.local(name).is_some() {
                    return Some(Place::Memory);
                }
                match self.symbols.variables.get(name).map(|v| v.constant) {
                    Some(false) => Some(Place::Storage),
                    Some(true) => self.refuse(e.span, "Cannot assign to a constant variable."),
                    None => self.refuse(e.span, "Expression has to be an lvalue."),
                }
            }
            ExprKind::Index(base, _) | ExprKind::Member(base, _) => {
                let length = matches!(&e.kind, ExprKind::Member(_, name) if name == "length");
                let ty = self.ty(base)?;
                let listed = matches!(ty, Ty::Array { .. } | Ty::Bytes(_));
                match place_of(&ty) {
                    _ if length && listed => self.refuse(
                        e.span,
                        "Member \"length\" is read-only and cannot be used to resize arrays.",
                    ),
                    Some(Place::Calldata) => self.refuse(e.span, "Calldata arrays are read-only."),
                    Some(place) => Some(place),
                    None => self.refuse(e.span, "Expression has to be an lvalue."),
                }
            }
            _ => self.refuse(e.span, "Expression has to be an lvalue."),
        }
    }

    fn written(&mut self, e: &Expr) -> Option<()> {
        if self.target(e)? == Place::Storage {
            self.need(Mutability::Nonpayable, e.span);
        }
        Some(())
    }

    fn fits(&mut self, from: &Ty, to: &Ty, span: Span) -> Option<()> {
        if self.implicit(from, to) {
            return Some(());
        }
        let message = format!(
            "Type {} is not implicitly convertible to expected type {}.",
            self.shown(from),
            self.shown(to)
        );
        self.refuse(span, message)
    }

    // A value stored into a slot is copied there, from wherever it lies.
    fn stored(&mut self, from: &Ty, to: &Ty, to_slot: bool, span: Span) -> Option<()> {
        let copied = to_slot && place_of(to).is_some() && !matches!(to, Ty::Mapping { .. });
        match copied {
            true => self.fits(from, &relocated(to, Place::Memory), span),
            false => self.fits(from, to, span),
        }
    }

    fn assign(&mut self, op: &str, left: &Expr, right: &Expr, span: Span) -> Typed {
        if let ExprKind::Tuple(parts) = &left.kind {
            let from = self.ty(right)?;
            let Ty::Tuple(values) = &from else {
                return self.refuse(span, "Different number of components on the two sides.");
            };
            if op != "=" || values.len() != parts.len() {
                return self.refuse(span, "Different number of components on the two sides.");
            }
            for (part, value) in parts.iter().zip(values) {
                let Some(part) = part else {
                    continue;
                };
                self.stored_to(part, value, part.span)?;
            }
            return Some(void());
        }
        let from = self.ty(right)?;
        if op == "=" {
            return self.stored_to(left, &from, right.span);
        }
        let to = self.ty(left)?;
        self.written(left)?;
        let result = self.binary(op.trim_end_matches('='), &to, &from, span)?;
        if result != to {
            let message = format!(
                "Operator {op} not compatible with types {} and {}.",
                self.shown(&to),
                self.shown(&from)
            );
            return self.refuse(span, message);
        }
        Some(to)
    }

    fn stored_to(&mut self, target: &Expr, from: &Ty, span: Span) -> Typed {
        let to = self.ty(target)?;
        let slot = self.target(target)? == Place::Storage;
        self.written(target)?;
        if matches!(to, Ty::Mapping { .. }) {
            return self.refuse(target.span, "Mappings cannot be assigned to.");
        }
        self.stored(from, &to, slot, span)?;
        Some(to)
    }

    fn arguments(&mut self, args: &[Expr], params: &[Ty], span: Span) -> Option<()> {
        if args.len() != params.len() {
            let message = format!(
                "Wrong argument count for function call: {} arguments given but expected {}.",
                args.len(),
                params.len()
            );
            return self.refuse(span, message);
        }
        for (arg, param) in args.iter().zip(params) {
            let from = self.ty(arg)?;
            self.fits(&from, param, arg.span)?;
        }
        Some(())
    }

    fn results(returns: &[Ty]) -> Ty {
        match returns {
            [only] => only.clone(),
            many => Ty::Tuple(many.to_vec()),
        }
    }

    fn encodable(&mut self, args: &[Expr], packed: bool) -> Option<()> {
        for arg in args {
            let ty = self.ty(arg)?;
            let literal = matches!(ty, Ty::Number(_));
            if packed && literal {
                return self.refuse(arg.span, "Cannot perform packed encoding for a literal.");
            }
            let plain = match self.mobile(&ty) {
                Some(Ty::Mapping { .. }) | None => false,
                Some(Ty::Array { item, .. }) => !matches!(*item, Ty::Mapping { .. }),
                Some(_) => true,
            };
            if !plain {
                return self.refuse(arg.span, "This type cannot be encoded.");
            }
        }
        Some(())
    }

    fn overloaded(&mut self, kinds: &[Vec<Ty>], args: &[Expr], span: Span) -> Option<()> {
        let counted: Vec<&Vec<Ty>> = kinds.iter().filter(|k| k.len() == args.len()).collect();
        match counted.as_slice() {
            [only] => self.arguments(args, only, span),
            [] => self.refuse(span, "Wrong argument count for function call."),
            _ => self.refuse(
                span,
                "No unique declaration found after argument-dependent lookup.",
            ),
        }
    }

    fn converted(&mut self, to: Ty, args: &[Expr], span: Span) -> Typed {
        let [arg] = args else {
            return self.refuse(
                span,
                "Exactly one argument expected for explicit type conversion.",
            );
        };
        let from = self.ty(arg)?;
        if !self.explicit(&from, &to) {
            let message = format!(
                "Explicit type conversion not allowed from \"{}\" to \"{}\".",
                self.shown(&from),
                self.shown(&to)
            );
            return self.refuse(span, message);
        }
        let place = place_of(&from).unwrap_or(Place::Memory);
        Some(match to {
            Ty::Bytes(_) | Ty::Text(_) => relocated(&to, place),
            other => other,
        })
    }

    fn outside_call(
        &mut self,
        on: &Ty,
        name: &str,
        args: &[Expr],
        options: &[(String, Expr)],
        span: Span,
    ) -> Typed {
        let allowed = |names: &[&str]| options.iter().all(|(o, _)| names.contains(&o.as_str()));
        for (_, value) in options {
            let given = self.ty(value)?;
            self.fits(&given, &WORD, value.span)?;
        }
        let low_level = Ty::Tuple(vec![Ty::Bool, Ty::Bytes(Place::Memory)]);
        let bytes = [Ty::Bytes(Place::Memory)];
        match (on, name) {
            (Ty::Address { .. }, "call") if allowed(&["value", "gas"]) => {
                self.arguments(args, &bytes, span)?;
                self.need(Mutability::Nonpayable, span);
                Some(low_level)
            }
            (Ty::Address { .. }, "delegatecall") if allowed(&["gas"]) => {
                self.arguments(args, &bytes, span)?;
                self.need(Mutability::Nonpayable, span);
                Some(low_level)
            }
            (Ty::Address { .. }, "staticcall") if allowed(&["gas"]) => {
                self.arguments(args, &bytes, span)?;
                self.need(Mutability::View, span);
                Some(low_level)
            }
            (Ty::Address { payable: true }, "send" | "transfer") if options.is_empty() => {
                self.arguments(args, &[WORD], span)?;
                self.need(Mutability::Nonpayable, span);
                Some(if name == "send" { Ty::Bool } else { void() })
            }
            (Ty::Address { payable: false }, "send" | "transfer") => self.refuse(
                span,
                "\"send\" and \"transfer\" are only available for objects of type \"address \
                 payable\", not \"address\".",
            ),
            (Ty::Contract(index), _) if *index != self.this => {
                let functions = self.symbols.contracts.get(*index).map(|c| &c.1);
                let found = functions
                    .and_then(|f| f.get(name))
                    .cloned()
                    .unwrap_or_default();
                let [callable] = found.as_slice() else {
                    return self.refuse(span, "Member not found or not unique in the contract.");
                };
                let paid = options.iter().any(|(o, _)| o == "value");
                if !allowed(&["value", "gas"])
                    || (paid && callable.mutability != Mutability::Payable)
                {
                    return self.refuse(span, "Cannot set this option on the function called.");
                }
                // Arguments to another contract are encoded, from wherever they lie.
                let params: Vec<Ty> = callable
                    .params
                    .iter()
                    .map(|p| relocated(p, Place::Memory))
                    .collect();
                self.arguments(args, &params, span)?;
                let reads = callable.mutability <= Mutability::View && !paid;
                self.need(
                    if reads {
                        Mutability::View
                    } else {
                        Mutability::Nonpayable
                    },
                    span,
                );
                let returns: Vec<Ty> = callable
                    .returns
                    .iter()
                    .map(|r| relocated(r, Place::Memory))
                    .collect();
                Some(Self::results(&returns))
            }
            _ => {
                let message = format!(
                    "Member \"{name}\" not found or not visible after argument-dependent lookup \
                     in {}.",
                    self.shown(on)
                );
                self.refuse(span, message)
            }
        }
    }

    fn member_call(
        &mut self,
        base: &Expr,
        name: &str,
        args: &[Expr],
        options: &[(String, Expr)],
        span: Span,
    ) -> Typed {
        if let ExprKind::Type(TypeName::Elementary(word)) = &base.kind {
            let (item, joined) = match (word.as_str(), name) {
                ("bytes", "concat") if self.since((0, 8, 4)) => (None, Ty::Bytes(Place::Memory)),
                ("string", "concat") if self.since((0, 8, 12)) => {
                    (Some(Ty::Text(Place::Memory)), Ty::Text(Place::Memory))
                }
                _ => return self.refuse(span, "Member not found in this type."),
            };
            for arg in args {
                let ty = self.ty(arg)?;
                let fits = match &item {
                    Some(item) => self.implicit(&ty, item),
                    None => matches!(ty, Ty::Bytes(_) | Ty::FixedBytes(_) | Ty::Quoted(_)),
                };
                if !fits {
                    return self.refuse(arg.span, "Invalid type for argument in the concat call.");
                }
            }
            return Some(joined);
        }
        let on = self.ty(base)?;
        match (&on, name) {
            (Ty::Magic(Magic::Abi), "encode") => {
                self.encodable(args, false)?;
                Some(Ty::Bytes(Place::Memory))
            }
            (Ty::Magic(Magic::Abi), "encodePacked") => {
                self.encodable(args, true)?;
                Some(Ty::Bytes(Place::Memory))
            }
            (Ty::Magic(Magic::Abi), "encodeWithSelector" | "encodeWithSignature") => {
                let Some((first, rest)) = args.split_first() else {
                    return self.refuse(span, "Need at least 1 argument for function call.");
                };
                let head = self.ty(first)?;
                let wanted = match name {
                    "encodeWithSelector" => Ty::FixedBytes(4),
                    _ => Ty::Text(Place::Memory),
                };
                self.fits(&head, &wanted, first.span)?;
                self.encodable(rest, false)?;
                Some(Ty::Bytes(Place::Memory))
            }
            (Ty::Magic(Magic::Abi), "decode") => {
                let [data, kinds] = args else {
                    return self.refuse(span, "This function takes two arguments.");
                };
                let from = self.ty(data)?;
                if !matches!(from, Ty::Bytes(Place::Memory | Place::Calldata)) {
                    return self.refuse(
                        data.span,
                        "The first argument to \"abi.decode\" must be bytes.",
                    );
                }
                let listed = match &kinds.kind {
                    ExprKind::Tuple(parts) => parts.iter().flatten().collect(),
                    _ => vec![kinds],
                };
                let mut decoded = Vec::new();
                for kind in listed {
                    decoded.push(self.type_named(kind)?);
                }
                Some(Self::results(&decoded))
            }
            (
                Ty::Array {
                    item,
                    length: None,
                    place: Place::Storage,
                },
                "push",
            ) => {
                self.need(Mutability::Nonpayable, span);
                let item = match **item {
                    Ty::Mapping { .. } => (**item).clone(),
                    _ => relocated(item, Place::Storage),
                };
                match args {
                    [] => Some(item),
                    [arg] => {
                        let from = self.ty(arg)?;
                        self.stored(&from, &item, true, arg.span)?;
                        Some(void())
                    }
                    _ => self.refuse(span, "Wrong argument count for function call."),
                }
            }
            (Ty::Bytes(Place::Storage), "push") => {
                self.need(Mutability::Nonpayable, span);
                match args {
                    [] => Some(Ty::FixedBytes(1)),
                    [arg] => {
                        let from = self.ty(arg)?;
                        self.fits(&from, &Ty::FixedBytes(1), arg.span)?;
                        Some(void())
                    }
                    _ => self.refuse(span, "Wrong argument count for function call."),
                }
            }
            (
                Ty::Array {
                    length: None,
                    place: Place::Storage,
                    ..
                }
                | Ty::Bytes(Place::Storage),
                "pop",
            ) => {
                self.need(Mutability::Nonpayable, span);
                self.arguments(args, &[], span)?;
                Some(void())
            }
            _ => self.outside_call(&on, name, args, options, span),
        }
    }

    fn built_in(&mut self, name: &str, args: &[Expr], span: Span) -> Option<Typed> {
        let word32 = Ty::FixedBytes(32);
        let bytes = [Ty::Bytes(Place::Memory)];
        let (params, result, needs): (&[Ty], Ty, Mutability) = match name {
            "require" => {
                let [test, reason @ ..] = args else {
                    return Some(self.refuse(span, "Wrong argument count for function call."));
                };
                let found = self
                    .ty(test)
                    .and_then(|t| self.fits(&t, &Ty::Bool, test.span));
                let said = match reason {
                    [] => Some(()),
                    [reason] => self
                        .ty(reason)
                        .and_then(|t| self.fits(&t, &Ty::Text(Place::Memory), reason.span)),
                    _ => self.refuse(span, "Wrong argument count for function call."),
                };
                return Some(found.and(said).map(|()| void()));
            }
            "assert" => (&[Ty::Bool], void(), Mutability::Pure),
            "revert" if args.is_empty() => (&[], void(), Mutability::Pure),
            "revert" => (&[Ty::Text(Place::Memory)], void(), Mutability::Pure),
            "keccak256" | "sha256" => (&bytes, word32, Mutability::Pure),
            "ripemd160" => (&bytes, Ty::FixedBytes(20), Mutability::Pure),
            "ecrecover" => (
                &[
                    Ty::FixedBytes(32),
                    Ty::Uint(8),
                    Ty::FixedBytes(32),
                    Ty::FixedBytes(32),
                ],
                ADDRESS,
                Mutability::Pure,
            ),
            "addmod" | "mulmod" => (&[WORD, WORD, WORD], WORD, Mutability::Pure),
            "blockhash" => (&[WORD], word32, Mutability::View),
            "blobhash" if self.since((0, 8, 24)) => (&[WORD], word32, Mutability::View),
            "gasleft" => (&[], WORD, Mutability::View),
            "selfdestruct" => (
                &[Ty::Address { payable: true }],
                void(),
                Mutability::Nonpayable,
            ),
            _ => return None,
        };
        let params = params.to_vec();
        self.need(needs, span);
        if self.arguments(args, &params, span).is_none() {
            return Some(None);
        }
        // A compiler refuses a modulus it can read to be nothing.
        let modulus = args.get(2).filter(|_| matches!(name, "addmod" | "mulmod"));
        let nothing = modulus.and_then(|m| self.ty(m));
        if matches!(nothing, Some(Ty::Number(number)) if number.size.is_zero()) {
            return Some(self.refuse(span, "Arithmetic modulo zero."));
        }
        Some(Some(result))
    }

    fn named_call(&mut self, name: &str, args: &[Expr], names: &[String], span: Span) -> Typed {
        if self.local(name).is_some() || self.symbols.variables.contains_key(name) {
            return self.refuse(span, "Type is not callable.");
        }
        if !names.is_empty() {
            return self.refuse(span, "A call with named arguments is not followed.");
        }
        if let Some(found) = self.built_in(name, args, span) {
            return found;
        }
        if let Some(callables) = self.symbols.functions.get(name).cloned() {
            let mut given = Vec::new();
            for arg in args {
                given.push(self.ty(arg)?);
            }
            let taken = |c: &&Callable| {
                c.visibility != Visibility::External
                    && c.params.len() == given.len()
                    && given
                        .iter()
                        .zip(&c.params)
                        .all(|(from, to)| self.implicit(from, to))
            };
            let fitting: Vec<&Callable> = callables.iter().filter(taken).collect();
            let [callable] = fitting.as_slice() else {
                let inside = callables
                    .iter()
                    .any(|c| c.visibility != Visibility::External);
                let message = match inside {
                    true => "No matching declaration found after argument-dependent lookup.",
                    false => "Undeclared identifier.",
                };
                return self.refuse(span, message);
            };
            let needs = callable.mutability.min(Mutability::Nonpayable);
            let returns = Self::results(&callable.returns);
            self.need(needs, span);
            return Some(returns);
        }
        if let Some(index) = self.symbols.structs.iter().position(|s| s.name == name) {
            let fields = self.symbols.structs[index].fields.iter();
            let plain = fields.filter(|(_, ty)| !matches!(ty, Ty::Mapping { .. }));
            let params: Vec<Ty> = plain.map(|(_, ty)| relocated(ty, Place::Memory)).collect();
            self.arguments(args, &params, span)?;
            let place = Place::Memory;
            return Some(Ty::Struct { index, place });
        }
        if let Some(index) = self.symbols.contracts.iter().position(|c| c.0 == name) {
            return self.converted(Ty::Contract(index), args, span);
        }
        self.refuse(span, "Undeclared identifier.")
    }

    fn created(&mut self, name: &TypeName, args: &[Expr], span: Span) -> Typed {
        let made = self.resolve(name, Place::Memory, span)?;
        let sized = matches!(
            made,
            Ty::Bytes(_) | Ty::Text(_) | Ty::Array { length: None, .. }
        );
        if !sized {
            return self.refuse(
                span,
                "Only arrays, bytes and strings are made this way here.",
            );
        }
        self.arguments(args, &[WORD], span)?;
        Some(made)
    }

    fn call(&mut self, callee: &Expr, args: &[Expr], names: &[String], span: Span) -> Typed {
        let (callee, options) = match &callee.kind {
            ExprKind::Options(inner, options) => (&**inner, options.as_slice()),
            _ => (callee, &[][..]),
        };
        match &callee.kind {
            ExprKind::Member(base, name) => self.member_call(base, name, args, options, span),
            _ if !options.is_empty() => self.refuse(span, "Options are only for outside calls."),
            ExprKind::Type(name) => {
                let to = self.resolve(name, Place::Memory, callee.span)?;
                self.converted(to, args, span)
            }
            ExprKind::Name(name) => self.named_call(name, args, names, span),
            ExprKind::New(name) => self.created(name, args, span),
            _ => self.refuse(span, "Type is not callable."),
        }
    }

    fn unary(&mut self, op: &str, operand: &Expr, span: Span) -> Typed {
        if op == "delete" {
            self.ty(operand)?;
            self.written(operand)?;
            return Some(void());
        }
        let ty = self.ty(operand)?;
        let found = match (op, &ty) {
            ("!", Ty::Bool) => Some(Ty::Bool),
            ("-", Ty::Number(number)) => Some(Ty::Number(number.negated())),
            ("-", Ty::Int(_)) => Some(ty.clone()),
            ("~", Ty::Uint(_) | Ty::Int(_) | Ty::FixedBytes(_)) => Some(ty.clone()),
            ("~", Ty::Number(number)) => {
                let below = number.sum(Number::of(U256::ONE)).map(Number::negated);
                below.map(Ty::Number)
            }
            ("++" | "--", Ty::Uint(_) | Ty::Int(_)) => {
                self.written(operand)?;
                Some(ty.clone())
            }
            _ => None,
        };
        if found.is_none() {
            let message = format!(
                "Built-in unary operator {op} cannot be applied to type {}.",
                self.shown(&ty)
            );
            self.fault(span, message);
        }
        found
    }

    fn ty(&mut self, e: &Expr) -> Typed {
        match &e.kind {
            ExprKind::Number { digits, unit } => match literal(digits, unit.as_deref()) {
                Ok(ty) => Some(ty),
                Err(message) => self.refuse(e.span, message),
            },
            ExprKind::Text { raw, kind } => match quoted(raw, *kind) {
                Ok(quoted) => Some(Ty::Quoted(quoted)),
                Err(message) => self.refuse(e.span, message),
            },
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Name(name) => self.name(name, e.span),
            ExprKind::Type(_) | ExprKind::New(_) => {
                self.refuse(e.span, "A type is no value on its own.")
            }
            ExprKind::TypeOf(name) => {
                let inner = self.resolve(name, Place::Memory, e.span)?;
                Some(Ty::Magic(Magic::Info(Box::new(inner))))
            }
            ExprKind::Member(base, name) => self.member(base, name, e.span),
            ExprKind::Index(base, index) => self.index(base, index.as_deref(), e.span),
            ExprKind::Slice { base, from, to } => {
                let ty = self.ty(base)?;
                for bound in [from, to].into_iter().flatten() {
                    let at = self.ty(bound)?;
                    self.fits(&at, &WORD, bound.span)?;
                }
                let sliced = matches!(
                    ty,
                    Ty::Bytes(Place::Calldata)
                        | Ty::Array {
                            length: None,
                            place: Place::Calldata,
                            ..
                        }
                );
                match sliced {
                    true => Some(ty),
                    false => self.refuse(e.span, "Index range access is only for calldata arrays."),
                }
            }
            ExprKind::Call {
                callee,
                args,
                names,
            } => self.call(callee, args, names, e.span),
            ExprKind::Options(..) => self.refuse(e.span, "Options are only for outside calls."),
            ExprKind::Unary { op, operand, .. } => self.unary(op, operand, e.span),
            ExprKind::Binary { op, left, right } => {
                let (left, right) = (self.ty(left), self.ty(right));
                self.binary(op, &left?, &right?, e.span)
            }
            ExprKind::Assign { op, left, right } => self.assign(op, left, right, e.span),
            ExprKind::Conditional { test, yes, no } => {
                let tested = self
                    .ty(test)
                    .and_then(|t| self.fits(&t, &Ty::Bool, test.span));
                let (yes, no) = (self.ty(yes), self.ty(no));
                let (yes, no) = (yes?, no?);
                tested?;
                let shared = self.mobile(&yes).zip(self.mobile(&no));
                let shared = shared.and_then(|(yes, no)| self.common(&yes, &no));
                match shared {
                    Some(shared) => Some(shared),
                    None => self.refuse(e.span, "True and false expression have no common type."),
                }
            }
            ExprKind::Tuple(parts) => {
                let mut found = Vec::new();
                for part in parts {
                    match part {
                        Some(part) => found.push(self.ty(part)?),
                        None => return self.refuse(e.span, "Tuple component cannot be empty."),
                    }
                }
                Some(Ty::Tuple(found))
            }
        }
    }
}

fn outward(visibility: Visibility) -> bool {
    matches!(visibility, Visibility::External | Visibility::Public)
}

impl Checker<'_> {
    fn assembly(&mut self, span: Span) {
        let Some(text) = self.source.get(span.from..span.to) else {
            return;
        };
        let words = syntax::assembly_words(text);
        let at = |i: usize| words.get(i).map_or("", |(_, w)| *w);
        let own = syntax::assembly_declared(&words);
        let outside = |name: &&str| {
            let symbols = &self.symbols;
            self.local(name).is_some()
                || symbols.variables.contains_key(*name)
                || symbols.functions.contains_key(*name)
                || symbols.events.contains_key(*name)
                || symbols.errors.contains_key(*name)
                || symbols.modifiers.contains_key(*name)
                || symbols.structs.iter().any(|s| s.name == **name)
        };
        if own.iter().any(outside) {
            let message =
                "This declaration shadows a declaration outside the inline assembly block.";
            self.fault(span, message);
        }
        let numeric = |w: &str| w.starts_with(|c: char| c.is_ascii_digit());
        for (i, (offset, word)) in words.iter().enumerate() {
            let place = Span {
                from: span.from + offset,
                to: span.from + offset + word.len(),
            };
            let symbol =
                !word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_' || c == '$');
            if symbol || numeric(word) || YUL_WORDS.contains(word) || own.contains(word) {
                continue;
            }
            if *word == "hex" || (i == 0 && *word == "assembly") {
                continue;
            }
            if at(i + 1) == "(" {
                let early = CANCUN.contains(word) && !self.since((0, 8, 25));
                let late = (*word == "prevrandao" && !self.since((0, 8, 18)))
                    || (*word == "basefee" && !self.since((0, 8, 7)));
                if YUL_WRITES.contains(word) {
                    self.need(Mutability::Nonpayable, place);
                } else if YUL_READS.contains(word) {
                    self.need(Mutability::View, place);
                } else if !YUL_PURE.contains(word) {
                    self.fault(place, "Function not found in assembly.");
                }
                if early || late {
                    self.fault(place, "The instruction is not available in this version.");
                }
                continue;
            }
            let (base, part) = word.split_once('.').unwrap_or((word, ""));
            let local = self.local(base).cloned();
            let stated = self.symbols.variables.get(base).map(|v| v.constant);
            let reached = match (&local, stated, part) {
                (Some(ty), _, "") => place_of(ty).is_none_or(|p| p == Place::Memory),
                (Some(ty), _, "offset" | "length") => place_of(ty) == Some(Place::Calldata),
                (Some(ty), _, "slot") => place_of(ty) == Some(Place::Storage),
                (None, Some(true), "") => at(i + 1) != ":=",
                (None, Some(false), "slot" | "offset") => true,
                _ => false,
            };
            if !reached {
                self.fault(place, "Identifier not found or not reachable in assembly.");
            }
        }
    }

    fn scoped(&mut self, body: &[Stmt]) {
        self.scopes.push(HashMap::new());
        for statement in body {
            self.statement(statement);
        }
        self.scopes.pop();
    }

    fn tested(&mut self, test: &Expr) {
        if let Some(ty) = self.ty(test) {
            self.fits(&ty, &Ty::Bool, test.span);
        }
    }

    fn nested(&mut self, statement: &Stmt) {
        if matches!(statement.kind, StmtKind::Declare { .. }) {
            self.fault(
                statement.span,
                "Variable declarations can only be used inside blocks.",
            );
        }
        self.scopes.push(HashMap::new());
        self.statement(statement);
        self.scopes.pop();
    }

    fn looped(&mut self, body: &Stmt) {
        self.context.loops += 1;
        self.nested(body);
        self.context.loops -= 1;
    }

    fn declared(&mut self, vars: &[Option<Param>], init: Option<&Expr>, span: Span) -> Option<()> {
        let given = match init {
            Some(init) => Some(self.ty(init)?),
            None => None,
        };
        let mut found = Vec::new();
        for var in vars.iter().flatten() {
            let ty = self.placed(var, None)?;
            let points = matches!(place_of(&ty), Some(Place::Storage | Place::Calldata));
            if points && init.is_none() {
                return self.refuse(
                    var.span,
                    "A variable that points at data has to be given some.",
                );
            }
            found.push((var, ty));
        }
        let values = match (given, vars) {
            (None, _) => Vec::new(),
            (Some(only), [_]) => vec![only],
            (Some(Ty::Tuple(parts)), _) if parts.len() == vars.len() => parts,
            _ => return self.refuse(span, "Different number of components on the two sides."),
        };
        let kept = vars.iter().zip(values).filter(|(var, _)| var.is_some());
        for ((var, ty), (_, value)) in found.iter().zip(kept) {
            self.fits(&value, ty, var.span)?;
        }
        for (var, ty) in found {
            let name = var.name.as_deref().unwrap_or_default();
            self.declare(name, ty, var.span);
        }
        Some(())
    }

    fn returned(&mut self, value: Option<&Expr>, span: Span) -> Option<()> {
        let returns = self.context.returns.clone();
        let Some(value) = value else {
            // The printer names no value a function gives back, so none is given by
            // leaving.
            return match self.context.modifier || returns.is_empty() {
                true => Some(()),
                false => self.refuse(span, "Return arguments required."),
            };
        };
        if self.context.modifier || returns.is_empty() {
            return self.refuse(span, "Return arguments not allowed.");
        }
        let given = self.ty(value)?;
        let wanted = Self::results(&returns);
        if self.implicit(&given, &wanted) {
            return Some(());
        }
        let message = format!(
            "Return argument type {} is not implicitly convertible to expected type (type of \
             first return variable) {}.",
            self.shown(&given),
            self.shown(&wanted)
        );
        self.refuse(value.span, message)
    }

    fn raised(&mut self, raised: &Expr, emitted: bool) -> Option<()> {
        let ExprKind::Call { callee, args, .. } = &raised.kind else {
            return self.refuse(raised.span, "Expected an event or an error invocation.");
        };
        let ExprKind::Name(name) = &callee.kind else {
            return self.refuse(raised.span, "Expected an event or an error invocation.");
        };
        let declared = match emitted {
            true => self.symbols.events.get(name),
            false => self
                .symbols
                .errors
                .get(name)
                .filter(|_| self.since((0, 8, 4))),
        };
        let Some(kinds) = declared.cloned() else {
            return self.refuse(callee.span, "Undeclared identifier.");
        };
        if emitted {
            self.need(Mutability::Nonpayable, raised.span);
        }
        self.overloaded(&kinds, args, raised.span)
    }

    fn statement(&mut self, statement: &Stmt) {
        let span = statement.span;
        match &statement.kind {
            StmtKind::Block { unchecked, body } => {
                let was = self.context.unchecked;
                if *unchecked && was {
                    self.fault(span, "\"unchecked\" blocks cannot be nested.");
                }
                self.context.unchecked |= *unchecked;
                self.scoped(body);
                self.context.unchecked = was;
            }
            StmtKind::Declare { vars, init } => {
                self.declared(vars, init.as_ref(), span);
            }
            StmtKind::Expr(e) => {
                self.ty(e);
            }
            StmtKind::If {
                test,
                then,
                otherwise,
            } => {
                self.tested(test);
                self.nested(then);
                if let Some(otherwise) = otherwise {
                    self.nested(otherwise);
                }
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                self.tested(test);
                self.looped(body);
            }
            StmtKind::For {
                init,
                test,
                step,
                body,
            } => {
                self.scopes.push(HashMap::new());
                if let Some(init) = init {
                    self.statement(init);
                }
                if let Some(test) = test {
                    self.tested(test);
                }
                if let Some(step) = step {
                    self.ty(step);
                }
                self.looped(body);
                self.scopes.pop();
            }
            StmtKind::Return(value) => {
                self.returned(value.as_ref(), span);
            }
            StmtKind::Break | StmtKind::Continue => {
                if self.context.loops == 0 {
                    self.fault(span, "\"break\" and \"continue\" have to be in a loop.");
                }
            }
            StmtKind::Emit(event) => {
                self.raised(event, true);
            }
            StmtKind::Revert(error) => {
                self.raised(error, false);
            }
            // The code of the contract itself, as this program writes it, is not read again.
            StmtKind::Assembly if self.context.own_code => {}
            StmtKind::Assembly => self.assembly(span),
            StmtKind::Placeholder => {
                if !self.context.modifier {
                    self.fault(span, "Placeholder is only allowed in modifiers.");
                }
            }
        }
    }

    fn header(&mut self, f: &Function, interface: bool) -> Option<Callable> {
        let outward = f.visibility.is_some_and(outward);
        let placed = |c: &mut Self, list: &[Param]| -> Option<Vec<Ty>> {
            let mut found = Vec::new();
            for param in list {
                let ty = c.placed(param, None)?;
                let stored = place_of(&ty) == Some(Place::Storage);
                if stored && outward {
                    return c.refuse(
                        param.span,
                        "Data location must be \"memory\" or \"calldata\" for a parameter of a \
                         function that is called from outside.",
                    );
                }
                found.push(ty);
            }
            Some(found)
        };
        let params = placed(self, &f.params)?;
        let returns = placed(self, &f.returns)?;
        let payable = f.mutability == Mutability::Payable;
        let message = match (f.kind, f.visibility) {
            (FunctionKind::Function, None) => "No visibility specified.",
            (FunctionKind::Function, Some(v)) if interface && v != Visibility::External => {
                "Functions in interfaces must be declared external."
            }
            (FunctionKind::Function, Some(Visibility::Internal | Visibility::Private))
                if payable =>
            {
                "\"internal\" and \"private\" functions cannot be payable."
            }
            (FunctionKind::Fallback | FunctionKind::Receive, v)
                if v != Some(Visibility::External) =>
            {
                "Fallback and receive functions must be defined as \"external\"."
            }
            (FunctionKind::Receive, _) if !payable || !params.is_empty() || !returns.is_empty() => {
                "Receive ether function must be payable and take and return nothing."
            }
            (FunctionKind::Fallback, _) if f.mutability < Mutability::Nonpayable => {
                "Fallback function must be payable or non-payable."
            }
            (FunctionKind::Fallback, _) if !params.is_empty() || !returns.is_empty() => {
                "A fallback function with arguments is not followed."
            }
            _ => "",
        };
        if !message.is_empty() {
            return self.refuse(f.head, message);
        }
        Some(Callable {
            params,
            returns,
            visibility: f.visibility.unwrap_or(Visibility::Public),
            mutability: f.mutability,
        })
    }

    fn body(&mut self, f: &Function, callable: &Callable) {
        self.context = Context {
            declared: f.mutability,
            public: outward(callable.visibility),
            returns: callable.returns.clone(),
            modifier: f.kind == FunctionKind::Modifier,
            unchecked: false,
            loops: 0,
            own_code: OWN_CODE.contains(&f.name.as_str()),
        };
        self.reach = Mutability::Pure;
        self.scopes = vec![HashMap::new()];
        let named = f.params.iter().zip(&callable.params);
        for (param, ty) in named.chain(f.returns.iter().zip(&callable.returns)) {
            if let Some(name) = &param.name {
                self.declare(name, ty.clone(), param.span);
            }
        }
        for invoked in &f.modifiers {
            let Some((params, needs)) = self.symbols.modifiers.get(&invoked.name).cloned() else {
                self.fault(invoked.span, "Undeclared identifier.");
                continue;
            };
            if self
                .arguments(&invoked.args, &params, invoked.span)
                .is_some()
            {
                self.need(needs, invoked.span);
            }
        }
        if let Some(body) = &f.body {
            self.scoped(body);
        }
        self.scopes.clear();
    }

    fn getter(&self, ty: &Ty) -> Option<Callable> {
        let (mut params, mut inner) = (Vec::new(), ty);
        loop {
            match inner {
                Ty::Mapping { key, value } => {
                    params.push(relocated(key, Place::Memory));
                    inner = value;
                }
                Ty::Array { item, .. } => {
                    params.push(WORD);
                    inner = item;
                }
                _ => break,
            }
        }
        let plain = |ty: &Ty| value_type(ty) || matches!(ty, Ty::Bytes(_) | Ty::Text(_));
        let returns: Vec<Ty> = match inner {
            Ty::Struct { index, .. } => {
                let fields = self.symbols.structs.get(*index)?.fields.iter();
                let listed = |ty: &&Ty| !matches!(ty, Ty::Mapping { .. } | Ty::Array { .. });
                let kept: Vec<&Ty> = fields.map(|(_, ty)| ty).filter(listed).collect();
                if kept.is_empty() || !kept.iter().all(|ty| plain(ty)) {
                    return None;
                }
                kept.into_iter()
                    .map(|ty| relocated(ty, Place::Memory))
                    .collect()
            }
            other if plain(other) => vec![relocated(other, Place::Memory)],
            _ => return None,
        };
        Some(Callable {
            params,
            returns,
            visibility: Visibility::External,
            mutability: Mutability::View,
        })
    }

    fn signatures(&mut self, list: &[Param], span: Span) -> Option<Vec<Ty>> {
        let mut found = Vec::new();
        for param in list {
            found.push(self.resolve(&param.ty, Place::Memory, span)?);
        }
        Some(found)
    }

    fn unit(&mut self, file: &File, index: usize) {
        let unit = &file.units[index];
        let interface = unit.kind == UnitKind::Interface;
        self.this = index;
        self.symbols.variables.clear();
        self.symbols.functions.clear();
        self.symbols.events.clear();
        self.symbols.errors.clear();
        self.symbols.modifiers.clear();
        let mut taken: HashMap<String, &str> = HashMap::new();
        let mut claim = |c: &mut Self, name: &str, kind: &'static str, span: Span| {
            let other = taken.insert(name.to_string(), kind);
            let clash =
                other.is_some_and(|other| other != kind || !matches!(kind, "function" | "event"));
            if clash || name == unit.name {
                c.fault(span, "Identifier already declared.");
            }
        };
        let mut headers: Vec<(&Function, Callable)> = Vec::new();
        for member in &unit.members {
            match member {
                Member::Variable(var) => {
                    claim(self, &var.name, "variable", var.span);
                    let Some(ty) = self.resolve(&var.ty, Place::Storage, var.span) else {
                        continue;
                    };
                    let fixed = var.constant || var.immutable;
                    if fixed && !value_type(&ty) && !matches!(ty, Ty::Bytes(_) | Ty::Text(_)) {
                        self.fault(var.span, "Only a value, bytes or a string can be constant.");
                    }
                    if var.immutable || (var.constant && var.init.is_none()) {
                        self.fault(var.span, "This kind of variable is not followed.");
                    }
                    if var.public {
                        match self.getter(&ty) {
                            Some(getter) => {
                                let made = self.symbols.contracts[index].1.entry(var.name.clone());
                                made.or_default().push(getter);
                            }
                            None => self.fault(var.span, "No getter can be made for this type."),
                        }
                    }
                    let constant = var.constant;
                    let stated = StateVar { ty, constant };
                    self.symbols.variables.insert(var.name.clone(), stated);
                }
                Member::Struct(found) => claim(self, &found.name, "struct", found.span),
                Member::Event(event) => {
                    claim(self, &event.name, "event", event.span);
                    if let Some(kinds) = self.signatures(&event.params, event.span) {
                        let listed = self.symbols.events.entry(event.name.clone());
                        listed.or_default().push(kinds);
                    }
                }
                Member::Error(error) => {
                    claim(self, &error.name, "error", error.span);
                    if let Some(kinds) = self.signatures(&error.params, error.span) {
                        let listed = self.symbols.errors.entry(error.name.clone());
                        listed.or_default().push(kinds);
                    }
                }
                Member::Function(f) => {
                    let kind = match f.kind {
                        FunctionKind::Function => "function",
                        FunctionKind::Modifier => "modifier",
                        _ => "",
                    };
                    if !kind.is_empty() {
                        claim(self, &f.name, kind, f.head);
                    }
                    let Some(callable) = self.header(f, interface) else {
                        continue;
                    };
                    if f.kind == FunctionKind::Function {
                        let twice = |known: &Vec<Callable>| {
                            known.iter().any(|k| {
                                k.params.len() == callable.params.len()
                                    && k.params
                                        .iter()
                                        .zip(&callable.params)
                                        .all(|(a, b)| self.same_shape(a, b))
                            })
                        };
                        if self.symbols.functions.get(&f.name).is_some_and(twice) {
                            self.fault(
                                f.head,
                                "Function with same name and parameter types defined twice.",
                            );
                        }
                        let own = self.symbols.functions.entry(f.name.clone());
                        own.or_default().push(callable.clone());
                        if outward(callable.visibility) {
                            let outward = self.symbols.contracts[index].1.entry(f.name.clone());
                            outward.or_default().push(callable.clone());
                        }
                    }
                    headers.push((f, callable));
                }
            }
        }
        for member in &unit.members {
            let Member::Variable(var) = member else {
                continue;
            };
            let (Some(init), Some(stated)) = (&var.init, self.symbols.variables.get(&var.name))
            else {
                continue;
            };
            let to = stated.ty.clone();
            self.context.declared = match var.constant {
                true => Mutability::Pure,
                false => Mutability::Nonpayable,
            };
            self.context.modifier = false;
            self.scopes = vec![HashMap::new()];
            if let Some(from) = self.ty(init) {
                self.stored(&from, &to, true, init.span);
            }
        }
        let modifiers = headers
            .iter()
            .filter(|(f, _)| f.kind == FunctionKind::Modifier);
        for (f, callable) in modifiers.clone() {
            self.body(f, callable);
            let needs = (callable.params.clone(), self.reach);
            self.symbols.modifiers.insert(f.name.clone(), needs);
        }
        for (f, callable) in headers
            .iter()
            .filter(|(f, _)| f.kind != FunctionKind::Modifier)
        {
            let broken = self
                .faults
                .iter()
                .any(|fault| f.span.holds(fault.span.from));
            if f.body.is_none() && !interface && !broken {
                self.fault(f.head, "A function of a contract has to have a body.");
            }
            if f.body.is_some() && interface {
                self.fault(
                    f.head,
                    "Functions in interfaces cannot have an implementation.",
                );
            }
            self.body(f, callable);
        }
    }

    fn file(&mut self, file: &File) {
        for unit in &file.units {
            self.symbols
                .contracts
                .push((unit.name.clone(), HashMap::new()));
        }
        let all = file.units.iter().flat_map(|u| &u.members);
        let structs: Vec<&syntax::Struct> = all
            .filter_map(|m| match m {
                Member::Struct(found) => Some(found),
                _ => None,
            })
            .collect();
        for found in &structs {
            self.symbols.structs.push(StructInfo {
                name: found.name.clone(),
                fields: Vec::new(),
            });
        }
        for (index, found) in structs.iter().enumerate() {
            let mut fields = Vec::new();
            for field in &found.fields {
                if field.place.is_some() {
                    self.fault(field.span, "A field of a struct has no data location.");
                }
                let name = field.name.clone().unwrap_or_default();
                if let Some(ty) = self.resolve(&field.ty, Place::Storage, field.span) {
                    let own = matches!(ty, Ty::Struct { index: inner, .. } if inner == index);
                    if own || fields.iter().any(|(known, _)| *known == name) {
                        self.fault(
                            field.span,
                            "Identifier already declared or recursive struct.",
                        );
                    }
                    fields.push((name, ty));
                }
            }
            if fields.is_empty() {
                self.fault(found.span, "Defining empty structs is disallowed.");
            }
            self.symbols.structs[index].fields = fields;
        }
        // An interface is read first, as the contract after it calls through it.
        let mut order: Vec<usize> = (0..file.units.len()).collect();
        order.sort_by_key(|i| file.units[*i].kind != UnitKind::Interface);
        for index in order {
            self.unit(file, index);
        }
    }
}

fn version_of(pragmas: &[String]) -> Option<(u32, u32, u32)> {
    let asked = pragmas.iter().find_map(|p| p.strip_prefix("solidity"))?;
    let start = asked.find(|c: char| c.is_ascii_digit())?;
    let digits = asked[start..]
        .split(|c: char| !c.is_ascii_digit() && c != '.')
        .next()?;
    let mut parts = digits.split('.').map(str::parse::<u32>);
    Some((
        parts.next()?.ok()?,
        parts.next()?.ok()?,
        parts.next()?.ok()?,
    ))
}

#[must_use]
pub fn faults(source: &str) -> Vec<Fault> {
    syntax::with_room(|| faults_of(source))
}

fn faults_of(source: &str) -> Vec<Fault> {
    let file = syntax::parse(source);
    let parsed = file.faults.iter().map(|fault| Fault {
        span: fault.span,
        message: fault.message.clone(),
        needs: None,
    });
    let mut checker = Checker {
        source,
        version: version_of(&file.pragmas).unwrap_or((0, 8, 0)),
        symbols: Symbols::default(),
        this: 0,
        faults: parsed.collect(),
        scopes: Vec::new(),
        context: Context {
            declared: Mutability::Nonpayable,
            public: false,
            returns: Vec::new(),
            modifier: false,
            unchecked: false,
            loops: 0,
            own_code: false,
        },
        reach: Mutability::Pure,
    };
    if checker.version < (0, 8, 0) {
        let whole = Span { from: 0, to: 0 };
        checker.fault(whole, "Only the rules of Solidity 0.8 are followed.");
    }
    checker.file(&file);
    let mut found = checker.faults;
    for span in depth::too_deep(&file, source) {
        found.push(Fault {
            span,
            message: "Stack too deep.".to_string(),
            needs: None,
        });
    }
    found.sort_by_key(|fault| (fault.span.from, fault.span.to));
    found.dedup();
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "pragma solidity 0.8.26;\ninterface IToken { function pay(address to, \
                        uint256 amount) external returns (bool); function held(address by) \
                        external view returns (uint256); }\ncontract C {\n    struct Pair { \
                        uint256 first; address second; }\n    uint256 total;\n    uint8 small;\n    \
                        address owner;\n    bytes32 root;\n    bool flag;\n    string label;\n    \
                        uint256[] list;\n    mapping(address => uint256) balances;\n    \
                        mapping(address => Pair) pairs;\n    event Paid(address indexed to, \
                        uint256 amount);\n    error Short(uint256 wanted);\n    modifier \
                        onlyOwner() { require(msg.sender == owner); _; }\n    function \
                        helper(uint256 a) internal pure returns (uint256, bool) { return (a, \
                        true); }\n    function outer() external {}\n";

    fn said(member: &str) -> Vec<String> {
        let source = format!("{HEAD}    {member}\n}}\n");
        faults(&source).into_iter().map(|f| f.message).collect()
    }

    fn in_body(body: &str) -> Vec<String> {
        said(&format!(
            "function f(uint256 a, address b, bytes calldata c) external {{ {body} }}"
        ))
    }

    fn taken(body: &str) {
        assert_eq!(in_body(body), Vec::<String>::new(), "{body}");
    }

    fn refused(body: &str, why: &str) {
        let found = in_body(body);
        assert!(found.iter().any(|m| m.contains(why)), "{body}: {found:?}");
    }

    #[test]
    fn the_text_this_program_prints_is_taken() {
        taken("total = a + 1; small = uint8(a); owner = b; flag = a > 2 && b != address(0);");
        taken("balances[b] += a; pairs[b].first = a; pairs[b].second = msg.sender;");
        taken("list.push(a); list.pop(); uint256 n = list.length; n = list[n - 1];");
        taken("(uint256 x, bool y) = helper(a); if (y) { total = x; } else total = 0;");
        taken("unchecked { total = a * 2 ** 64; } for (uint256 i = 0; i < a; i++) { total += i; }");
        taken("bytes32 h = keccak256(abi.encode(a, b)); root = h; root = bytes32(a);");
        taken("require(a == uint256(uint160(b)), \"no\"); if (a == 0) revert Short(a);");
        taken("emit Paid(b, a); bool ok = IToken(b).pay(msg.sender, a); require(ok);");
        taken("(bool ok, bytes memory out) = b.call{value: a}(c); require(ok); out;");
        taken("payable(b).transfer(a); bool sent = payable(msg.sender).send(1 ether); sent;");
        taken("uint256 x = c.length; bytes1 first = c[0]; bytes4 sel = bytes4(c[0:4]); x; sel; first;");
        taken("Pair memory p = Pair(a, b); pairs[b] = p; Pair storage q = pairs[b]; q.first = 1;");
        taken("uint256 x = a > 1 ? a : 0; x = uint256(a > 1 ? 1 : 0); x = type(uint256).max;");
        taken("int256 s = int256(a); s = -s; uint256 m = uint256(s >> 3); m = ~m; delete total;");
        taken("root = root & 0xff00000000000000000000000000000000000000000000000000000000000000;");
        taken("assembly { let p := mload(64) mstore(p, a) sstore(0, p) }");
        taken("address x = 0x52908400098527886E0F7030069857D2E4169EE7; owner = x;");
        taken(
            "label = \"text\"; bytes memory raw = bytes(label); string memory t = string(raw); t;",
        );
    }

    #[test]
    fn a_name_nothing_declares_is_refused() {
        refused("total = ptr1;", "Undeclared identifier.");
        refused("mem[a] = 1;", "Undeclared identifier.");
        refused("outer();", "Undeclared identifier.");
        refused("uint256 x = x;", "Undeclared identifier.");
        refused("uint256 x; uint256 x;", "Identifier already declared.");
        refused("emit Missing(a);", "Undeclared identifier.");
        refused("assembly { x := a }", "not reachable in assembly");
    }

    #[test]
    fn two_kinds_of_value_do_not_meet_without_a_cast() {
        refused(
            "flag = a == b;",
            "Built-in binary operator == cannot be applied to types uint256 and address.",
        );
        refused(
            "total = a & root;",
            "cannot be applied to types uint256 and bytes32",
        );
        refused("flag = flag == a > 1 ? true : a;", "common type");
        refused(
            "total = flag;",
            "Type bool is not implicitly convertible to expected type uint256.",
        );
        refused(
            "small = a;",
            "Type uint256 is not implicitly convertible to expected type uint8.",
        );
        refused("int256 s = a;", "not implicitly convertible");
        refused("total = a + (-1);", "cannot be applied");
        refused(
            "root = root & 1;",
            "cannot be applied to types bytes32 and int_const 1",
        );
        refused(
            "if (a) {}",
            "not implicitly convertible to expected type bool",
        );
        refused(
            "total = -a;",
            "Built-in unary operator - cannot be applied to type uint256.",
        );
        refused("total = 1 / 0;", "Division by zero.");
        taken("total = a / 0;");
    }

    #[test]
    fn text_nested_deeper_than_a_compiler_follows_is_refused() {
        let nested = format!("{}{}", "if (flag) { ".repeat(3000), "}".repeat(3000));
        refused(&nested, "Maximum recursion depth reached during parsing.");
        let shallow = format!("{}{}", "if (flag) { ".repeat(40), "}".repeat(40));
        taken(&shallow);
        // A compiler stops at 297 of these, at 240 brackets and at 1,200 links.
        let ifs = format!("{}{}", "if (flag) { ".repeat(290), "}".repeat(290));
        let brackets = format!("total = {}a{};", "(".repeat(235), ")".repeat(235));
        let links = format!("total = {}a;", "total = ".repeat(1250));
        let sum = format!("total = a{};", " + a".repeat(1250));
        for deep in [ifs, brackets, links, sum] {
            refused(&deep, "Maximum recursion depth reached during parsing.");
        }
    }

    #[test]
    fn what_a_compiler_refuses_in_a_value_is_refused() {
        let leaves = said(
            "function g(uint256 a) external returns (bool) { if (a > 1) return; return true; }",
        );
        assert!(
            leaves.iter().any(|m| m == "Return arguments required."),
            "{leaves:?}"
        );
        refused("total = mulmod(a, a, 0);", "Arithmetic modulo zero.");
        refused("total = addmod(a, a, 0);", "Arithmetic modulo zero.");
        taken("total = mulmod(a, a, a);");
        refused(
            "total = uint256(uint160(block.coinbase));",
            "Explicit type conversion not allowed",
        );
        taken("total = uint256(uint160(b));");
        refused("uint256 unicode = a;", "Expected");
    }

    #[test]
    fn a_name_declared_in_assembly_may_not_be_one_the_file_declares() {
        let shadows = "This declaration shadows a declaration outside the inline assembly block.";
        refused("assembly { let total := 1 }", shadows);
        refused("assembly { function helper() -> y { y := 1 } }", shadows);
        refused("assembly { let a := 1 }", shadows);
        taken("assembly { let fresh := 1 }");
    }

    #[test]
    fn an_older_compiler_refuses_to_divide_anything_by_a_written_zero() {
        let said = |body: &str| {
            let head = HEAD.replace("0.8.26", "0.8.25");
            let source = format!("{head}    function f(uint256 a) external {{ {body} }}\n}}\n");
            faults(&source)
                .into_iter()
                .map(|f| f.message)
                .collect::<Vec<_>>()
        };
        assert_eq!(said("total = a / 0;"), ["Division by zero."]);
        assert_eq!(said("total = a % 0;"), ["Modulo zero."]);
        assert_eq!(said("total = a / 1;"), Vec::<String>::new());
    }

    #[test]
    fn a_cast_between_two_kinds_and_two_widths_at_once_is_refused() {
        refused(
            "owner = address(a);",
            "Explicit type conversion not allowed from \"uint256\" to \"address\".",
        );
        refused(
            "root = bytes32(small);",
            "Explicit type conversion not allowed",
        );
        refused("int256 s = int256(small);", "from \"uint8\" to \"int256\"");
        refused("total = uint256(flag);", "from \"bool\" to \"uint256\"");
        refused(
            "small = uint8(256);",
            "Explicit type conversion not allowed",
        );
        refused("root = bytes32(1);", "Explicit type conversion not allowed");
        refused(
            "address payable p = payable(a);",
            "Explicit type conversion not allowed",
        );
        taken("owner = address(uint160(a)); root = bytes32(uint256(small)); total = uint256(uint160(b));");
        taken("int256 s = int256(uint256(small)); int8 t = int8(small); s = t; root = bytes32(0);");
    }

    #[test]
    fn a_place_that_cannot_be_written_is_refused() {
        refused("list.length = a;", "Member \"length\" is read-only");
        refused("c[0] = 0x01;", "Calldata arrays are read-only.");
        refused("msg.sender = b;", "Expression has to be an lvalue.");
        refused(
            "total[b] = a;",
            "Indexed expression has to be a type, mapping or array (is uint256)",
        );
        refused("pairs[b].third = a;", "Member \"third\" not found");
        refused("balances = balances;", "Mappings cannot be assigned to.");
        refused(
            "b.transfer(a);",
            "only available for objects of type \"address payable\"",
        );
    }

    #[test]
    fn a_function_is_held_to_what_its_header_says() {
        let header = |words: &str, body: &str| {
            said(&format!(
                "function f(uint256 a) external {words} {{ {body} }}"
            ))
        };
        let needs = |words: &str, body: &str| {
            let source =
                format!("{HEAD}    function f(uint256 a) external {words} {{ {body} }}\n}}\n");
            faults(&source).first().and_then(|fault| fault.needs)
        };
        assert_eq!(needs("pure", "a = total;"), Some(Mutability::View));
        assert_eq!(
            needs("pure", "a = block.timestamp;"),
            Some(Mutability::View)
        );
        assert_eq!(needs("view", "total = a;"), Some(Mutability::Nonpayable));
        assert_eq!(
            needs("view", "emit Paid(msg.sender, a);"),
            Some(Mutability::Nonpayable)
        );
        assert_eq!(needs("", "a = msg.value;"), Some(Mutability::Payable));
        assert_eq!(needs("pure onlyOwner", ""), Some(Mutability::View));
        assert_eq!(
            needs("view", "assembly { sstore(0, a) }"),
            Some(Mutability::Nonpayable)
        );
        assert_eq!(
            header("payable", "a = msg.value; total = a;"),
            Vec::<String>::new()
        );
        assert_eq!(
            header("pure", "a = uint256(bytes32(msg.sig));"),
            Vec::<String>::new()
        );
        assert_eq!(
            header("view returns (uint256)", "return total + a;"),
            Vec::<String>::new()
        );
        let wrong = header("view returns (uint256)", "return flag;");
        assert!(
            wrong[0].starts_with("Return argument type bool"),
            "{wrong:?}"
        );
        let many = header("pure returns (uint256)", "return (a, a);");
        assert!(many[0].starts_with("Return argument type"), "{many:?}");
    }

    #[test]
    fn a_declaration_that_is_no_solidity_is_refused() {
        let refused = |member: &str, why: &str| {
            let found = said(member);
            assert!(found.iter().any(|m| m.contains(why)), "{member}: {found:?}");
        };
        refused(
            "function g(bytes data) external {}",
            "Data location must be",
        );
        refused(
            "function g(uint256 calldata a) external {}",
            "Data location can only be specified",
        );
        refused(
            "function g((uint256,bool) a) external {}",
            "Expected type name",
        );
        refused("function g() {}", "No visibility specified.");
        refused(
            "function helper(uint256 a) internal pure returns (uint256, bool) {}",
            "defined twice",
        );
        refused("uint256 total;", "Identifier already declared.");
        refused(
            "receive() external {}",
            "Receive ether function must be payable",
        );
        refused(
            "function g() external { goto label_1; }",
            "Identifier not found",
        );
        refused(
            "function g() external { label_1: total = 1; }",
            "Expected ';'",
        );
        refused(
            "function g() external { total = +total; }",
            "Use of unary + is disallowed",
        );
        refused(
            "function g(Missing memory a) external {}",
            "Identifier not found",
        );
    }

    #[test]
    fn an_overloaded_helper_is_chosen_by_its_arguments() {
        let both = "function at(uint256[] storage l, uint256 i) private view returns (uint256) \
                    { return l[i]; } function at(bytes storage l, uint256 i) private view returns \
                    (bytes1) { return l[i]; } function g() external view returns (uint256) { \
                    return at(list, 1); }";
        assert_eq!(said(both), Vec::<String>::new());
    }

    #[test]
    fn a_literal_is_a_number_of_any_size_until_it_meets_a_type() {
        taken("total = 2**255 + (2**255 - 1); small = 255; total = 1e18; total = 1 ether / 2;");
        refused("small = 256;", "not implicitly convertible");
        refused("total = 2**256;", "not followed");
        refused(
            "owner = 0x52908400098527886E0F7030069857D2E4169EE8;",
            "invalid checksum",
        );
        refused("total = 0123;", "Invalid");
        taken("total = 1 << a; total = uint256(2) ** a; small = uint8(1) << 3;");
        refused(
            "small = 1 << a;",
            "Type uint256 is not implicitly convertible to expected type uint8.",
        );
    }
}
