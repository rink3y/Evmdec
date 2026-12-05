#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub from: usize,
    pub to: usize,
}

impl Span {
    #[must_use]
    pub fn holds(&self, at: usize) -> bool {
        self.from <= at && at < self.to
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Word(String),
    Number(String),
    Text(String),
    Sign(&'static str),
    Other(char),
}

#[derive(Clone, Debug, Default)]
pub struct File {
    pub pragmas: Vec<String>,
    pub units: Vec<Unit>,
    pub faults: Vec<Fault>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitKind {
    Contract,
    Interface,
    Library,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub kind: UnitKind,
    pub name: String,
    pub members: Vec<Member>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Member {
    Variable(Variable),
    Struct(Struct),
    Event(Signature),
    Error(Signature),
    Function(Function),
}

#[derive(Clone, Debug)]
pub struct Variable {
    pub ty: TypeName,
    pub name: String,
    pub public: bool,
    pub constant: bool,
    pub immutable: bool,
    pub init: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<Param>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Signature {
    pub name: String,
    pub params: Vec<Param>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionKind {
    Function,
    Constructor,
    Fallback,
    Receive,
    Modifier,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    External,
    Public,
    Internal,
    Private,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mutability {
    Pure,
    View,
    Nonpayable,
    Payable,
}

#[derive(Clone, Debug)]
pub struct Invocation {
    pub name: String,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub kind: FunctionKind,
    pub name: String,
    pub params: Vec<Param>,
    pub returns: Vec<Param>,
    pub visibility: Option<Visibility>,
    pub mutability: Mutability,
    pub modifiers: Vec<Invocation>,
    // None for a declaration without a body and for a body that did not parse.
    pub body: Option<Vec<Stmt>>,
    pub head: Span,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Storage,
    Memory,
    Calldata,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub ty: TypeName,
    pub place: Option<Place>,
    pub name: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeName {
    Elementary(String),
    Named(String),
    Array(Box<TypeName>, Option<Box<Expr>>),
    Mapping(Box<TypeName>, Box<TypeName>),
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Block {
        unchecked: bool,
        body: Vec<Stmt>,
    },
    Declare {
        vars: Vec<Option<Param>>,
        init: Option<Expr>,
    },
    Expr(Expr),
    If {
        test: Expr,
        then: Box<Stmt>,
        otherwise: Option<Box<Stmt>>,
    },
    While {
        test: Expr,
        body: Box<Stmt>,
    },
    DoWhile {
        body: Box<Stmt>,
        test: Expr,
    },
    For {
        init: Option<Box<Stmt>>,
        test: Option<Expr>,
        step: Option<Expr>,
        body: Box<Stmt>,
    },
    Return(Option<Expr>),
    Break,
    Continue,
    Emit(Expr),
    Revert(Expr),
    Assembly,
    Placeholder,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextKind {
    Plain,
    Hex,
    Unicode,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Number {
        digits: String,
        unit: Option<String>,
    },
    Text {
        raw: String,
        kind: TextKind,
    },
    Bool(bool),
    Name(String),
    Type(TypeName),
    Member(Box<Expr>, String),
    Index(Box<Expr>, Option<Box<Expr>>),
    Slice {
        base: Box<Expr>,
        from: Option<Box<Expr>>,
        to: Option<Box<Expr>>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        names: Vec<String>,
    },
    Options(Box<Expr>, Vec<(String, Expr)>),
    Unary {
        op: &'static str,
        operand: Box<Expr>,
        postfix: bool,
    },
    Binary {
        op: &'static str,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Assign {
        op: &'static str,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Conditional {
        test: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Tuple(Vec<Option<Expr>>),
    New(TypeName),
    TypeOf(TypeName),
}

const SIGNS: &[&str] = &[
    ">>>=", "<<=", ">>=", ">>>", "**", "=>", "==", "!=", "<=", ">=", "&&", "||", "++", "--", "+=",
    "-=", "*=", "/=", "%=", "|=", "&=", "^=", "<<", ">>", "->", ":=", "(", ")", "[", "]", "{", "}",
    ";", ",", ".", ":", "?", "=", "<", ">", "+", "-", "*", "/", "%", "!", "~", "&", "|", "^",
];

// Words the language keeps for itself, which no name may be.
const RESERVED: &[&str] = &[
    "abstract",
    "after",
    "alias",
    "anonymous",
    "apply",
    "as",
    "assembly",
    "auto",
    "bool",
    "break",
    "byte",
    "bytes",
    "calldata",
    "case",
    "catch",
    "constant",
    "constructor",
    "continue",
    "contract",
    "copyof",
    "days",
    "default",
    "define",
    "delete",
    "do",
    "else",
    "emit",
    "enum",
    "ether",
    "event",
    "external",
    "false",
    "final",
    "fixed",
    "for",
    "function",
    "gwei",
    "hex",
    "hours",
    "if",
    "immutable",
    "implements",
    "import",
    "in",
    "indexed",
    "inline",
    "interface",
    "internal",
    "is",
    "let",
    "library",
    "macro",
    "mapping",
    "match",
    "memory",
    "minutes",
    "modifier",
    "mutable",
    "new",
    "null",
    "of",
    "override",
    "partial",
    "payable",
    "pragma",
    "private",
    "promise",
    "public",
    "pure",
    "reference",
    "relocatable",
    "return",
    "returns",
    "sealed",
    "seconds",
    "sizeof",
    "static",
    "storage",
    "string",
    "struct",
    "supports",
    "switch",
    "throw",
    "true",
    "try",
    "type",
    "typedef",
    "typeof",
    "ufixed",
    "unchecked",
    "unicode",
    "using",
    "var",
    "view",
    "virtual",
    "weeks",
    "wei",
    "while",
    "years",
];

pub const UNITS: [(&str, u64); 8] = [
    ("wei", 1),
    ("gwei", 1_000_000_000),
    ("ether", 1_000_000_000_000_000_000),
    ("seconds", 1),
    ("minutes", 60),
    ("hours", 3600),
    ("days", 86400),
    ("weeks", 604_800),
];

#[must_use]
pub fn sized(word: &str, prefix: &str) -> Option<u32> {
    let digits = word.strip_prefix(prefix)?;
    let plain = !digits.is_empty() && !digits.starts_with('0');
    digits.parse().ok().filter(|_| plain)
}

#[must_use]
pub fn elementary(word: &str) -> bool {
    let whole_bytes = |n: u32| n.is_multiple_of(8) && (8..=256).contains(&n);
    matches!(
        word,
        "address" | "bool" | "string" | "bytes" | "uint" | "int"
    ) || sized(word, "uint").is_some_and(whole_bytes)
        || sized(word, "int").is_some_and(whole_bytes)
        || sized(word, "bytes").is_some_and(|n| (1..=32).contains(&n))
}

#[must_use]
pub fn reserved(word: &str) -> bool {
    // `fixed128x18` and its like are kept for a type no compiler has yet.
    let fixed_point = |digits: &str| {
        let sizes = digits.split_once('x');
        sizes.is_some_and(|(m, n)| m.parse::<u32>().is_ok() && n.parse::<u32>().is_ok())
    };
    let point = word.strip_prefix("ufixed").or(word.strip_prefix("fixed"));
    RESERVED.contains(&word) || elementary(word) || point.is_some_and(fixed_point)
}

fn tokens(source: &str) -> Vec<(Token, Span)> {
    let bytes = source.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let rest = &source[at..];
        let ch = rest.chars().next().unwrap_or(' ');
        if ch.is_whitespace() {
            at += ch.len_utf8();
            continue;
        }
        if rest.starts_with("//") {
            at += rest.find('\n').unwrap_or(rest.len());
            continue;
        }
        if let Some(inside) = rest.strip_prefix("/*") {
            at += inside.find("*/").map_or(rest.len(), |end| end + 4);
            continue;
        }
        let (token, len) = match ch {
            '"' | '\'' => {
                let end = text_end(&rest[1..], ch);
                (Token::Text(rest[1..1 + end].to_string()), end + 2)
            }
            c if c.is_ascii_digit() => {
                let more = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
                let mut len = rest.find(|c| !more(c)).unwrap_or(rest.len());
                // A dot that no digit follows reads a member of the number.
                while rest[..len].ends_with('.') {
                    len -= 1;
                }
                let digit_after =
                    |i: usize| rest[i + 1..len].starts_with(|c: char| c.is_ascii_digit());
                if let Some(dot) = rest[..len].find('.').filter(|i| !digit_after(*i)) {
                    len = dot;
                }
                (Token::Number(rest[..len].to_string()), len)
            }
            c if c.is_ascii_alphabetic() || c == '_' || c == '$' => {
                let more = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
                let len = rest.find(|c| !more(c)).unwrap_or(rest.len());
                (Token::Word(rest[..len].to_string()), len)
            }
            c => match SIGNS.iter().copied().find(|s| rest.starts_with(s)) {
                Some(sign) => (Token::Sign(sign), sign.len()),
                None => (Token::Other(c), c.len_utf8()),
            },
        };
        let to = (at + len).min(bytes.len());
        found.push((token, Span { from: at, to }));
        at = to;
    }
    found
}

fn text_end(rest: &str, quote: char) -> usize {
    let mut escaped = false;
    for (i, c) in rest.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '\n' => return i,
            c if c == quote => return i,
            _ => {}
        }
    }
    rest.len()
}

// The words and signs of a block of assembly, each with where it starts.
#[must_use]
/* The names an assembly block declares itself: its variables, its functions and what
those take and give back. A compiler refuses one that the file around the block declares
too, so both the reader of a file and its writer ask for them. */
pub fn assembly_declared<'a>(words: &[(usize, &'a str)]) -> Vec<&'a str> {
    let at = |i: usize| words.get(i).map_or("", |(_, w)| *w);
    let mut own: Vec<&str> = Vec::new();
    for i in 0..words.len() {
        let mut declared = match at(i) {
            "let" => i + 1,
            "function" => {
                own.push(at(i + 1));
                i + 3
            }
            _ => continue,
        };
        while !matches!(at(declared), ":=" | "{" | "") && at(declared) != "let" {
            let plain = at(declared).starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
            if plain && at(declared + 1) != "(" {
                own.push(at(declared));
            } else if !matches!(at(declared), "," | ")" | "->") {
                break;
            }
            declared += 1;
        }
    }
    own
}

#[must_use]
pub fn assembly_words(text: &str) -> Vec<(usize, &str)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < text.len() {
        let rest = &text[at..];
        let c = rest.chars().next().unwrap_or(' ');
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.';
        let len = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if let Some(inside) = rest.strip_prefix("/*") {
            inside.find("*/").map_or(rest.len(), |end| end + 4)
        } else if c == '"' {
            rest[1..].find('"').map_or(rest.len(), |end| end + 2)
        } else if c.is_ascii_alphanumeric() || c == '_' || c == '$' {
            let len = rest.find(|c| !word(c)).unwrap_or(rest.len());
            found.push((at, &rest[..len]));
            len
        } else if rest.starts_with(":=") || rest.starts_with("->") {
            found.push((at, &rest[..2]));
            2
        } else {
            if "(){},:".contains(c) {
                found.push((at, &rest[..1]));
            }
            c.len_utf8()
        };
        at += len;
    }
    found
}

type Parsed<T> = Result<T, Fault>;

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<(Token, Span)>,
    at: usize,
    // Where the member being read ends, so a fault in it cannot run into the next.
    end: usize,
    faults: Vec<Fault>,
    // How many statements and values are being read inside one another.
    nested: usize,
}

/* A compiler gives up on text nested deeper than this, and says so. It counts a step for
each of its own functions a nesting passes through, which is several for one level of
this reader. Each kind of nesting is weighed here by at least as many, so this reader
stops no later than a compiler, and a function refused for it is kept as its code. */
const DEEPEST: usize = 1200;
const STATEMENT: usize = 3;
const VALUE: usize = 1;
const OPERAND: usize = 5;
const TYPE: usize = 3;

/* Nesting that deep takes more stack than a thread is given by default, in this reader
and in everything that then walks what it read. Such work is done on a stack of its own
with room for the deepest text the reader takes. */
const ROOM: usize = 256 << 20;

pub fn with_room<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().stack_size(ROOM);
        let worker = worker.spawn_scoped(scope, work);
        match worker.expect("a thread can be started").join() {
            Ok(done) => done,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    })
}

const ASSIGNMENTS: [&str; 11] = [
    "=", "|=", "^=", "&=", "<<=", ">>=", "+=", "-=", "*=", "/=", "%=",
];

fn binding(op: &str) -> Option<u8> {
    let level = match op {
        "||" => 1,
        "&&" => 2,
        "==" | "!=" => 3,
        "<" | ">" | "<=" | ">=" => 4,
        "|" => 5,
        "^" => 6,
        "&" => 7,
        "<<" | ">>" | ">>>" => 8,
        "+" | "-" => 9,
        "*" | "/" | "%" => 10,
        "**" => 11,
        _ => return None,
    };
    Some(level)
}

impl Parser<'_> {
    fn peek(&self) -> Option<&Token> {
        self.tokens[..self.end].get(self.at).map(|(t, _)| t)
    }

    fn peek_at(&self, ahead: usize) -> Option<&Token> {
        self.tokens[..self.end].get(self.at + ahead).map(|(t, _)| t)
    }

    fn here(&self) -> Span {
        let last = self.tokens.last().map_or(0, |(_, s)| s.to);
        let end = Span {
            from: last,
            to: last,
        };
        self.tokens.get(self.at).map_or(end, |(_, s)| *s)
    }

    fn before(&self) -> usize {
        let at = self.at.checked_sub(1);
        at.and_then(|i| self.tokens.get(i)).map_or(0, |(_, s)| s.to)
    }

    fn since(&self, from: usize) -> Span {
        Span {
            from,
            to: self.before().max(from),
        }
    }

    fn fault<T>(&self, message: &str) -> Parsed<T> {
        let found = match self.peek() {
            Some(_) => &self.source[self.here().from..self.here().to],
            None => "the end",
        };
        Err(Fault {
            span: self.here(),
            message: format!("{message} but got '{found}'"),
        })
    }

    fn sign(&self, sign: &str) -> bool {
        self.sign_ahead(0, sign)
    }

    fn sign_ahead(&self, ahead: usize, sign: &str) -> bool {
        matches!(self.peek_at(ahead), Some(Token::Sign(s)) if *s == sign)
    }

    fn word(&self, word: &str) -> bool {
        matches!(self.peek(), Some(Token::Word(w)) if w == word)
    }

    fn take_sign(&mut self, sign: &str) -> bool {
        let found = self.sign(sign);
        self.at += usize::from(found);
        found
    }

    fn take_word(&mut self, word: &str) -> bool {
        let found = self.word(word);
        self.at += usize::from(found);
        found
    }

    fn expect(&mut self, sign: &str) -> Parsed<()> {
        match self.take_sign(sign) {
            true => Ok(()),
            false => self.fault(&format!("Expected '{sign}'")),
        }
    }

    fn name(&mut self) -> Parsed<String> {
        match self.peek() {
            Some(Token::Word(w)) if !reserved(w) => {
                let name = w.clone();
                self.at += 1;
                Ok(name)
            }
            _ => self.fault("Expected identifier"),
        }
    }

    fn place(&mut self) -> Option<Place> {
        let places = [
            ("storage", Place::Storage),
            ("memory", Place::Memory),
            ("calldata", Place::Calldata),
        ];
        let found = places.iter().find(|(word, _)| self.word(word))?;
        self.at += 1;
        Some(found.1)
    }

    fn type_name(&mut self) -> Parsed<TypeName> {
        self.inside(TYPE, Parser::type_name_inside)
    }

    fn type_name_inside(&mut self) -> Parsed<TypeName> {
        let mut ty = match self.peek() {
            Some(Token::Word(w)) if w == "mapping" => {
                self.at += 1;
                self.expect("(")?;
                let key = self.type_name()?;
                let _ = self.name();
                self.expect("=>")?;
                let value = self.type_name()?;
                let _ = self.name();
                self.expect(")")?;
                TypeName::Mapping(Box::new(key), Box::new(value))
            }
            Some(Token::Word(w)) if elementary(w) => {
                let mut word = w.clone();
                self.at += 1;
                if word == "address" && self.take_word("payable") {
                    word.push_str(" payable");
                }
                TypeName::Elementary(word)
            }
            Some(Token::Word(w)) if !reserved(w) => {
                let mut path = w.clone();
                self.at += 1;
                while self.sign(".") && matches!(self.peek_at(1), Some(Token::Word(_))) {
                    self.at += 1;
                    path = format!("{path}.{}", self.name()?);
                }
                TypeName::Named(path)
            }
            _ => return self.fault("Expected type name"),
        };
        while self.take_sign("[") {
            let length = match self.sign("]") {
                true => None,
                false => Some(Box::new(self.expr()?)),
            };
            self.expect("]")?;
            ty = TypeName::Array(Box::new(ty), length);
        }
        Ok(ty)
    }

    fn param(&mut self) -> Parsed<Param> {
        let from = self.here().from;
        let ty = self.type_name()?;
        let mut place = None;
        loop {
            if let Some(found) = self.place() {
                place = Some(found);
            } else if !self.take_word("indexed") {
                break;
            }
        }
        let name = self.name().ok();
        Ok(Param {
            ty,
            place,
            name,
            span: self.since(from),
        })
    }

    fn params(&mut self) -> Parsed<Vec<Param>> {
        self.expect("(")?;
        let mut found = Vec::new();
        while !self.sign(")") {
            found.push(self.param()?);
            if !self.take_sign(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(found)
    }

    fn args(&mut self) -> Parsed<(Vec<Expr>, Vec<String>)> {
        self.expect("(")?;
        let (mut args, mut names) = (Vec::new(), Vec::new());
        if self.take_sign("{") {
            while !self.sign("}") {
                names.push(self.name()?);
                self.expect(":")?;
                args.push(self.expr()?);
                if !self.take_sign(",") {
                    break;
                }
            }
            self.expect("}")?;
        } else {
            while !self.sign(")") {
                args.push(self.expr()?);
                if !self.take_sign(",") {
                    break;
                }
            }
        }
        self.expect(")")?;
        Ok((args, names))
    }

    fn primary(&mut self) -> Parsed<Expr> {
        let span = self.here();
        let from = span.from;
        let kind = match self.peek().cloned() {
            Some(Token::Number(digits)) => {
                self.at += 1;
                let unit = match self.peek() {
                    Some(Token::Word(w)) if UNITS.iter().any(|(u, _)| u == w) => Some(w.clone()),
                    _ => None,
                };
                self.at += usize::from(unit.is_some());
                ExprKind::Number { digits, unit }
            }
            Some(Token::Text(raw)) => {
                self.at += 1;
                ExprKind::Text {
                    raw,
                    kind: TextKind::Plain,
                }
            }
            Some(Token::Word(w)) if w == "hex" || w == "unicode" => {
                let Some(Token::Text(raw)) = self.peek_at(1).cloned() else {
                    return self.fault("Expected primary expression");
                };
                self.at += 2;
                let kind = match w.as_str() {
                    "hex" => TextKind::Hex,
                    _ => TextKind::Unicode,
                };
                ExprKind::Text { raw, kind }
            }
            Some(Token::Word(w)) if w == "true" || w == "false" => {
                self.at += 1;
                ExprKind::Bool(w == "true")
            }
            Some(Token::Word(w)) if w == "new" => {
                self.at += 1;
                ExprKind::New(self.type_name()?)
            }
            Some(Token::Word(w)) if w == "type" && self.sign_ahead(1, "(") => {
                self.at += 2;
                let ty = self.type_name()?;
                self.expect(")")?;
                ExprKind::TypeOf(ty)
            }
            Some(Token::Word(w)) if w == "payable" => {
                self.at += 1;
                ExprKind::Type(TypeName::Elementary("address payable".to_string()))
            }
            Some(Token::Word(w)) if elementary(&w) => {
                self.at += 1;
                ExprKind::Type(TypeName::Elementary(w))
            }
            Some(Token::Word(w)) if !reserved(&w) => {
                self.at += 1;
                ExprKind::Name(w)
            }
            Some(Token::Sign("(")) => {
                self.at += 1;
                let mut parts = Vec::new();
                let mut listed = false;
                loop {
                    match self.sign(",") || self.sign(")") {
                        true => parts.push(None),
                        false => parts.push(Some(self.expr()?)),
                    }
                    if !self.take_sign(",") {
                        break;
                    }
                    listed = true;
                }
                self.expect(")")?;
                if listed {
                    ExprKind::Tuple(parts)
                } else {
                    match parts.pop().flatten() {
                        Some(only) => return self.postfix(only),
                        None => ExprKind::Tuple(Vec::new()),
                    }
                }
            }
            _ => return self.fault("Expected primary expression"),
        };
        let span = self.since(from);
        self.postfix(Expr { kind, span })
    }

    fn postfix(&mut self, mut base: Expr) -> Parsed<Expr> {
        let from = base.span.from;
        loop {
            let kind = if self.take_sign(".") {
                match self.peek().cloned() {
                    Some(Token::Word(member)) => {
                        self.at += 1;
                        ExprKind::Member(Box::new(base), member)
                    }
                    _ => return self.fault("Expected identifier"),
                }
            } else if self.take_sign("[") {
                let first = match self.sign("]") || self.sign(":") {
                    true => None,
                    false => Some(Box::new(self.expr()?)),
                };
                let kind = if self.take_sign(":") {
                    let to = match self.sign("]") {
                        true => None,
                        false => Some(Box::new(self.expr()?)),
                    };
                    ExprKind::Slice {
                        base: Box::new(base),
                        from: first,
                        to,
                    }
                } else {
                    ExprKind::Index(Box::new(base), first)
                };
                self.expect("]")?;
                kind
            } else if self.sign("(") {
                let (args, names) = self.args()?;
                ExprKind::Call {
                    callee: Box::new(base),
                    args,
                    names,
                }
            } else if self.sign("{")
                && matches!(self.peek_at(1), Some(Token::Word(_)))
                && self.sign_ahead(2, ":")
            {
                self.at += 1;
                let mut options = Vec::new();
                while !self.sign("}") {
                    let name = self.name()?;
                    self.expect(":")?;
                    options.push((name, self.expr()?));
                    if !self.take_sign(",") {
                        break;
                    }
                }
                self.expect("}")?;
                ExprKind::Options(Box::new(base), options)
            } else if let Some(op) = ["++", "--"].into_iter().find(|op| self.sign(op)) {
                self.at += 1;
                ExprKind::Unary {
                    op,
                    operand: Box::new(base),
                    postfix: true,
                }
            } else {
                return Ok(base);
            };
            base = Expr {
                kind,
                span: self.since(from),
            };
        }
    }

    fn unary(&mut self) -> Parsed<Expr> {
        self.inside(OPERAND, Parser::unary_inside)
    }

    fn unary_inside(&mut self) -> Parsed<Expr> {
        let from = self.here().from;
        let prefix = ["++", "--", "-", "!", "~"];
        let op = prefix.into_iter().find(|op| self.sign(op));
        let op = op.or_else(|| self.word("delete").then_some("delete"));
        let Some(op) = op else {
            if self.sign("+") {
                return self.fault("Use of unary + is disallowed");
            }
            return self.primary();
        };
        self.at += 1;
        let operand = Box::new(self.unary()?);
        Ok(Expr {
            kind: ExprKind::Unary {
                op,
                operand,
                postfix: false,
            },
            span: self.since(from),
        })
    }

    fn binary(&mut self, least: u8) -> Parsed<Expr> {
        let from = self.here().from;
        let mut left = self.unary()?;
        // A chain is read in a loop and kept as a tree as deep as the chain is long.
        for _ in 0..DEEPEST {
            let op = match self.peek() {
                Some(Token::Sign(op)) => *op,
                _ => return Ok(left),
            };
            let Some(level) = binding(op).filter(|level| *level >= least) else {
                return Ok(left);
            };
            self.at += 1;
            // A power of a power is worked out from the right.
            let right = self.binary(level + u8::from(op != "**"))?;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span: self.since(from),
            };
        }
        self.fault("Maximum recursion depth reached during parsing.")
    }

    fn expr(&mut self) -> Parsed<Expr> {
        self.inside(VALUE, Parser::expr_inside)
    }

    fn expr_inside(&mut self) -> Parsed<Expr> {
        let from = self.here().from;
        let left = self.binary(1)?;
        if self.take_sign("?") {
            let yes = self.expr()?;
            self.expect(":")?;
            let no = self.expr()?;
            return Ok(Expr {
                kind: ExprKind::Conditional {
                    test: Box::new(left),
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
                span: self.since(from),
            });
        }
        let Some(op) = ASSIGNMENTS.into_iter().find(|op| self.sign(op)) else {
            return Ok(left);
        };
        self.at += 1;
        let right = self.expr()?;
        Ok(Expr {
            kind: ExprKind::Assign {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            span: self.since(from),
        })
    }

    fn declaration(&mut self) -> Option<StmtKind> {
        let start = self.at;
        let found = self.declared();
        if found.is_none() {
            self.at = start;
        }
        found
    }

    fn declared(&mut self) -> Option<StmtKind> {
        if self.take_sign("(") {
            let mut vars = Vec::new();
            loop {
                match self.sign(",") || self.sign(")") {
                    true => vars.push(None),
                    false => vars.push(Some(self.param().ok().filter(|p| p.name.is_some())?)),
                }
                if !self.take_sign(",") {
                    break;
                }
            }
            let closed = self.take_sign(")") && self.take_sign("=");
            let init = self.expr().ok().filter(|_| closed)?;
            let any = vars.iter().any(Option::is_some);
            return (any && self.take_sign(";")).then_some(StmtKind::Declare {
                vars,
                init: Some(init),
            });
        }
        let var = self.param().ok().filter(|p| p.name.is_some())?;
        let init = match self.take_sign("=") {
            true => Some(self.expr().ok()?),
            false => None,
        };
        self.take_sign(";").then_some(StmtKind::Declare {
            vars: vec![Some(var)],
            init,
        })
    }

    fn block(&mut self) -> Parsed<Vec<Stmt>> {
        self.expect("{")?;
        let mut body = Vec::new();
        while !self.sign("}") {
            if self.peek().is_none() {
                return self.fault("Expected '}'");
            }
            body.push(self.statement()?);
        }
        self.at += 1;
        Ok(body)
    }

    fn skip_braces(&mut self) -> Parsed<()> {
        self.expect("{")?;
        let mut depth = 1;
        while depth > 0 {
            match self.peek() {
                Some(Token::Sign("{")) => depth += 1,
                Some(Token::Sign("}")) => depth -= 1,
                Some(_) => {}
                None => return self.fault("Expected '}'"),
            }
            self.at += 1;
        }
        Ok(())
    }

    fn condition(&mut self) -> Parsed<Expr> {
        self.expect("(")?;
        let test = self.expr()?;
        self.expect(")")?;
        Ok(test)
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        let from = self.here().from;
        let kind = self.inside(STATEMENT, Parser::statement_kind)?;
        Ok(Stmt {
            kind,
            span: self.since(from),
        })
    }

    fn inside<T>(&mut self, weight: usize, read: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.nested + weight > DEEPEST {
            return self.fault("Maximum recursion depth reached during parsing.");
        }
        self.nested += weight;
        let found = read(self);
        self.nested -= weight;
        found
    }

    fn statement_kind(&mut self) -> Parsed<StmtKind> {
        if self.sign("{") {
            return Ok(StmtKind::Block {
                unchecked: false,
                body: self.block()?,
            });
        }
        let word = match self.peek() {
            Some(Token::Word(w)) => w.clone(),
            _ => String::new(),
        };
        match word.as_str() {
            "unchecked" if self.sign_ahead(1, "{") => {
                self.at += 1;
                Ok(StmtKind::Block {
                    unchecked: true,
                    body: self.block()?,
                })
            }
            "if" => {
                self.at += 1;
                let test = self.condition()?;
                let then = Box::new(self.statement()?);
                let otherwise = match self.take_word("else") {
                    true => Some(Box::new(self.statement()?)),
                    false => None,
                };
                Ok(StmtKind::If {
                    test,
                    then,
                    otherwise,
                })
            }
            "while" => {
                self.at += 1;
                let test = self.condition()?;
                let body = Box::new(self.statement()?);
                Ok(StmtKind::While { test, body })
            }
            "do" => {
                self.at += 1;
                let body = Box::new(self.statement()?);
                if !self.take_word("while") {
                    return self.fault("Expected 'while'");
                }
                let test = self.condition()?;
                self.expect(";")?;
                Ok(StmtKind::DoWhile { body, test })
            }
            "for" => {
                self.at += 1;
                self.expect("(")?;
                let init = match self.take_sign(";") {
                    true => None,
                    false => Some(Box::new(self.statement()?)),
                };
                let test = match self.sign(";") {
                    true => None,
                    false => Some(self.expr()?),
                };
                self.expect(";")?;
                let step = match self.sign(")") {
                    true => None,
                    false => Some(self.expr()?),
                };
                self.expect(")")?;
                let body = Box::new(self.statement()?);
                Ok(StmtKind::For {
                    init,
                    test,
                    step,
                    body,
                })
            }
            "return" => {
                self.at += 1;
                let value = match self.sign(";") {
                    true => None,
                    false => Some(self.expr()?),
                };
                self.expect(";")?;
                Ok(StmtKind::Return(value))
            }
            "break" | "continue" => {
                self.at += 1;
                self.expect(";")?;
                Ok(match word.as_str() {
                    "break" => StmtKind::Break,
                    _ => StmtKind::Continue,
                })
            }
            "emit" => {
                self.at += 1;
                let event = self.expr()?;
                self.expect(";")?;
                Ok(StmtKind::Emit(event))
            }
            "revert" if matches!(self.peek_at(1), Some(Token::Word(_))) => {
                self.at += 1;
                let error = self.expr()?;
                self.expect(";")?;
                Ok(StmtKind::Revert(error))
            }
            "assembly" => {
                self.at += 1;
                if self.take_sign("(") {
                    while !self.take_sign(")") {
                        if self.peek().is_none() {
                            return self.fault("Expected ')'");
                        }
                        self.at += 1;
                    }
                }
                self.skip_braces()?;
                Ok(StmtKind::Assembly)
            }
            "_" if self.sign_ahead(1, ";") => {
                self.at += 2;
                Ok(StmtKind::Placeholder)
            }
            _ => {
                if let Some(declared) = self.declaration() {
                    return Ok(declared);
                }
                let value = self.expr()?;
                self.expect(";")?;
                Ok(StmtKind::Expr(value))
            }
        }
    }

    fn function(&mut self, kind: FunctionKind) -> Parsed<Function> {
        let from = self.here().from;
        self.at += 1;
        let named = matches!(kind, FunctionKind::Function | FunctionKind::Modifier);
        let name = match named {
            true => self.name()?,
            false => String::new(),
        };
        let params = match kind == FunctionKind::Modifier && !self.sign("(") {
            true => Vec::new(),
            false => self.params()?,
        };
        let mut found = Function {
            kind,
            name,
            params,
            returns: Vec::new(),
            visibility: None,
            mutability: Mutability::Nonpayable,
            modifiers: Vec::new(),
            body: None,
            head: self.since(from),
            span: self.since(from),
        };
        loop {
            let at = self.here().from;
            let word = match self.peek() {
                Some(Token::Word(w)) => w.clone(),
                _ => break,
            };
            self.at += 1;
            match word.as_str() {
                "external" => found.visibility = Some(Visibility::External),
                "public" => found.visibility = Some(Visibility::Public),
                "internal" => found.visibility = Some(Visibility::Internal),
                "private" => found.visibility = Some(Visibility::Private),
                "pure" => found.mutability = Mutability::Pure,
                "view" => found.mutability = Mutability::View,
                "payable" => found.mutability = Mutability::Payable,
                "virtual" | "override" => {}
                "returns" => found.returns = self.params()?,
                _ if !reserved(&word) => {
                    let args = match self.sign("(") {
                        true => self.args()?.0,
                        false => Vec::new(),
                    };
                    found.modifiers.push(Invocation {
                        name: word,
                        args,
                        span: self.since(at),
                    });
                }
                _ => {
                    self.at -= 1;
                    return self.fault("Expected '{'");
                }
            }
        }
        found.head = self.since(from);
        if !self.take_sign(";") {
            // A body that cannot be read leaves a header others can still call.
            match self.block() {
                Ok(body) => found.body = Some(body),
                Err(fault) => {
                    self.faults.push(fault);
                    self.at = self.end;
                }
            }
        }
        found.span = self.since(from);
        Ok(found)
    }

    fn signature(&mut self) -> Parsed<Signature> {
        let from = self.here().from;
        self.at += 1;
        let name = self.name()?;
        let params = self.params()?;
        self.take_word("anonymous");
        self.expect(";")?;
        Ok(Signature {
            name,
            params,
            span: self.since(from),
        })
    }

    fn structure(&mut self) -> Parsed<Struct> {
        let from = self.here().from;
        self.at += 1;
        let name = self.name()?;
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.take_sign("}") {
            let field = self.param()?;
            if field.name.is_none() {
                return self.fault("Expected identifier");
            }
            fields.push(field);
            self.expect(";")?;
        }
        Ok(Struct {
            name,
            fields,
            span: self.since(from),
        })
    }

    fn variable(&mut self) -> Parsed<Variable> {
        let from = self.here().from;
        let ty = self.type_name()?;
        let (mut public, mut constant, mut immutable) = (false, false, false);
        loop {
            match self.peek() {
                Some(Token::Word(w)) if w == "public" => public = true,
                Some(Token::Word(w)) if w == "constant" => constant = true,
                Some(Token::Word(w)) if w == "immutable" => immutable = true,
                Some(Token::Word(w)) if w == "private" || w == "internal" => {}
                _ => break,
            }
            self.at += 1;
        }
        let name = self.name()?;
        let init = match self.take_sign("=") {
            true => Some(self.expr()?),
            false => None,
        };
        self.expect(";")?;
        Ok(Variable {
            ty,
            name,
            public,
            constant,
            immutable,
            init,
            span: self.since(from),
        })
    }

    fn member(&mut self) -> Parsed<Member> {
        let word = match self.peek() {
            Some(Token::Word(w)) => w.clone(),
            _ => return self.fault("Expected a declaration"),
        };
        let callable = |kind: FunctionKind, p: &mut Self| p.function(kind).map(Member::Function);
        let headed = self.sign_ahead(1, "(");
        match word.as_str() {
            "function" => callable(FunctionKind::Function, self),
            "modifier" => callable(FunctionKind::Modifier, self),
            "constructor" => callable(FunctionKind::Constructor, self),
            "fallback" if headed => callable(FunctionKind::Fallback, self),
            "receive" if headed => callable(FunctionKind::Receive, self),
            "event" => self.signature().map(Member::Event),
            "error" if matches!(self.peek_at(1), Some(Token::Word(_))) => {
                self.signature().map(Member::Error)
            }
            "struct" => self.structure().map(Member::Struct),
            _ => self.variable().map(Member::Variable),
        }
    }

    // The token after the declaration that starts here, found by its brackets alone.
    fn member_end(&self, limit: usize) -> usize {
        let braced = [
            "function",
            "modifier",
            "constructor",
            "fallback",
            "receive",
            "struct",
        ];
        let closes_at_brace =
            matches!(&self.tokens[self.at].0, Token::Word(w) if braced.contains(&w.as_str()));
        let mut depth = 0usize;
        for (i, (token, _)) in self.tokens.iter().enumerate().take(limit).skip(self.at) {
            match token {
                Token::Sign("(" | "[" | "{") => depth += 1,
                Token::Sign(")" | "]") => depth = depth.saturating_sub(1),
                Token::Sign("}") => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && closes_at_brace {
                        return i + 1;
                    }
                }
                Token::Sign(";") if depth == 0 => return i + 1,
                _ => {}
            }
        }
        limit
    }

    fn unit(&mut self, kind: UnitKind) -> Parsed<Unit> {
        let from = self.here().from;
        self.at += 1;
        let name = self.name()?;
        if !self.sign("{") {
            return self.fault("Expected '{'");
        }
        let open = self.at;
        self.skip_braces()?;
        let close = self.at - 1;
        self.at = open + 1;
        let mut members = Vec::new();
        while self.at < close {
            let end = self.member_end(close);
            self.end = end;
            match self.member() {
                Ok(member) if self.at == end => members.push(member),
                Ok(_) => {
                    let fault = self.fault::<()>("Expected a declaration");
                    self.faults.extend(fault.err());
                }
                Err(fault) => self.faults.push(fault),
            }
            self.at = end;
        }
        self.end = self.tokens.len();
        self.at = close + 1;
        Ok(Unit {
            kind,
            name,
            members,
            span: self.since(from),
        })
    }
}

#[must_use]
pub fn parse(source: &str) -> File {
    let tokens = tokens(source);
    let end = tokens.len();
    let mut p = Parser {
        source,
        tokens,
        at: 0,
        end,
        faults: Vec::new(),
        nested: 0,
    };
    let mut file = File::default();
    while let Some(token) = p.peek().cloned() {
        let kind = match &token {
            Token::Word(w) if w == "contract" => Some(UnitKind::Contract),
            Token::Word(w) if w == "interface" => Some(UnitKind::Interface),
            Token::Word(w) if w == "library" => Some(UnitKind::Library),
            _ => None,
        };
        if let Some(kind) = kind {
            match p.unit(kind) {
                Ok(unit) => file.units.push(unit),
                Err(fault) => {
                    p.faults.push(fault);
                    break;
                }
            }
            continue;
        }
        if token != Token::Word("pragma".to_string()) {
            let fault = p.fault::<()>("Expected pragma, contract or interface");
            p.faults.extend(fault.err());
            break;
        }
        let from = p.here().to;
        while !p.sign(";") && p.peek().is_some() {
            p.at += 1;
        }
        file.pragmas
            .push(source[from..p.here().from].trim().to_string());
        p.at += 1;
    }
    file.faults = p.faults;
    file
}

#[cfg(test)]
mod tests {
    use super::*;

    fn only_function(source: &str) -> Function {
        let file = parse(source);
        assert_eq!(file.faults, Vec::new(), "{source}");
        let members = file.units.into_iter().flat_map(|u| u.members);
        let mut functions = members.filter_map(|m| match m {
            Member::Function(f) => Some(f),
            _ => None,
        });
        functions.next().expect("the source declares a function")
    }

    fn shape(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Number { digits, .. } => digits.clone(),
            ExprKind::Name(name) => name.clone(),
            ExprKind::Binary { op, left, right } => {
                format!("({} {op} {})", shape(left), shape(right))
            }
            ExprKind::Unary { op, operand, .. } => format!("({op}{})", shape(operand)),
            ExprKind::Assign { op, left, right } => {
                format!("({} {op} {})", shape(left), shape(right))
            }
            ExprKind::Conditional { test, yes, no } => {
                format!("({} ? {} : {})", shape(test), shape(yes), shape(no))
            }
            ExprKind::Call { callee, args, .. } => {
                let args: Vec<String> = args.iter().map(shape).collect();
                format!("{}({})", shape(callee), args.join(", "))
            }
            ExprKind::Member(base, member) => format!("{}.{member}", shape(base)),
            ExprKind::Index(base, Some(index)) => format!("{}[{}]", shape(base), shape(index)),
            ExprKind::Type(TypeName::Elementary(word)) => word.clone(),
            _ => "?".to_string(),
        }
    }

    fn statement_shape(body: &str) -> String {
        let source = format!("contract C {{ function f() external {{ {body} }} }}");
        let f = only_function(&source);
        match &f.body.expect("the body parses")[0].kind {
            StmtKind::Expr(e) | StmtKind::Return(Some(e)) => shape(e),
            StmtKind::Declare { vars, init } => {
                let names: Vec<&str> = vars
                    .iter()
                    .flatten()
                    .filter_map(|v| v.name.as_deref())
                    .collect();
                format!(
                    "declare {} = {}",
                    names.join(","),
                    init.as_ref().map_or("-".into(), shape)
                )
            }
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn operators_bind_as_the_language_says() {
        assert_eq!(statement_shape("a + b * c;"), "(a + (b * c))");
        assert_eq!(statement_shape("a ** b ** c;"), "(a ** (b ** c))");
        assert_eq!(statement_shape("-a ** b;"), "((-a) ** b)");
        assert_eq!(statement_shape("a | b & c ^ d;"), "(a | ((b & c) ^ d))");
        assert_eq!(statement_shape("a << b + c;"), "(a << (b + c))");
        assert_eq!(
            statement_shape("a == b && c < d || e;"),
            "(((a == b) && (c < d)) || e)"
        );
        assert_eq!(statement_shape("a & b == c;"), "((a & b) == c)");
        assert_eq!(statement_shape("a = b ? c : d;"), "(a = (b ? c : d))");
        assert_eq!(statement_shape("a - b - c;"), "((a - b) - c)");
    }

    #[test]
    fn a_declaration_is_told_from_an_expression() {
        assert_eq!(statement_shape("uint256 x = y;"), "declare x = y");
        assert_eq!(statement_shape("uint256(x);"), "uint256(x)");
        assert_eq!(statement_shape("x[i] = y;"), "(x[i] = y)");
        assert_eq!(statement_shape("Words2 memory s1;"), "declare s1 = -");
        assert_eq!(
            statement_shape("(uint256 a, bool b) = f();"),
            "declare a,b = f()"
        );
        assert_eq!(statement_shape("x.y(1);"), "x.y(1)");
    }

    #[test]
    fn a_fault_in_one_function_leaves_the_next_one_read() {
        let source = "contract C {\n    function a() external { mem[0] = 1; label_1: }\n    \
                      function b() external { uint256 x = 1; }\n    uint256 public y;\n}";
        let file = parse(source);
        assert_eq!(file.faults.len(), 1);
        let within = source.find("label_1").expect("the word is in the source");
        assert!(file.faults[0].span.from >= within, "{:?}", file.faults);
        assert_eq!(file.units[0].members.len(), 3);
        let Member::Function(first) = &file.units[0].members[0] else {
            panic!("the first member is a function");
        };
        assert_eq!((first.name.as_str(), first.body.is_none()), ("a", true));
    }

    #[test]
    fn text_that_is_no_solidity_is_a_fault() {
        let faulty = [
            "x = +y;",
            "label_1:",
            "(a, b) = c ? (1, 2);",
            "uint256 byte = 1;",
            "x = stor[1;",
        ];
        for body in faulty {
            let source = format!("contract C {{ function f() external {{ {body} }} }}");
            assert_eq!(parse(&source).faults.len(), 1, "{body}");
        }
    }

    #[test]
    fn a_header_is_read_with_all_its_words() {
        let source = "contract C { function f(uint256[] calldata a, address payable b) \
                      external view onlyOwner returns (bytes memory, uint8 c) { return (a, 1); } }";
        let f = only_function(source);
        assert_eq!(f.params.len(), 2);
        assert_eq!(f.params[0].place, Some(Place::Calldata));
        assert_eq!(f.returns[1].name.as_deref(), Some("c"));
        assert_eq!(f.mutability, Mutability::View);
        assert_eq!(f.visibility, Some(Visibility::External));
        assert_eq!(f.modifiers[0].name, "onlyOwner");
    }
}
