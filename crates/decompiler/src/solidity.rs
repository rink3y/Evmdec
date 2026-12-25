use crate::compiler::Kind;
use crate::decompile::{Contract, Function, Refused};
use crate::function::{FnKind, Mutability, Param};
use crate::{abi, exact, keccak, sema, syntax};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

// The oldest release whose assembly knows every instruction in use today.
const MODERN: &str = "^0.8.24";
const NAME: &str = "Contract";
const RENAMED: (u64, u64, u64) = (0, 8, 18);
const FEW: usize = 8;

#[derive(Clone, Debug, Default)]
pub struct Shape {
    pub own_version: bool,
    pub names: bool,
    pub events: bool,
    pub fallback_only: bool,
    pub few_arguments: bool,
    pub outside: BTreeSet<u32>,
}

fn version(c: &Contract) -> Option<(u64, u64, u64)> {
    let metadata = c.info.metadata.as_ref()?;
    let text = metadata.version.as_deref()?;
    let mut parts = text.split(['.', '+', '-']).map(str::parse::<u64>);
    let found = (
        parts.next()?.ok()?,
        parts.next()?.ok()?,
        parts.next()?.ok()?,
    );
    (metadata.compiler == "solc" && found >= (0, 8, 0)).then_some(found)
}

fn sized(ty: &str, prefix: &str, sizes: impl Fn(u32) -> bool) -> bool {
    let digits = ty.strip_prefix(prefix);
    digits.is_some_and(|d| d.parse::<u32>().is_ok_and(&sizes) && !d.starts_with('0'))
}

fn elementary(ty: &str) -> bool {
    let whole_bytes = |n: u32| n.is_multiple_of(8) && (8..=256).contains(&n);
    matches!(ty, "address" | "bool")
        || sized(ty, "uint", whole_bytes)
        || sized(ty, "int", whole_bytes)
        || sized(ty, "bytes", |n| (1..=32).contains(&n))
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/* An ABI type as a function header writes it. A tuple needs a struct declared for it,
which this form does not make, so a function with one stays out of the headers. */
fn written(ty: &str, place: &str) -> Option<String> {
    let base = ty.split('[').next()?;
    let lists = &ty[base.len()..];
    let counted = lists
        .split(']')
        .all(|l| l.is_empty() || l == "[" || l[1..].parse::<u32>().is_ok());
    let dynamic = matches!(base, "bytes" | "string");
    if !(elementary(base) || dynamic) || !counted || !(lists.is_empty() || lists.ends_with(']')) {
        return None;
    }
    match dynamic || !lists.is_empty() {
        true => Some(format!("{ty} {place}")),
        false => Some(ty.to_string()),
    }
}

fn identifier(name: &str) -> bool {
    let mut letters = name.chars();
    let starts = letters
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    let free = !syntax::reserved(name) && !matches!(name, "this" | "super" | "error");
    starts && letters.all(|c| c.is_ascii_alphanumeric() || c == '_') && free
}

fn selector(f: &Function) -> Option<u32> {
    let text = f.selector.as_deref()?;
    u32::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

/* A header is written when its signature hashes to the selector the code answers. A
function no signature is known for has no such header. Written out whole it still gets
one, under the name its selector gives it and with the types its code shows, so that it
is a function a compiler builds and the check can call. It then answers a selector of
its own, which the check knows to use in place of the original's. */
fn header(f: &Function, shape: &Shape, whole: bool) -> Option<String> {
    let names = shape.names || whole;
    let hashes = |s: &&str| Some(keccak::selector_u32(s)) == selector(f);
    let types: Vec<&str> = f.params.iter().map(|p| p.ty.as_str()).collect();
    let stand_in = format!("{}({})", f.name, types.join(","));
    let signature = match f.signature.as_deref().filter(hashes) {
        Some(known) => known,
        None if whole && f.signature.is_none() && f.name.starts_with("func_") => &stand_in,
        None => return None,
    };
    let (name, rest) = signature.split_once('(')?;
    let types = abi::split_top(rest.strip_suffix(')')?);
    if f.kind != FnKind::External || !identifier(name) || name == "_original" {
        return None;
    }
    let mut seen = BTreeSet::new();
    let own = |i: usize| f.params.get(i).map(|p| p.name.as_str());
    let all_named =
        (0..types.len()).all(|i| own(i).is_some_and(|n| identifier(n) && seen.insert(n)));
    let mut params = Vec::new();
    let mut slots = 0;
    for (i, ty) in types.iter().enumerate() {
        let ty = written(ty, "calldata")?;
        slots += 1 + usize::from(ty.ends_with("calldata"));
        params.push(match own(i).filter(|_| names && all_named) {
            Some(name) => format!("{ty} {name}"),
            None => ty,
        });
    }
    // The compiler keeps every decoded argument on its stack and reaches only sixteen
    // deep. A function with many arguments can make the whole file fail to build.
    if shape.few_arguments && slots > FEW {
        return None;
    }
    let results: Option<Vec<String>> = f.returns.iter().map(|t| written(t, "memory")).collect();
    let returns = match results.filter(|r| !r.is_empty()) {
        Some(r) => format!(" returns ({})", r.join(", ")),
        None => String::new(),
    };
    // A body reads its arguments by name, so one without all its names cannot be kept.
    if whole && !all_named {
        return None;
    }
    let mutability = match f.mutability {
        Mutability::Payable => " payable",
        Mutability::View if whole => " view",
        Mutability::Pure if whole => " pure",
        _ => "",
    };
    Some(format!(
        "function {name}({}) external{mutability}{returns}",
        params.join(", ")
    ))
}

// One odd event would make the compiler refuse the file and every name in it.
fn declarable(event: &str) -> bool {
    let Some((name, rest)) = event.split_once('(') else {
        return false;
    };
    let Some(inner) = rest.strip_suffix(')') else {
        return false;
    };
    let types = abi::split_top(inner).into_iter();
    let mut plain = types.map(|t| t.trim().trim_end_matches(" indexed").trim());
    identifier(name) && plain.all(|t| written(t, "memory").is_some())
}

/* An event as a file declares it. One known only by its first topic cannot be declared
by a name that hashes to the topic. It is declared anonymous with the topic as its first
indexed value and every other value a word, which is how the printer emits it. */
fn declared(event: &str) -> Option<String> {
    let Some((shape, _)) = event.split_once("; // topic0 ") else {
        return declarable(event).then(|| event.to_string());
    };
    let (name, rest) = shape.split_once('(')?;
    let values = abi::split_top(rest.strip_suffix(')')?);
    let word = |v: &str| match v.trim().ends_with(" indexed") {
        true => "uint256 indexed",
        false => "uint256",
    };
    let mut listed = vec!["bytes32 indexed"];
    listed.extend(values.into_iter().map(word));
    identifier(name).then(|| format!("{name}({}) anonymous", listed.join(", ")))
}

fn bytes_of(ty: &str) -> usize {
    let digits = |prefix: &str| {
        ty.strip_prefix(prefix)
            .and_then(|d| d.parse::<usize>().ok())
    };
    match ty {
        "address" => 20,
        "bool" => 1,
        _ if !elementary(ty) => 32,
        _ => digits("bytes").unwrap_or_else(|| digits("uint").or(digits("int")).unwrap_or(256) / 8),
    }
}

pub struct Layout {
    text: String,
    renamed: Vec<(String, String)>,
}

const WIDEST_GAP: u64 = 1 << 16;

/* Variables written down one after another so that each lands on the slot and the bytes
the code uses, for a contract's state and for the inside of a struct alike. The compiler
packs neighbours that fit into one slot, so a variable that sits alone in the original
gets padding before it wherever the compiler would pull it back. */
struct Packer {
    text: String,
    indent: &'static str,
    private: &'static str,
    next: u64,
    free: usize,
    pads: usize,
}

impl Packer {
    fn pad(&mut self, ty: &str) {
        self.pads += 1;
        let line = format!("{}{ty}{} _gap{};\n", self.indent, self.private, self.pads);
        self.text.push_str(&line);
    }

    fn reach(&mut self, at: u64, leading: usize, name: &str) -> Result<(), String> {
        if at < self.next || at - self.next > WIDEST_GAP {
            return Err(format!(
                "{name} is at slot {at:#x} after slot {:#x}",
                self.next
            ));
        }
        match at - self.next {
            0 if leading <= self.free => self.pad(&format!("bytes{}", self.free)),
            0 => {}
            1 => self.pad("uint256"),
            gap => self.pad(&format!("uint256[{gap}]")),
        }
        Ok(())
    }

    fn whole(&mut self, at: u64, ty: &str, name: &str, slots: u64) -> Result<(), String> {
        let size = bytes_of(ty);
        self.reach(at, size, name)?;
        self.text
            .push_str(&format!("{}{ty} {name};\n", self.indent));
        self.next = at + slots;
        self.free = 32 - size;
        Ok(())
    }

    fn fields(&mut self, at: u64, fields: &[(usize, usize, &str, String)]) -> Result<(), String> {
        let mut sorted: Vec<_> = fields.iter().collect();
        sorted.sort_by_key(|f| f.0);
        let first = sorted.first().map_or(32, |f| f.1);
        self.reach(at, first, sorted.first().map_or("", |f| f.3.as_str()))?;
        let mut cursor = 0usize;
        for (offset, size, ty, name) in sorted {
            if *offset < cursor || offset + size > 32 {
                return Err(format!("{name} does not fit its bytes of slot {at:#x}"));
            }
            if *offset > cursor {
                self.pad(&format!("bytes{}", offset - cursor));
            }
            self.text
                .push_str(&format!("{}{ty} {name};\n", self.indent));
            cursor = offset + size;
        }
        self.next = at + 1;
        self.free = 32 - cursor;
        Ok(())
    }
}

fn field_list<'a>(
    fields: &'a [crate::decompile::StorageField],
    name: &mut dyn FnMut(&str) -> Result<String, String>,
) -> Result<Vec<(usize, usize, &'a str, String)>, String> {
    let mut listed = Vec::new();
    for f in fields {
        let size = bytes_of(&f.ty);
        if f.bits as usize != 8 * size || !elementary(&f.ty) {
            return Err(format!("{} is {} bits of type {}", f.name, f.bits, f.ty));
        }
        listed.push((f.offset as usize, size, f.ty.as_str(), name(&f.name)?));
    }
    Ok(listed)
}

fn structure(v: &crate::decompile::StorageVar) -> Result<(String, u64), String> {
    let mut packer = Packer {
        text: String::new(),
        indent: "        ",
        private: "",
        next: 0,
        free: 0,
        pads: 0,
    };
    let mut used = BTreeSet::new();
    let mut name = |n: &str| match identifier(n) && used.insert(n.to_string()) {
        true => Ok(n.to_string()),
        false => Err(format!("{n} cannot be named in a struct")),
    };
    let mut members: Vec<_> = v.members.iter().collect();
    members.sort_by_key(|m| m.offset);
    for m in members {
        match m.fields.is_empty() {
            true => packer.whole(m.offset, &m.ty, &name(&m.name)?, 1)?,
            false => packer.fields(m.offset, &field_list(&m.fields, &mut name)?)?,
        }
    }
    let text = format!("    struct {} {{\n{}    }}\n", v.struct_name(), packer.text);
    Ok((text, packer.next))
}

fn place(
    packer: &mut Packer,
    structs: &mut String,
    at: u64,
    until: Option<u64>,
    v: &crate::decompile::StorageVar,
    name: &mut dyn FnMut(&str) -> Result<String, String>,
) -> Result<(), String> {
    if !v.fields.is_empty() {
        return packer.fields(at, &field_list(&v.fields, name)?);
    }
    let mut slots = 1;
    let mut declared = String::new();
    if !v.members.is_empty() {
        let (text, span) = structure(v)?;
        declared = text;
        // Held directly, a struct takes all its slots. Behind a mapping or a list
        // it takes one.
        if !v.ty.contains("=>") && !v.ty.contains('[') {
            slots = span;
        }
    }
    let mut ty = v.declared_type();
    if v.fixed_array {
        let (element, count) = v.ty.rsplit_once('[').unwrap_or((&v.ty, ""));
        /* The code never says how long a fixed array is. It ends no later than the next
        variable begins, and an author rarely leaves slots unused after one. */
        let to_next = until.map(|next| next.saturating_sub(at));
        let to_next = to_next.filter(|n| (1..=WIDEST_GAP).contains(n));
        let count = count.trim_end_matches(']').parse().ok().or(to_next);
        let whole_words = bytes_of(element) == 32 && v.members.is_empty();
        slots = count
            .filter(|_| whole_words)
            .ok_or_else(|| format!("{} is a fixed array of {}", v.name, v.ty))?;
        ty = format!("{element}[{slots}]");
    }
    packer.whole(at, &ty, &name(&v.name)?, slots)?;
    structs.push_str(&declared);
    Ok(())
}

/* A variable this cannot express is left undeclared, and so is one at a slot too far to
count to. The next one is padded out to its own slot all the same. A function that
names an undeclared variable will not build, and stays in its exact form. */
fn layout(c: &Contract, taken: &BTreeSet<&str>, public: &[(usize, String)]) -> Layout {
    let slot = |text: &str| u64::from_str_radix(text.trim_start_matches("0x"), 16).ok();
    let placed = c.storage.iter().filter_map(|v| Some((slot(&v.slot)?, v)));
    let mut vars: Vec<(u64, &crate::decompile::StorageVar)> = placed.collect();
    vars.sort_by_key(|(at, _)| *at);
    let mut renamed = Vec::new();
    let mut used = BTreeSet::new();
    let mut name = |n: &str| {
        let read_by = public.iter().find(|(_, var)| var == n);
        let fresh = match (read_by, taken.contains(n)) {
            (Some((getter, _)), _) => c.functions[*getter].name.clone(),
            (None, true) => format!("_{n}"),
            (None, false) => n.to_string(),
        };
        if !identifier(&fresh) || taken.contains(fresh.as_str()) || !used.insert(fresh.clone()) {
            return Err(format!("{n} cannot be named"));
        }
        if fresh != n {
            renamed.push((n.to_string(), fresh.clone()));
        }
        Ok(match read_by {
            Some(_) => format!("public {fresh}"),
            None => fresh,
        })
    };
    let mut structs = String::new();
    let mut packer = Packer {
        text: String::new(),
        indent: "    ",
        private: " private",
        next: 0,
        free: 0,
        pads: 0,
    };
    let trace = std::env::var_os("EVMDEC_RAISE_TRACE").is_some();
    for (i, (at, v)) in vars.iter().enumerate() {
        let before = packer.text.len();
        let until = vars.get(i + 1).map(|(next, _)| *next);
        if let Err(why) = place(&mut packer, &mut structs, *at, until, v, &mut name) {
            packer.text.truncate(before);
            if trace {
                eprintln!("left undeclared: {why}");
            }
        }
    }
    if !structs.is_empty() {
        structs.push('\n');
    }
    let mut text = format!("{structs}{}", packer.text);
    // A struct takes the name of the variable that holds it, once that name is a real one.
    for (old, new) in &renamed {
        let Some(number) = old.strip_prefix("stor_") else {
            continue;
        };
        let bare = new.trim_start_matches('_');
        let mut letters = bare.chars();
        let Some(first) = letters.next() else {
            continue;
        };
        let named = format!("{}{}Entry", first.to_ascii_uppercase(), letters.as_str());
        for after in [" ", ")", "["] {
            text = text.replace(
                &format!("Struct_{number}{after}"),
                &format!("{named}{after}"),
            );
        }
    }
    Layout { text, renamed }
}

fn renamed(text: &str, names: &[(String, String)]) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    let mut before = ' ';
    while let Some(c) = rest.chars().next() {
        if c == '"' {
            let end = rest[1..].find('"').map_or(rest.len(), |i| i + 2);
            out.push_str(&rest[..end]);
            rest = &rest[end..];
            before = '"';
            continue;
        }
        if !(c.is_ascii_alphabetic() || c == '_') || word(before) || before == '.' {
            out.push(c);
            before = c;
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let end = rest.find(|c: char| !word(c)).unwrap_or(rest.len());
        let (name, after) = rest.split_at(end);
        let called = after.trim_start().starts_with('(');
        let new = names.iter().find(|(old, _)| old == name && !called);
        out.push_str(new.map_or(name, |(_, new)| new));
        before = 'a';
        rest = after;
    }
    out
}

pub struct Plain<'a> {
    functions: &'a BTreeSet<usize>,
    layout: &'a Layout,
    // Functions that only read one variable. The variable is declared public under the
    // function's name and the compiler writes the function.
    public: &'a BTreeSet<usize>,
    // Nothing is left in its exact form, so the translation of the bytecode can go.
    clean: bool,
    // Functions the compiler found to read or write more than their header said.
    relaxed: &'a BTreeMap<usize, Reach>,
    // No compiler will see this text. A function no signature gives a header to is
    // then written under the name its selector has, where a checked file leaves it out.
    drafted: bool,
    // Functions the compiler found to hold more values at once than it can reach.
    packed: &'a BTreeSet<usize>,
    called: &'a Called,
    // Helpers kept as the code they are, for the functions written out to call.
    bridged: &'a BTreeMap<usize, Bridge>,
    // Functions that read the ether sent with a call the code itself refuses.
    paid: &'a BTreeSet<usize>,
    // What stands above a function left as its code: the text it would have had.
    notes: &'a BTreeMap<usize, String>,
    // Functions written with every place in memory as the number the code has for it,
    // each known by where its code starts.
    numbered: &'a BTreeSet<usize>,
}

/* A helper whose text the compiler refuses is still the code it was. That code is kept,
block by block as the exact form keeps it, behind a function with the header the text
would have had. The function lays out the machine's stack as a call to the helper finds
it, runs the code until it goes back, and hands on what the code left. So the functions
that call the helper stay text, where they used to go back to the exact form with it. */
#[derive(Clone, Debug)]
pub struct Bridge {
    entry: usize,
    starts: Vec<usize>,
    // How many values the helper takes off the stack, the address to go back to among
    // them, and how many it leaves.
    taken: usize,
    left: usize,
    back: usize,
    // How far down the stack each argument of the header lies, and where among the
    // values left each result lies.
    given: Vec<usize>,
    results: Vec<usize>,
}

/* The machine's stack lies at a fixed place far above anything the code can reach: to
use memory up to there costs more gas than a block holds. It is not taken from free
memory, as what a helper leaves behind in memory has to lie where the original left it.
Code that reads past a short text it has just written gives back those leftovers. */
const STACK: u64 = 0x100_0000;

fn bridge(c: &Contract, i: usize) -> Option<Bridge> {
    use crate::cfg::AVal;
    let f = &c.functions[i];
    let (slots, back) = f.lifted.as_ref()?.frame.clone()?;
    let (prog, graph) = c.graph.as_deref()?;
    let block = *prog.block_at_pc.get(&f.pc)?;
    let unit = graph.functions.get(&block)?;
    let exit = unit.exits.first()?;
    let passed =
        |e: &crate::cfg::Exit| -> Vec<bool> { e.pushed.iter().map(AVal::passes_through).collect() };
    let same = |e: &crate::cfg::Exit| {
        e.consumed == exit.consumed && e.via == exit.via && passed(e) == passed(exit)
    };
    let words = |ty: &String| elementary(ty);
    let typed = f.params.iter().all(|p| words(&p.ty)) && f.returns.iter().all(words);
    let shown = f.kind == FnKind::Internal && !f.inlined && f.n_args == slots.len();
    let returns = f.returns.len() == f.n_rets || f.returns.is_empty();
    if !shown
        || !typed
        || !returns
        || !unit.exits.iter().all(same)
        || exit.via != AVal::Slot(back as u16)
    {
        return None;
    }
    let taken = usize::from(exit.consumed);
    let given: Vec<usize> = (0..f.n_args)
        .map(|idx| slots[slots.len() - 1 - idx] as usize)
        .collect();
    let results: Vec<usize> = (0..exit.pushed.len())
        .filter(|p| !passed(exit)[*p])
        .collect();
    let within = given.iter().all(|slot| *slot < taken) && (back as usize) < taken;
    if !within || results.len() != f.n_rets {
        return None;
    }
    let code = &c.info.runtime;
    let end = c.info.metadata.as_ref().map_or(code.len(), |m| m.offset);
    // Code that asks how much memory is in use cannot be kept this way.
    let starts = exact::reached(code, end, f.pc);
    exact::machine(code, end, true, &starts, 0)?;
    Some(Bridge {
        entry: f.pc,
        starts,
        taken,
        left: exit.pushed.len(),
        back: back as usize,
        given,
        results,
    })
}

// The function that stands for a helper kept as code.
fn bridged(f: &Function, b: &Bridge) -> String {
    let place = |slot: usize| 32 * (b.taken - 1 - slot);
    let params: Vec<String> = (0..f.n_args)
        .map(|i| {
            format!(
                "{} a{i}",
                f.params.get(i).map_or("uint256", |p| p.ty.as_str())
            )
        })
        .collect();
    let returns: Vec<String> = (0..f.n_rets)
        .map(|j| {
            format!(
                "{} r{j}",
                f.returns.get(j).map_or("uint256", String::as_str)
            )
        })
        .collect();
    let returns = match returns.is_empty() {
        true => String::new(),
        false => format!(" returns ({})", returns.join(", ")),
    };
    let mut laid = format!(
        "            mstore(add(base, {:#x}), {:#x})\n",
        place(b.back),
        exact::BACK
    );
    for slot in (0..b.taken).filter(|slot| *slot != b.back) {
        let value = match b.given.iter().position(|given| *given == slot) {
            Some(i) => format!("a{i}"),
            None => "0".to_string(),
        };
        laid.push_str(&format!(
            "            mstore(add(base, {:#x}), {value})\n",
            place(slot)
        ));
    }
    let handed: String = b
        .results
        .iter()
        .enumerate()
        .map(|(j, at)| {
            format!(
                "            r{j} := mload(sub(top, {:#x}))\n",
                32 * (b.left - at)
            )
        })
        .collect();
    format!(
        "    function {}({}) private{returns} {{
        uint256 top;
        assembly {{
            let base := {STACK:#x}
{laid}            top := add(base, {:#x})
        }}
        top = _machine({:#x}, top);
        assembly {{
{handed}        }}
    }}

",
        f.name,
        params.join(", "),
        32 * b.taken,
        b.entry
    )
}

// The functions of other contracts the text calls by name: for each interface and
// signature, the rest of its declaration.
type Called = RefCell<BTreeMap<(String, String), String>>;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Reach {
    Reads,
    Writes,
}

/* What a function may touch was worked out before its helpers were folded into it. The
compiler says where a header promises too little, and the header is then widened. */
fn widened(head: String, reach: Option<&Reach>) -> String {
    match reach {
        Some(Reach::Reads) => head.replacen(" pure", " view", 1),
        Some(Reach::Writes) => head.replacen(" pure", "", 1).replacen(" view", "", 1),
        None => head,
    }
}

/* A function the code lets no ether into can still read how much was sent, and a
compiler lets only a function that takes ether do that. So it is declared as taking
some and turns a call away itself, as the code does. */
fn taking_value(head: String, text: String, paid: bool) -> (String, String) {
    if !paid || head.contains(" payable") {
        return (head, text);
    }
    let stated = [" external view", " external pure", " external"];
    let Some(word) = stated.iter().find(|word| head.contains(**word)) else {
        return (head, text);
    };
    let head = head.replacen(word, " external payable", 1);
    (head, format!("        require(msg.value == 0);\n{text}"))
}

/* A test a decoder makes on where a dynamic argument lies and how long it is. The
compiler makes these itself for a header that declares the argument. Such a test weighs
places in the call data against its length or the most a decoder allows, and nothing the
author named. */
fn decoder_test(code: &str) -> bool {
    let test = code
        .strip_prefix("require(")
        .and_then(|c| c.strip_suffix(");"));
    let Some(test) = test else {
        return false;
    };
    let bounds = ["msg.data.length", "type(uint64).max", "2**32"];
    let mut rest = test.to_string();
    for known in bounds.iter().chain(&["_calldata(", "int256("]) {
        rest = rest.replace(known, "");
    }
    // A test against the end of the call data may go through a length worked out before.
    let local = test.contains("msg.data.length");
    let plain = |c: char| c.is_ascii_digit() || " ()+-*<>=!&|".contains(c) || (local && c == 'v');
    bounds.iter().any(|b| test.contains(b)) && rest.chars().all(plain)
}

fn body(c: &Contract, f: &Function, plain: &Plain<'_>) -> String {
    let payable = f.kind == FnKind::Internal || f.mutability == Mutability::Payable;
    // The compiler makes this test itself for a function that takes no ether, and
    // does not let such a function read the value.
    let external = f.kind == FnKind::External;
    let own = |l: &&str| {
        let code = l.trim();
        // So is the test that the call data is long enough for the arguments.
        let long_enough = code.strip_prefix("require(msg.data.length - 4 >= ");
        let counted = long_enough.and_then(|rest| rest.strip_suffix(");"));
        let sized = counted.is_some_and(|n| n.parse::<usize>().is_ok());
        /* Text that is only read leaves a decoder's tests to the header, whose words
        say them, also where the code makes them in steps that wrap. A file that is
        built keeps those: there the header's tests have to be the code's. */
        let read_only = c.refused == Refused::LeftAsText;
        let unmarked = code.replace("unchecked(", "(");
        let decoded = decoder_test(code) || (read_only && decoder_test(&unmarked));
        let made = external && (sized || decoded);
        // Framed code tests each address it is given, as the compiler does for a header.
        let high = code.strip_prefix("require(");
        let high = high.and_then(|rest| rest.strip_suffix(" >> 160 == 0);"));
        let address = |name: &str| f.params.iter().any(|p| p.name == name && p.ty == "address");
        let tested = external && f.framed.is_some() && high.is_some_and(address);
        // Tron's compiler also turns away tokens for a function that takes no value.
        let tokens = [
            "require(msg.tokenid == 0);",
            "require(msg.tokenvalue == 0);",
        ];
        let unpaid = code == "require(msg.value == 0);" || tokens.contains(&code);
        (payable || !unpaid) && !made && !tested
    };
    let buildable = !plain.drafted || c.refused == Refused::KeptAsCode;
    /* A function that takes no ether is not let read the value sent, and the compiler
    has already refused a call that sent any. Where code tests the value together with
    something else, the value in that test is the nothing it has to be. */
    let unpaid = |l: String| {
        let code = l.trim_start();
        let joined = code.starts_with("require(msg.value | ") && code.ends_with(" == 0);");
        match external && !payable && buildable && joined {
            true => l.replace("msg.value", "0"),
            false => l,
        }
    };
    let framed = f.framed.as_ref().filter(|_| !plain.drafted);
    let by_number = f.numbered.as_deref();
    let by_number = by_number.filter(|_| plain.numbered.contains(&f.pc));
    let code = by_number.unwrap_or(f.code.as_str());
    let code = framed.map_or(code, |(text, _)| text.as_str());
    let mut lines: Vec<String> = code
        .lines()
        .filter(own)
        .map(one_value)
        .map(unpaid)
        .collect();
    // The memory of the code is the file's own before the compiler puts anything in it.
    let taken = frame_end(c).filter(|_| framed.is_some() && f.kind != FnKind::Internal);
    if let Some(end) = taken {
        lines.insert(0, format!("        _take({end:#x});"));
    }
    // Data written only for a failure goes first. What is left is what the checks on a
    // block's taking have to account for.
    let lines = match external {
        true => later_arguments_held(lines, f),
        false => lines,
    };
    let lines = without_writes_before_failure(answers_kept(held_strings(lines)));
    let lines = failure_selector_read(lines);
    let walked = RefCell::default();
    let quiet_own = |name: &str| quiet_helper(c, name, &[], &walked);
    let quiet_first = |name: &str| quiet_after_writes(c, name, &walked);
    let lines = scratch_taken_for_its_call(without_scratch_before_taking(lines), &quiet_own);
    let lines = untaken_blocks_named_with(ends_stated(lines), &quiet_own, &quiet_first);
    let lines = unplaced_blocks_refused(without_unread_blocks(lines));
    let lines = without_dead_stores(lines);
    let mut lines = shared_tails(copies_kept_for(
        pushed(without_unread_blocks(lines)),
        buildable,
    ));
    if lines.last().is_some_and(|l| l == "        return;") {
        lines.pop();
    }
    let text = renamed(&lines.join("\n"), &plain.layout.renamed);
    let text = checksummed(&text);
    let text = match version(c).is_some_and(|v| v < RENAMED) {
        true => text.replace("block.prevrandao", "block.difficulty"),
        false => text,
    };
    let text = unused_answers(&text);
    let text = saved_as_stored(c, &plain.layout.renamed, &text);
    let text = through_accessors(&text, &hashed_variables(c));
    let text = through_items(&text, &lists_without_length(c, &plain.layout.renamed));
    let text = match buildable {
        false => text,
        true => {
            let text = through_slots(&copies_called(&text), framed.is_some(), &plain.layout.text);
            let text = through_raw_strings(c, f, &plain.layout.renamed, &text);
            match c.compiler.kind == Kind::Vyper {
                true => through_vyper_maps(c, f, &plain.layout.renamed, &text),
                false => text,
            }
        }
    };
    let head = crate::decompile::fmt_function_header(f);
    let named = c.functions.iter().map(|f| f.name.as_str());
    let stored = plain.layout.renamed.iter().map(|(_, to)| to.as_str());
    let taken: BTreeSet<&str> = named.chain(stored).chain(words_of(&head)).collect();
    let validated = version(c).is_none_or(|v| v >= (0, 8, 0));
    let text = typed_calls(&text, taken, validated, plain.called);
    let declared = declarations(c, f, &text);
    let text = returned_as_declared(&f.returns, &declared, &text);
    let marked = text.lines().enumerate().map(|(i, line)| {
        let placed = unchecked_statement(line);
        let placed = match placed == line {
            true => unchecked_ahead(line, i).unwrap_or(placed),
            false => placed,
        };
        wrapping_calls(&placed)
    });
    let marked: Vec<String> = marked.collect();
    let text = placed(&marked.join("\n"), &declared);
    // Arithmetic before 0.8 wraps. In a current file only an unchecked block does.
    let wraps = ["+", "*", " - ", "-=", "(-", " / "]
        .iter()
        .any(|sign| text.contains(sign));
    // Code that tests its arithmetic has each untested step marked on its own.
    let tested = c.compiler.kind == Kind::Solc && c.compiler.checked_arithmetic;
    if version(c).is_some() || tested || !wraps {
        return format!("{text}\n");
    }
    let inner: String = text.lines().map(|l| format!("    {l}\n")).collect();
    format!("        unchecked {{\n{inner}        }}\n")
}

/* A compiler keeps the values of a function on a stack it can reach sixteen deep, and
refuses a function that needs more at once. An author then moves values into a struct in
memory, and so does this: the values the body declares become the fields of one struct,
which is one value on the stack. A value an assembly line names stays where it is, as
assembly cannot name a field. */
fn locals_in_memory(function: &str, text: &str) -> Option<(String, String)> {
    let declared = |line: &str| -> Option<(String, String, Option<String>)> {
        let code = line.trim().strip_suffix(';')?;
        let (left, value) = match code.split_once(" = ") {
            Some((left, value)) => (left, Some(value.to_string())),
            None => (code, None),
        };
        let (ty, name) = left.rsplit_once(' ')?;
        let held = ty.strip_suffix(" memory").unwrap_or(ty);
        let typed = elementary(held) || matches!(held, "bytes" | "string");
        (typed && identifier(name)).then(|| (held.to_string(), name.to_string(), value))
    };
    let in_assembly = |name: &str| {
        let lines = text
            .lines()
            .filter(|l| l.trim_start().starts_with("assembly"));
        lines.clone().any(|l| mentions(l, name))
    };
    let mut fields: Vec<(String, String)> = Vec::new();
    let mut lines: Vec<String> = Vec::new();
    for line in text.lines() {
        let Some((ty, name, value)) = declared(line).filter(|(_, n, _)| !in_assembly(n)) else {
            lines.push(line.to_string());
            continue;
        };
        match fields.iter().find(|(_, field)| *field == name) {
            Some((as_before, _)) if *as_before != ty => return None,
            Some(_) => {}
            None => fields.push((ty, name.clone())),
        }
        if let Some(value) = value {
            let indent = &line[..line.len() - line.trim_start().len()];
            lines.push(format!("{indent}{name} = {value};"));
        }
    }
    if fields.is_empty() {
        return None;
    }
    let held = ["m", "locals", "held"]
        .into_iter()
        .find(|n| !mentions(text, n))?;
    let named: Vec<(String, String)> = fields
        .iter()
        .map(|(_, name)| (name.clone(), format!("{held}.{name}")))
        .collect();
    let members: String = fields
        .iter()
        .map(|(ty, name)| format!("        {ty} {name};\n"))
        .collect();
    let kept = format!("    struct Locals_{function} {{\n{members}    }}\n\n");
    let body = renamed(&lines.join("\n"), &named);
    let opened = format!("        Locals_{function} memory {held};\n{body}\n");
    Some((kept, opened))
}

fn packed_body(c: &Contract, f: &Function, i: usize, plain: &Plain<'_>) -> (String, String) {
    let text = body(c, f, plain);
    let packed = plain.packed.contains(&i);
    match packed.then(|| locals_in_memory(&f.name, &text)).flatten() {
        Some(moved) => moved,
        None => (String::new(), text),
    }
}

// An argument whose place in memory the body takes is declared as held in memory.
fn held_in_memory(head: &str, body: &str) -> String {
    let mut head = head.to_string();
    /* A body that hands the length of the call data to a helper decodes its arguments
    itself, into memory. A decoder into memory fails for a list too long to hold before
    it asks whether the list is all there, and one that leaves the list where it is
    asks only the second. The header has to make the compiler ask as the code does. */
    if body.contains("(int256(msg.data.length), ") {
        head = head.replace(" calldata ", " memory ");
    }
    for line in body.lines() {
        let taken = line.trim_start().strip_prefix("assembly { ptr");
        let name = taken.and_then(|t| t.split_once(" := ")?.1.strip_suffix(" }"));
        if let Some(name) = name {
            head = head.replace(&format!(" calldata {name}"), &format!(" memory {name}"));
        }
    }
    head
}

// The compiler takes forty hex digits for an address and refuses one whose letters are
// not in the case the address's own hash gives them.
fn checksummed(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("0x") {
        let digits = &rest[at + 2..];
        let end = digits
            .find(|c: char| !c.is_ascii_hexdigit())
            .unwrap_or(digits.len());
        let joined = rest[..at]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_ascii_alphanumeric());
        out.push_str(&rest[..at + 2]);
        if end == 40 && !joined {
            let lower = digits[..40].to_ascii_lowercase();
            let hash = keccak::keccak256(lower.as_bytes());
            for (i, c) in lower.chars().enumerate() {
                let nibble = (hash[i / 2] >> (4 * (1 - i % 2))) & 0xf;
                out.push(if nibble >= 8 {
                    c.to_ascii_uppercase()
                } else {
                    c
                });
            }
        } else {
            // A number one digit off that length is refused as a miswritten address, and
            // read as a number with two zeros before it.
            if matches!(end, 39 | 41) && !joined {
                out.push_str("00");
            }
            out.push_str(&digits[..end]);
        }
        rest = &digits[end..];
    }
    out.push_str(rest);
    out
}

// The data a call gave back is only kept where something reads it.
fn unused_answers(text: &str) -> String {
    let mut out = text.to_string();
    let mut from = 0;
    while let Some(at) = out[from..].find(", returned_") {
        let start = from + at;
        let digits = out[start + 11..]
            .chars()
            .take_while(char::is_ascii_digit)
            .count();
        let name = out[start + 2..start + 11 + digits].to_string();
        from = start + 2;
        let closes = out[start + 11 + digits..].starts_with(") = ");
        if closes && out.matches(name.as_str()).count() == 1 {
            out.replace_range(start + 2..start + 11 + digits, "");
        }
    }
    out
}

/* A compiler before 0.8 copies each `bytes` or text argument into memory before the
function's own code runs. The first lands at a fixed place, which the printer knows. Each
later one lands behind the one before, at a place worked out from the lengths. A file
declares the argument as held in memory and the compiler makes the copy, so the three
lines that make it go, and the place the code worked out is the argument's own. */
fn later_arguments_held(mut lines: Vec<String>, f: &Function) -> Vec<String> {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let made = |l: &String| {
        let code = l.trim_start();
        raw_write(code).unwrap_or_else(|| code.to_string())
    };
    let behind = |place: &str, by: u64| match place.rsplit_once(" + ") {
        Some((base, fixed)) if fixed.parse::<u64>().is_ok() => {
            format!("{base} + {}", fixed.parse::<u64>().unwrap_or(0) + by)
        }
        _ => format!("{place} + {by}"),
    };
    let simple = f
        .params
        .iter()
        .all(|p| !p.ty.contains(['[', '(']) || p.ty.ends_with("[]"));
    let mut at = 0;
    while simple && at + 1 < lines.len() {
        let (length_kept, copied) = (made(&lines[at]), made(&lines[at + 1]));
        let held = (|| {
            let (place, length) = length_kept
                .strip_prefix("_store(")?
                .strip_suffix(");")?
                .split_once(", ")?;
            let head = length
                .strip_prefix("_calldata(_calldata(")?
                .strip_suffix(") + 4)")?;
            let index = head.parse::<usize>().ok()?.checked_sub(4)? / 32;
            let p = f
                .params
                .get(index)
                .filter(|p| matches!(p.ty.as_str(), "bytes" | "string"))?;
            let data = behind(place, 32);
            let copy = format!("_copy_calldata({data}, _calldata({head}) + 36, {length});");
            (copied == copy).then(|| {
                (
                    place.to_string(),
                    p.name.clone(),
                    format!("_store({data} + {length}, 0);"),
                )
            })
        })();
        let Some((place, name, padded)) = held else {
            at += 1;
            continue;
        };
        let taken = lines.iter().flat_map(|l| blocks_named(l));
        let number = taken
            .filter_map(|b| b[3..].parse::<u32>().ok())
            .max()
            .unwrap_or(0)
            + 1;
        let pad = " ".repeat(lines[at].len() - lines[at].trim_start().len());
        let ends = at + 2 + usize::from(lines.get(at + 2).is_some_and(|l| made(l) == padded));
        lines.splice(
            at..ends,
            [format!("{pad}assembly {{ ptr{number} := {name} }}")],
        );
        let named = format!("ptr{number}");
        for line in lines[at + 1..].iter_mut() {
            let mut out = String::with_capacity(line.len());
            let mut rest = line.as_str();
            while let Some(found) = rest.find(&place) {
                let after = &rest[found + place.len()..];
                let whole = !rest[..found].ends_with(word) && !after.starts_with(word);
                out.push_str(&rest[..found]);
                out.push_str(if whole { &named } else { &place });
                rest = after;
            }
            out.push_str(rest);
            *line = out;
        }
        at += 1;
    }
    lines
}

/* A string put in memory to be handed to a helper. The printer shows it as a block, or
as a length and the bytes after it. In source it is the string, and the helper takes
the place it lies at. */
fn held_strings(mut lines: Vec<String>) -> Vec<String> {
    let literal = |code: &str, block: &str| {
        let text = code
            .strip_prefix(block)?
            .strip_prefix(" = memory(")?
            .strip_suffix(");")?;
        let plain = text.len() >= 2 && text.starts_with('"') && text.ends_with('"');
        (plain && !text[1..text.len() - 1].contains('"')).then(|| text.to_string())
    };
    for i in 0..lines.len() {
        let indent = lines[i].len() - lines[i].trim_start().len();
        let code = lines[i].trim_start().to_string();
        let block = blocks_named(&code).first().map(|b| b.to_string());
        let Some(block) = block else {
            continue;
        };
        if let Some(text) = literal(&code, &block) {
            lines[i] = format!("{}{block} = _pointer({text});", " ".repeat(indent));
            continue;
        }
        let raw = code.strip_prefix(&format!("mem[{block}] = "));
        let stored = code.strip_prefix(&format!("_store({block}, "));
        let stored = stored.and_then(|l| l.strip_suffix(");"));
        let length = raw.and_then(|l| l.strip_suffix(';')).or(stored);
        let length = length.and_then(|l| l.parse::<usize>().ok());
        let bytes = format!("mem[{block} + 32:+{}] = \"", length.unwrap_or(0));
        let next = lines.get(i + 1).map(|l| l.trim_start().to_string());
        let text = next
            .as_deref()
            .and_then(|l| l.strip_prefix(bytes.as_str())?.strip_suffix("\";"));
        // An escape makes the text longer than the bytes it stands for.
        let Some(text) = text.filter(|t| Some(t.len()) == length && !t.contains('\\')) else {
            continue;
        };
        lines[i] = format!("{}{block} = _pointer(\"{text}\");", " ".repeat(indent));
        lines[i + 1] = String::new();
        // The string is its own block, so the taking of one for it goes too.
        let whole = 32 + text.len().div_ceil(32) * 32;
        let taking = format!("{block} = _free(); _take({block} + {whole});");
        if i > 0 && lines[i - 1].trim_start() == taking {
            lines[i - 1] = String::new();
        }
    }
    lines.retain(|l| !l.is_empty());
    lines
}

fn numbered_name<'a>(text: &'a str, prefix: &str) -> Option<&'a str> {
    let digits = text.strip_prefix(prefix)?;
    let count = digits.chars().take_while(char::is_ascii_digit).count();
    (count > 0).then(|| &text[..prefix.len() + count])
}

/* What a compiler writes for `(bool ok, bytes memory data) = target.call(...)`: where
the call answered nothing the data is the empty string every contract keeps, and
otherwise a block the answer is copied into. The code reads the data through the address
of whichever it was. In a file the call gives the data itself, so the copying goes and a
read through the address is a read of the data. */
fn answers_kept(lines: Vec<String>) -> Vec<String> {
    const EMPTY: &str = "96";
    let code: Vec<&str> = lines.iter().map(|l| l.trim()).collect();
    let copied = |at: usize, held: &str| -> Option<usize> {
        let taken = code.get(at)?.contains(" = _free(); _take(");
        let first = at + usize::from(taken);
        let kept = code.get(first + 2)?.strip_prefix(held)?;
        let block = kept.strip_prefix(" = ")?.strip_suffix(';')?;
        let size = "_returndatasize()";
        let stored = [
            format!("_store({block}, {size});"),
            format!("mem[{block}] = {size};"),
        ];
        let moved = [
            format!("_copy_returned({block} + 32, 0x0, {size});"),
            format!("mem[{block} + 32:+{size}] = returndata[0:+{size}];"),
        ];
        let shaped = numbered_name(block, "ptr") == Some(block)
            && stored.iter().any(|l| l == code[first])
            && moved.iter().any(|l| l == code[first + 1])
            && (!taken || code[at].starts_with(&format!("{block} = _free();")));
        shaped.then_some(3 + usize::from(taken))
    };
    let found = (0..code.len()).find_map(|i| {
        let empty_first = match code[i] {
            "if (_returndatasize() == 0) {" => true,
            "if (_returndatasize() != 0) {" => false,
            _ => return None,
        };
        let (none, some) = match empty_first {
            true => (i + 1, i + 3),
            false => (
                i + 1 + copied(i + 1, numbered_name(code.get(i + 2)?, "v")?)? + 1,
                i + 1,
            ),
        };
        let held = numbered_name(code.get(none)?, "v")?;
        let lines = copied(some, held)?;
        let other = match empty_first {
            true => i + 2,
            false => some + lines,
        };
        let end = i + 3 + lines;
        let shaped = code[none] == format!("{held} = {EMPTY};")
            && code.get(other) == Some(&"} else {")
            && code.get(end) == Some(&"}");
        let call = code[..i].iter().rev().find_map(|l| {
            let rest = &l[l.find("(success_")? + 1..];
            let flag = numbered_name(rest, "success_")?;
            Some(flag.trim_start_matches("success_"))
        })?;
        shaped.then(|| (i, end + 1 - i, held.to_string(), call.to_string()))
    });
    let Some((at, count, held, call)) = found else {
        return lines;
    };
    let data = format!("returned_{call}");
    let mut out: Vec<String> = Vec::new();
    let mut handed_on = false;
    for (i, line) in lines.iter().enumerate() {
        if i == at {
            out.push(String::new());
        }
        if (at..at + count).contains(&i) {
            continue;
        }
        let mut text = line.replace(&format!("_memory({held})"), &format!("{data}.length"));
        let word = format!("_memory({held} + ");
        while let Some(start) = text.find(&word) {
            let rest = &text[start + word.len()..];
            let digits = rest.chars().take_while(char::is_ascii_digit).count();
            let place = rest[..digits].parse::<u64>().ok().filter(|p| *p >= 32);
            let Some(place) = place.filter(|_| rest[digits..].starts_with(')')) else {
                break;
            };
            let read = format!("_word({data}, {})", place - 32);
            text.replace_range(start..start + word.len() + digits + 1, &read);
        }
        handed_on |= mentions(&text, &held);
        out.push(text);
    }
    // Where the code hands the address on, it is the address of the data the call gave.
    let pad = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
    match handed_on {
        true => out[at] = format!("{pad}{held} = _place({data});"),
        false => drop(out.remove(at)),
    }
    answers_kept(out)
}

fn blocks_named(text: &str) -> Vec<&str> {
    let starts = text.match_indices("ptr").filter(|(at, _)| {
        let before = text[..*at].chars().next_back();
        !before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
    });
    let named = starts.filter_map(|(at, _)| {
        let digits = text[at + 3..]
            .chars()
            .take_while(char::is_ascii_digit)
            .count();
        (digits > 0).then(|| &text[at..at + 3 + digits])
    });
    named.collect()
}

/* Code that tells one failure from another copies the first four bytes of what came
back to the first word of memory and reads them from there. A compiler uses that word
for its own work between two lines of a file, so the copy and the read are one call
that does both, which nothing can come between. That holds where the read is the next
thing the code does: the line after the copy, with nothing in it before the read. */
fn failure_selector_read(mut lines: Vec<String>) -> Vec<String> {
    const COPY: &str = "mem[0:+4] = returndata[0:+4];";
    const READ: &str = "_memory(0x0) >> 224";
    let mut at = 0;
    while at + 1 < lines.len() {
        let next = lines[at + 1].trim_start();
        let given = next.split_once(" = ").filter(|(name, _)| identifier(name));
        let assigned = given.is_some_and(|(_, value)| value.strip_suffix(';') == Some(READ));
        let tested = next.starts_with(&format!("if ({READ} == "));
        let once = next.matches("_memory(").count() == 1;
        if lines[at].trim_start() == COPY && once && (assigned || tested) {
            lines[at + 1] = lines[at + 1].replace(READ, "_returned_selector()");
            lines.remove(at);
        }
        at += 1;
    }
    lines
}

// Memory at a fixed place: the two scratch words and whatever old code keeps beside them.
const FIXED: &str = "fixed";

/* What reads memory, and which of the values it is handed is the place it reads from.
A hash, a log and the making of a contract read what lies there as much as a plain read
does, so a write they read is not one nothing reads. */
const READERS: [(&str, usize); 17] = [
    ("mem[", 0),
    ("_memory(", 0),
    ("_range(", 0),
    ("_bytes(", 0),
    ("_return(", 0),
    ("_revert(", 0),
    ("_keccak(", 0),
    ("_words(", 0),
    ("_string(", 0),
    ("_log0(", 0),
    ("_log1(", 0),
    ("_log2(", 0),
    ("_log3(", 0),
    ("_log4(", 0),
    ("_copy(", 1),
    ("_create(", 1),
    ("_create2(", 1),
];

fn fixed_read(text: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    READERS.iter().any(|(reader, place)| {
        text.match_indices(reader).any(|(at, held)| {
            let apart = !text[..at].ends_with(word);
            let handed = &text[at + held.len()..];
            let end = match reader.ends_with('[') {
                true => closing(handed, '[', ']'),
                false => close_of(handed),
            };
            let handed = &handed[..end.unwrap_or(handed.len())];
            let read = abi::split_top(handed).into_iter().nth(*place);
            apart
                && read.is_some_and(|at| at.trim_start().starts_with(|c: char| c.is_ascii_digit()))
        })
    })
}

/* The block a line writes to, when the line is a write to memory and the block is one
this function took for itself or a fixed place. A write through any other address is
not counted as one. Nothing here can tell what it lands on. */
fn written_block(line: &str) -> Option<&str> {
    let code = line.trim_start();
    let (target, _) = code.split_once(" = ").filter(|_| code.ends_with(';'))?;
    let inside = target
        .strip_prefix("mem[")
        .filter(|_| target.ends_with(']'));
    let place = inside.unwrap_or(target);
    let named = blocks_named(place)
        .first()
        .copied()
        .filter(|b| place.starts_with(b));
    match (named, inside) {
        (Some(block), Some(_)) => Some(block),
        (Some(block), None) => (block == target).then_some(block),
        (None, Some(at)) => at
            .starts_with(|c: char| c.is_ascii_digit())
            .then_some(FIXED),
        (None, None) => None,
    }
}

/* A write to memory does nothing a caller can see. It matters through what reads it,
and the printer shows most readers by what they mean: an event with its values, a
call with its arguments, a return with its result. A block no line reads any more
has its writes left out. A block some line still reads as raw memory keeps them, and
the function then fails to build and stays exact. */
fn without_dead_stores(lines: Vec<String>) -> Vec<String> {
    fn read_by(line: &str) -> Vec<&str> {
        let mut read = blocks_named(line);
        read.extend(fixed_read(line).then_some(FIXED));
        read
    }
    let mut live: BTreeSet<&str> = BTreeSet::new();
    for line in lines.iter().filter(|l| written_block(l).is_none()) {
        live.extend(read_by(line));
    }
    // A write that is kept reads what it copies from, and that keeps other writes.
    loop {
        let before = live.len();
        for line in &lines {
            let Some(block) = written_block(line).filter(|b| live.contains(b)) else {
                continue;
            };
            let from = line.split_once(" = ").map_or("", |(_, value)| value);
            live.extend(read_by(from));
            live.insert(block);
        }
        if live.len() == before {
            break;
        }
    }
    let shared = takes_in_a_loop(&lines);
    let untaken = |block: &str| block != FIXED && placings(&lines, block).is_empty();
    let kept = |l: &String| {
        let stays = |block: &str| live.contains(block) || (shared && untaken(block));
        fails_by_its_size(l) || written_block(l).is_none_or(stays)
    };
    let kept: Vec<bool> = lines.iter().map(kept).collect();
    let mut keep = kept.into_iter();
    lines
        .into_iter()
        .filter(|_| keep.next() == Some(true))
        .collect()
}

/* A failure undoes everything, memory included. A write to memory that nothing but the
failure after it can read does nothing, whatever else the block it lands in is used
for on another path. */
fn without_writes_before_failure(lines: Vec<String>) -> Vec<String> {
    let fails = |l: &str| {
        let code = l.trim_start();
        let handed_on =
            code.starts_with("assembly { returndatacopy(0, 0, returndatasize()) revert(");
        handed_on || code.starts_with("revert(\"") || code.starts_with("revert(_string(")
    };
    let mut kept = vec![true; lines.len()];
    for end in (0..lines.len()).filter(|i| fails(&lines[*i])) {
        let written = lines[..end].iter().enumerate().rev();
        let writes = |l: &str| l.starts_with("mem[") || WRITERS.iter().any(|w| l.starts_with(w));
        for (i, _) in written.take_while(|(_, l)| writes(l.trim_start())) {
            kept[i] = false;
        }
    }
    let mut keep = kept.into_iter();
    lines
        .into_iter()
        .filter(|_| keep.next() == Some(true))
        .collect()
}

const WRITERS: [&str; 5] = [
    "_store(",
    "_store8(",
    "_copy_calldata(",
    "_copy_returned(",
    "_copy(",
];

fn calls_own_function(line: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    line.match_indices('(').any(|(at, _)| {
        let start = line[..at].rfind(|c| !word(c)).map_or(0, |i| i + 1);
        let name = &line[start..at];
        let fixed = HELPERS
            .iter()
            .any(|(used, _)| used.strip_suffix('(') == Some(name));
        name.starts_with("func_0x") || (name.starts_with('_') && name.len() > 1 && !fixed)
    })
}

/* A copy as long as the call says reaches as far into memory as the call says, and past
what any gas pays for it fails. Nothing reads what it wrote, and it still does that, so
it is no write to leave out. */
fn fails_by_its_size(line: &str) -> bool {
    let code = line.trim_start();
    let copied = ["_copy_calldata(", "_copy_returned(", "_copy("];
    let handed = copied.iter().find_map(|copy| code.strip_prefix(copy));
    let size = match handed {
        Some(handed) => abi::split_top(&handed[..close_of(handed).unwrap_or(0)]).pop(),
        None => code
            .strip_prefix(RAW)
            .and_then(|inner| split_top(&inner[..closing(inner, '[', ']')?], ":+"))
            .map(|(_, size)| size),
    };
    size.is_some_and(|size| size.trim().parse::<u64>().is_err())
}

/* A block the text writes to but never reads, because what the block fed is shown by
its values, does nothing. Its writes are left out, and its taking where it has one. */
fn without_unread_blocks(lines: Vec<String>) -> Vec<String> {
    // A helper can read a block it was handed by number, or found by where free memory
    // lay. Nothing in the text then names the block, and it is read all the same.
    if lines.iter().any(|line| calls_own_function(line)) {
        return lines;
    }
    let named = lines.iter().flat_map(|l| blocks_named(l));
    let named: BTreeSet<String> = named.map(str::to_string).collect();
    let only_writes = |block: &str, line: &str| {
        let code = line.trim_start();
        let writer = WRITERS.iter().find(|w| {
            let to = code.strip_prefix(**w);
            to.is_some_and(|to| to.starts_with(block))
        });
        let to = writer.map(|w| &code[w.len() + block.len()..]);
        // The block may be named again only as the place written to, never as a value.
        let written = to.is_some_and(|rest| {
            !rest.starts_with(|c: char| c.is_ascii_digit()) && !mentions(rest, block)
        });
        code.starts_with(&format!("{block} = _free();")) || (written && !fails_by_its_size(code))
    };
    let unread = named.iter().find(|block| {
        let named = lines.iter().filter(|l| mentions(l, block));
        named.clone().count() > 0 && named.clone().all(|l| only_writes(block, l))
    });
    match unread {
        Some(block) => {
            let rest = lines.into_iter().filter(|l| !mentions(l, block)).collect();
            without_unread_blocks(rest)
        }
        None => lines,
    }
}

/* Before a block is taken its place is free memory, where the code lays out the data
of a call. The call shows that data by its values, so the writes are left out. That
holds where the taking comes first on every way to a line that names the block. Where
it does not, the taking is put back as raw memory. The function then fails to build
and stays exact. */
fn without_scratch_before_taking(mut lines: Vec<String>) -> Vec<String> {
    let calls = |l: &String| l.contains("call(") || l.contains("call{");
    let named = lines.iter().flat_map(|l| blocks_named(l));
    let named: BTreeSet<String> = named.map(str::to_string).collect();
    let mut dropped = vec![false; lines.len()];
    for block in named {
        let named = [
            format!("{block} = _free();"),
            format!("assembly {{ {block} := "),
        ];
        let takings: Vec<usize> = (0..lines.len())
            .filter(|i| named.iter().any(|t| lines[*i].trim_start().starts_with(t)))
            .collect();
        let after = |i: usize, t: usize| {
            let inside = |l: &String| depth_of(l) >= depth_of(&lines[t]);
            t <= i && lines[t..=i].iter().all(inside)
        };
        let scratch = |i: usize| {
            let value = lines[i].split_once(" = ").map_or("", |(_, value)| value);
            let next = takings.iter().find(|t| **t > i);
            lines[i].trim_start().starts_with("mem[")
                && written_block(&lines[i]) == Some(block.as_str())
                && !mentions(value, &block)
                && next.is_some_and(|t| lines[i..*t].iter().any(calls))
        };
        let loose: Vec<usize> = (0..lines.len())
            .filter(|i| mentions(&lines[*i], &block))
            .filter(|i| !takings.iter().any(|t| after(*i, *t)))
            .collect();
        if loose.iter().all(|i| scratch(*i)) && !takes_in_a_loop(&lines) {
            loose.into_iter().for_each(|i| dropped[i] = true);
            continue;
        }
        let ahead = match (loose.first(), takings.as_slice()) {
            (Some(first), [taking]) if loose.iter().all(|i| i < taking) => {
                taken_first(&lines, &block, *first, *taking).map(|moved| (moved, *first, *taking))
            }
            _ => None,
        };
        // Where that does not hold the lines are left as they are, for the block to be
        // named where it is first written or, failing that, to be refused.
        if let Some((moved, first, taking)) = ahead {
            lines = moved;
            dropped[first..=taking].rotate_right(1);
        }
    }
    let mut drop = dropped.into_iter();
    lines
        .into_iter()
        .filter(|_| drop.next() == Some(false))
        .collect()
}

/* Words of a block the function keeps as values of its own are not in memory. A read of
the block from memory would find nothing of them there, so such a block is not one the
text can lay in memory by naming where it starts. */
fn kept_as_values(lines: &[String], block: &str) -> bool {
    let number = block.trim_start_matches("ptr");
    let (single, several) = (format!("s{number}_0"), format!("s{number}.w"));
    lines
        .iter()
        .any(|l| mentions(l, &single) || l.contains(&several))
}

fn lies_at_free_memory(lines: &[String], block: &str, first: usize) -> bool {
    let taken = taken_unnamed(&lines[..first]) || takes_in_a_loop(lines);
    !taken && !in_loop(lines, first) && earlier_blocks_taken(lines, block, first)
}

/* A loop that takes memory moves free memory on every round. A place the code read as
its start before the loop is then inside what a later round took, so a block that was
never taken can lie over one that was: its writes are not its own to drop, and it is
not where free memory starts. */
fn takes_in_a_loop(lines: &[String]) -> bool {
    (0..lines.len()).any(|i| lines[i].contains("_take(") && in_loop(lines, i))
}

/* Memory taken with no block named for it moves the start of free memory past a block
the text has no name for. A block first written after that does not lie where free
memory then starts, so it cannot be named by reading that start. */
fn taken_unnamed(lines: &[String]) -> bool {
    let unnamed = |l: &String| l.contains("_take(") && !l.contains(" = _free(); _take(");
    lines.iter().any(unnamed)
}

fn depth_of(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/* A line stands under an earlier one where every line from that one to it is as deep or
deeper: no way through the function reaches it but past the earlier line. */
fn stands_under(lines: &[String], from: usize, to: usize) -> bool {
    from <= to
        && lines[from..=to]
            .iter()
            .all(|l| depth_of(l) >= depth_of(&lines[from]))
}

/* The code reads where free memory starts once, wherever that was. A line in a loop
reads it again on every round, after the rounds before may have moved it. */
fn in_loop(lines: &[String], at: usize) -> bool {
    let mut depth = depth_of(&lines[at]);
    lines[..at].iter().rev().any(|line| {
        let outer = depth_of(line) < depth;
        depth = depth.min(depth_of(line));
        let code = line.trim_start();
        outer
            && ["while (", "do {", "for ("]
                .iter()
                .any(|l| code.starts_with(l))
    })
}

// The two ways a line gives a block its place: by taking it, or as the copy of an
// argument the compiler made.
fn taken_as(block: &str) -> [String; 2] {
    [
        format!("{block} = _free();"),
        format!("assembly {{ {block} := "),
    ]
}

/* A block lies where free memory starts only where every block before it was taken.
The blocks a function names ahead of this one lie before it in memory, so each has to
have been taken, or be the copy of an argument the compiler made, on the way to the
line. One that was only written leaves free memory where it started, and this block
named there would be laid over it. */
fn earlier_blocks_taken(lines: &[String], block: &str, first: usize) -> bool {
    let ahead = lines[..first].iter().flat_map(|l| blocks_named(l));
    let ahead: BTreeSet<&str> = ahead.filter(|other| *other != block).collect();
    ahead.into_iter().all(|other| {
        let [named, held] = taken_as(other);
        let taken = [format!("{named} _take("), held];
        (0..first).any(|t| {
            let code = lines[t].trim_start();
            taken.iter().any(|way| code.starts_with(way)) && stands_under(lines, t, first)
        })
    })
}

fn placings(lines: &[String], block: &str) -> Vec<usize> {
    let given = [format!("{block} = "), format!("assembly {{ {block} := ")];
    let places = |l: &String| given.iter().any(|g| l.trim_start().starts_with(g));
    (0..lines.len()).filter(|i| places(&lines[*i])).collect()
}

// A block named on a way through the function that passes no line giving it its place
// has no place there.
fn unplaced(lines: &[String], block: &str) -> Vec<usize> {
    let placed = placings(lines, block);
    let named = (0..lines.len()).filter(|i| mentions(&lines[*i], block));
    named
        .filter(|i| !placed.iter().any(|t| stands_under(lines, *t, *i)))
        .collect()
}

/* A block the code writes in free memory without taking it lies where free memory
starts. A file reads that start as the lines that use the block begin, and it is the
place the code wrote to as long as nothing from the first of those lines to the last
makes the compiler put something there. Where that holds the block is named. */
#[cfg(test)]
fn untaken_blocks_named(lines: Vec<String>, leaves_memory: &dyn Fn(&str) -> bool) -> Vec<String> {
    untaken_blocks_named_with(lines, leaves_memory, leaves_memory)
}

fn untaken_blocks_named_with(
    mut lines: Vec<String>,
    leaves_memory: &dyn Fn(&str) -> bool,
    leaves_first: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    /* These set the start of free memory or end the call, and put nothing there. A
    line that reads the start for another block is not among them: two blocks named at
    one start would be one block, where the code took the first before the second. */
    let own = ["_take", "_return", "_revert"];
    let still = |l: &String| quiet_but_for(l, &|name| own.contains(&name) || leaves_memory(name));
    let first_ok = |l: &String| quiet_but_for(l, &|name| own.contains(&name) || leaves_first(name));
    let loop_open = |l: &String| {
        let code = l.trim_start();
        ["while (", "do {", "for ("]
            .iter()
            .any(|head| code.starts_with(head))
    };
    let named = lines.iter().flat_map(|l| blocks_named(l));
    let named: BTreeSet<String> = named.map(str::to_string).collect();
    for block in named {
        let loose = unplaced(&lines, &block);
        let (Some(first), Some(last)) = (loose.first().copied(), loose.last().copied()) else {
            continue;
        };
        let open = if stands_under(&lines, first, last) {
            first
        } else {
            let Some(parent) = (0..first).rev().find(|&p| {
                !lines[p].trim_start().starts_with('}')
                    && !loop_open(&lines[p])
                    && stands_under(&lines, p, last)
            }) else {
                continue;
            };
            parent
        };
        if kept_as_values(&lines, &block) || !lies_at_free_memory(&lines, &block, open) {
            continue;
        }
        let placed = placings(&lines, &block);
        // A placing between them would be a second place for the one name.
        let again = placed.iter().any(|t| (open..=last).contains(t));
        /* The code may take the block once it has written it, further down the same
        way through the function. The block is then named where it is first written
        and taken where the code takes it, at the end that taking states. */
        let later = placed.iter().copied();
        let later: Vec<usize> = later
            .filter(|t| *t > last && stands_under(&lines, open, *t))
            .collect();
        let named_there = format!("{block} = _free(); ");
        let takes = |t: &usize| {
            let code = lines[*t].trim_start();
            code.starts_with(&format!("{named_there}_take("))
        };
        let end = later.last().copied().unwrap_or(last);
        let calm = (open..=end).all(|i| {
            later.contains(&i)
                || still(&lines[i])
                || (i == first && open == first && first_ok(&lines[i]))
        });
        if again || !later.iter().all(takes) || !calm {
            continue;
        }
        for t in later {
            lines[t] = lines[t].replacen(&named_there, "", 1);
        }
        written_as_calls(&mut lines[open..=last], &block);
        let naming = format!("{}{block} = _free();", " ".repeat(depth_of(&lines[open])));
        lines.insert(open, naming);
    }
    lines
}

/* A block the text gives a place is memory the text accounts for, so what the lines
write there and read from there is written as the calls that do so. */
fn written_as_calls(lines: &mut [String], block: &str) {
    for line in lines {
        let code = line.trim_start();
        let pad = " ".repeat(line.len() - code.len());
        if let Some(stored) = raw_write(code).filter(|_| writes_into(code, block)) {
            *line = format!("{pad}{stored}");
        }
        *line = raw_reads_called(line, block);
    }
}

const RAW: &str = "mem[";

fn writes_into(code: &str, block: &str) -> bool {
    let Some(inner) = code.strip_prefix(RAW) else {
        return false;
    };
    let Some(end) = closing(inner, '[', ']') else {
        return false;
    };
    let place = &inner[..end];
    let start = split_top(place, ":+").map_or(place, |(start, _)| start);
    summed_on(start, block)
}

/* A place worked out as the start of a block plus something lies in the memory the
block starts, whichever part of the sum comes first. A place read out of the block is
another matter: that is an address the block holds, and it may lie anywhere. */
fn summed_on(place: &str, block: &str) -> bool {
    let mut rest = place.trim();
    loop {
        let (term, more) = match split_top(rest, " + ") {
            Some((term, more)) => (term, Some(more)),
            None => (rest, None),
        };
        let opened = term.strip_prefix('(');
        let whole = opened.filter(|tail| close_of(tail).is_some_and(|end| end + 1 == tail.len()));
        let inner = whole.map(|tail| &tail[..tail.len() - 1]);
        if term == block || inner.is_some_and(|inner| summed_on(inner, block)) {
            return true;
        }
        match more {
            Some(more) => rest = more,
            None => return false,
        }
    }
}

fn raw_reads_called(line: &str, block: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find(RAW) {
        let inner = &rest[at + RAW.len()..];
        let apart = !rest[..at].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
        let end = closing(inner, '[', ']').filter(|_| apart);
        let word = end.filter(|end| {
            let place = &inner[..*end];
            let stored = inner[*end + 1..].starts_with(" = ") && rest[..at].trim().is_empty();
            summed_on(place, block) && split_top(place, ":").is_none() && !stored
        });
        match word {
            Some(end) => {
                out.push_str(&rest[..at]);
                out.push_str(&format!("_memory({})", &inner[..end]));
                rest = &inner[end + 1..];
            }
            None => {
                out.push_str(&rest[..at + RAW.len()]);
                rest = inner;
            }
        }
    }
    out.push_str(rest);
    out
}

/* A block still named before the line that gives it its place would be read as nothing
there. Its placing is put back as raw memory, so the function fails to build and stays
exact. */
fn unplaced_blocks_refused(mut lines: Vec<String>) -> Vec<String> {
    let named = lines.iter().flat_map(|l| blocks_named(l));
    let named: BTreeSet<String> = named.map(str::to_string).collect();
    for block in named {
        if unplaced(&lines, &block).is_empty() {
            continue;
        }
        let placed = taken_as(&block);
        for t in placings(&lines, &block) {
            if placed.iter().any(|p| lines[t].trim_start().starts_with(p)) {
                lines[t] = format!("{}{block} = mem[64];", " ".repeat(depth_of(&lines[t])));
            }
        }
    }
    lines
}

// What a line may call and still leave free memory as it found it. The two marks say how
// a step of arithmetic is to be made, and arithmetic takes no memory.
const QUIET: [&str; 38] = [
    "unchecked",
    "checked",
    "type",
    "_div",
    "_mod",
    "_sdiv",
    "_smod",
    "_wrapping_add",
    "_wrapping_sub",
    "_wrapping_mul",
    "_wrapping_exp",
    "_sload",
    "_sstore",
    "_tload",
    "_tstore",
    "_returned_word",
    "_returned_selector",
    "_byte",
    "_keccak",
    "_create",
    "_create2",
    "_log0",
    "_log1",
    "_log2",
    "_log3",
    "_log4",
    "_memory",
    "_store",
    "_store8",
    "_copy",
    "_copy_calldata",
    "_copy_returned",
    "_calldata",
    "_returndatasize",
    "_word",
    "require",
    "if",
    "while",
];

fn quiet(line: &str, also: &[&str]) -> bool {
    quiet_but_for(line, &|name| also.contains(&name))
}

fn quiet_but_for(line: &str, also: &dyn Fn(&str) -> bool) -> bool {
    let called = line.match_indices('(').map(|(at, _)| {
        let mut name = line[..at].rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        name.next().unwrap_or("")
    });
    let mut called = called.filter(|name| !name.is_empty());
    let known = |name: &str| QUIET.contains(&name) || also(name) || elementary(name);
    !line.contains('"') && called.all(known)
}

// Helpers that call helpers are followed this deep and no deeper, which no code a
// compiler writes comes near.
const DEEPEST_HELPER: usize = 16;

// The helpers a walk is inside, and what it found for each it has left. Without the
// second a helper called from many places is walked again from each of them.
#[derive(Default)]
struct Walked {
    inside: Vec<String>,
    quiet: BTreeMap<String, bool>,
}

/* A helper of the contract leaves free memory as it found it where every line of it
does, and every helper it calls. A failure never comes back, so it disturbs nothing that
is read later. A helper that calls itself is not followed round. `also` names what a
line may call beside that and still count. The walk is handed to a test of lines as a
plain closure, which can only share what it has found through a cell. */
fn quiet_helper(c: &Contract, name: &str, also: &[&str], walked: &RefCell<Walked>) -> bool {
    if ["_panic", "assert", "revert"].contains(&name) || also.contains(&name) {
        return true;
    }
    if let Some(known) = walked.borrow().quiet.get(name) {
        return *known;
    }
    let helper = |f: &&Function| f.kind == FnKind::Internal && !f.inlined && f.name == name;
    let Some(f) = c.functions.iter().find(helper) else {
        return false;
    };
    let inside = walked.borrow().inside.iter().any(|inside| inside == name);
    if inside || walked.borrow().inside.len() > DEEPEST_HELPER {
        return false;
    }
    walked.borrow_mut().inside.push(name.to_string());
    let follows = |called: &str| quiet_helper(c, called, also, walked);
    let quiet = f.code.lines().all(|line| quiet_but_for(line, &follows));
    let mut walked = walked.borrow_mut();
    walked.inside.pop();
    walked.quiet.insert(name.to_string(), quiet);
    quiet
}

/* A helper that may use temporary compiler memory (such as `keccak256(abi.encode(...))`)
only before writing any memory itself is safe to call as the very first use of a fresh
untaken block: nothing lies in that block yet, and once the helper writes to it nothing
else in the helper allocates. */
fn quiet_after_writes(c: &Contract, name: &str, walked: &RefCell<Walked>) -> bool {
    if quiet_helper(c, name, &[], walked) {
        return true;
    }
    let helper = |f: &&Function| f.kind == FnKind::Internal && !f.inlined && f.name == name;
    let Some(f) = c.functions.iter().find(helper) else {
        return false;
    };
    let flines: Vec<String> = f.code.lines().map(str::to_string).collect();
    let follows = |called: &str| quiet_helper(c, called, &[], walked);
    let temp_hash = |called: &str| matches!(called, "keccak256" | "encode") || follows(called);
    let mut stack = vec![false];
    for (idx, line) in flines.iter().enumerate() {
        let code = line.trim();
        if code == "} else {" {
            if stack.len() >= 2 {
                let parent = stack[stack.len() - 2];
                if let Some(top) = stack.last_mut() {
                    *top = parent;
                }
            }
            continue;
        }
        if code == "}" {
            let child = stack.pop().unwrap_or(false);
            if let Some(parent) = stack.last_mut() {
                *parent |= child;
            } else {
                stack.push(child);
            }
            continue;
        }
        let written = *stack.last().unwrap_or(&false);
        if !quiet_but_for(line, &follows) {
            let allowed = !written
                && !in_loop(&flines, idx)
                && code.contains("keccak256(abi.encode(")
                && quiet_but_for(line, &temp_hash);
            if !allowed {
                return false;
            }
        }
        if code.starts_with("mem[") || WRITERS.iter().any(|w| code.starts_with(w)) {
            if let Some(top) = stack.last_mut() {
                *top = true;
            }
        }
        if code.ends_with('{') {
            let cur = *stack.last().unwrap_or(&false);
            stack.push(cur);
        }
    }
    true
}

const TAKES: [&str; 4] = ["_take", "_free", "_return", "_revert"];

/* A text that names places in memory by number says what the code says only in a file
whose memory holds the same as the code's at every line. That is so where the compiler
puts nothing in memory of its own. The function has to start with free memory where the
code had it, which a header leaves there when it copies no argument and gives back
nothing it has to make room for first. Every line then has to do only what the code
did: take memory and write it through calls that do just that, with nothing a compiler
would lay out in between, and no value of its own that lies in memory. A test that
fails with a text writes the text and stops, so nothing reads memory after it. */
fn layout_kept(text: &str, mirrors: &dyn Fn(&str) -> bool) -> bool {
    let known = |name: &str| TAKES.contains(&name) || mirrors(name);
    let headed = |l: &&str| l.trim_start().starts_with("function ");
    let Some(head) = text.lines().find(headed) else {
        return false;
    };
    let (taken, given) = head.split_once(" returns (").unwrap_or((head, ""));
    let made_on_return = abi::split_top(given.trim_end_matches([' ', '{', ')'])).into_iter();
    let mut made_on_return = made_on_return.filter_map(|ty| ty.trim().strip_suffix(" memory"));
    let roomless = made_on_return.all(|ty| ty == "bytes" || ty == "string" || ty.ends_with("[]"));
    let kept = |line: &str| {
        let code = line.trim();
        let said = code
            .strip_prefix("require(")
            .and_then(|test| test.strip_suffix("\");"))
            .and_then(|test| test.rsplit_once(", \""))
            .filter(|(_, reason)| !reason.contains('"'));
        let tested = said.map_or(code, |(test, _)| test);
        let fails = code.starts_with("revert(\"") && code.matches('"').count() == 2;
        let raw = code.contains("mem[") || code.contains("mem8[");
        // A value held in memory is given room when it is given what another place holds.
        let raw = raw || code.contains(" memory ");
        /* A length in the call data too long for memory, failing as a decoder into
        memory fails, is an argument the code copies. A header that leaves it in the
        call data turns the same length away first, with nothing said. */
        let decoded =
            code.contains("_calldata(") && code.contains(" > type(uint64).max) _panic(0x41);");
        let raw = raw || decoded;
        code.starts_with("//") || headed(&line) || fails || (!raw && quiet_but_for(tested, &known))
    };
    !taken.contains(" memory ") && roomless && text.lines().all(kept)
}

fn split_top<'a>(text: &'a str, at: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    let found = text.char_indices().find(|(i, c)| {
        depth += i32::from(matches!(c, '(' | '[')) - i32::from(matches!(c, ')' | ']'));
        depth == 0 && text[*i..].starts_with(at)
    });
    found.map(|(i, _)| (&text[..i], &text[i + at.len()..]))
}

/* A write to memory in the notation of the draft, as the call that makes it. A copy
from past the end of the code brings zeros, as one from past the end of the call data
does, and a file has that one. */
fn raw_write(code: &str) -> Option<String> {
    let inner = code.strip_prefix("mem[")?;
    let end = closing(inner, '[', ']')?;
    let value = inner[end + 1..].strip_prefix(" = ")?.strip_suffix(';')?;
    let Some((to, size)) = split_top(&inner[..end], ":+") else {
        return Some(format!("_store({}, {value});", &inner[..end]));
    };
    let source = |opened: &str| {
        let from = value.strip_prefix(opened)?.strip_suffix(']')?;
        split_top(from, ":+").filter(|(_, length)| *length == size)
    };
    let copy = |with: &str, from: &str| format!("{with}({to}, {from}, {size});");
    let own = source("address(this).code[");
    let zeros = own.filter(|(from, _)| *from == "address(this).code.length");
    let copied = [
        source("msg.data[").map(|(from, _)| copy("_copy_calldata", from)),
        source("returndata[").map(|(from, _)| copy("_copy_returned", from)),
        source("mem[").map(|(from, _)| copy("_copy", from)),
        zeros.map(|_| copy("_copy_calldata", "msg.data.length")),
    ];
    copied.into_iter().flatten().next()
}

fn end_test_names(code: &str) -> Option<(&str, &str)> {
    let test = code
        .strip_prefix("if ((")?
        .strip_suffix(")) _panic(0x41);")?;
    let (one, other) = test.split_once(" || ")?;
    let (end, _) = [one, other]
        .iter()
        .find_map(|side| side.split_once(" > "))?;
    let (_, block) = [one, other]
        .iter()
        .find_map(|side| side.split_once(" < "))?;
    let follows = numbered_name(end, "ptr") == Some(end) && end != block;
    follows.then_some((end, block))
}

/* A compiler tests that a new block fits before it takes it, and code may write a block
before it takes it. Either names the block ahead of its taking. Nothing is lost by taking
it first, where the lines between do nothing but that test and those writes, and the end
of the block is known as they start. The test names the end by the block that would
follow, which this function never takes, so it is given the end the taking states. */
fn taken_first(lines: &[String], block: &str, first: usize, taking: usize) -> Option<Vec<String>> {
    let taken = lines[taking].trim_start();
    let end = taken.strip_prefix(&format!("{block} = _free(); _take("))?;
    let end = end.strip_suffix(");")?;
    let plain = end
        .match_indices('(')
        .all(|(at, _)| !end[..at].ends_with(is_word));
    let between = &lines[first..taking];
    let level = depth_of(&lines[taking]);
    let inside = depth_of(&lines[first]) == level && between.iter().all(|l| depth_of(l) >= level);
    let calm = between.iter().all(|l| quiet(l, &["_panic"]));
    let gives = |l: &String, name: &str| {
        let left = l
            .trim_start()
            .split_once(" = ")
            .map_or("", |(left, _)| left);
        left.rsplit(' ').next() == Some(name)
    };
    let names = end.split(|c: char| !is_word(c)).filter(|w| !w.is_empty());
    let mut names = names.filter(|w| *w != block && !w.starts_with(|c: char| c.is_ascii_digit()));
    let known = names.all(|name| !between.iter().any(|l| gives(l, name)));
    if !(plain && inside && calm && known) {
        return None;
    }
    let tested = |code: &str| -> Option<String> {
        let (new_end, _) = end_test_names(code)?;
        let follows = new_end != block && !lines.iter().any(|l| gives(l, new_end));
        follows.then(|| renamed(code, &[(new_end.into(), end.into())]))
    };
    let mut out: Vec<String> = lines[..first].to_vec();
    out.push(lines[taking].clone());
    for line in between {
        let code = line.trim_start();
        let pad = &line[..line.len() - code.len()];
        let written = written_block(line) == Some(block);
        let shown = match written {
            true => raw_write(code),
            false => tested(code),
        };
        out.push(shown.map_or(line.clone(), |code| format!("{pad}{code}")));
    }
    out.extend_from_slice(&lines[taking + 1..]);
    Some(out)
}

/* A compiler tests that the end of a new block fits, and the printer names that end by
the block that would start there. Where the function never takes such a block the name
is given nothing, so the test is given the end the taking of the block itself states. */
fn ends_stated(mut lines: Vec<String>) -> Vec<String> {
    let given = |name: &str, lines: &[String]| {
        let assigned = [format!("{name} = "), format!("assembly {{ {name} := ")];
        let gives = |l: &String| assigned.iter().any(|a| l.trim_start().starts_with(a));
        lines.iter().any(gives)
    };
    for at in 0..lines.len() {
        let named = end_test_names(lines[at].trim_start())
            .map(|(end, block)| (end.to_string(), block.to_string()));
        let Some((end, block)) = named.filter(|(end, _)| !given(end, &lines)) else {
            continue;
        };
        let taking = format!("{block} = _free(); _take(");
        let stated = lines.iter().find_map(|l| {
            let rest = l.trim_start().strip_prefix(&taking)?;
            Some(rest[..close_of(rest)?].to_string())
        });
        if let Some(stated) = stated {
            lines[at] = renamed(&lines[at], &[(end, stated)]);
        }
    }
    lines
}

/* Data for a call that is not shown by its values is laid out in free memory and read
back as bytes. Free memory is whatever the compiler last left there, so a file may write
to it and read it back only with nothing in between that makes the compiler use it. Where
that holds the block is named as the writes start and taken as the call is made. Where
it does not the block stays unnamed, and the function fails to build and stays exact. */
fn scratch_taken_for_its_call(
    mut lines: Vec<String>,
    leaves_memory: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    // A failure handed on is copied to the first words of memory, not to free memory.
    let handed_on =
        "assembly { returndatacopy(0, 0, returndatasize()) revert(0, returndatasize()) }";
    let quiet = |l: &String| quiet_but_for(l, leaves_memory) || l.trim_start() == handed_on;
    let loop_open = |l: &String| {
        let code = l.trim_start();
        ["while (", "do {", "for ("]
            .iter()
            .any(|head| code.starts_with(head))
    };
    let named = lines.iter().flat_map(|l| blocks_named(l));
    let named: BTreeSet<String> = named.map(str::to_string).collect();
    for block in named {
        // What a function gives back or fails with is read from memory the same way.
        let readers = ["_range", "_return", "_revert"].map(|by| format!("{by}({block}, "));
        let read_by = |l: &String| readers.iter().find(|read| l.contains(read.as_str()));
        /* The name may be given a place of its own further down, where the code takes
        a block at the same start once the call is made. Only the lines before that
        are the free memory the call reads. */
        let loose = unplaced(&lines, &block);
        let reads: Vec<usize> = loose
            .iter()
            .copied()
            .filter(|i| read_by(&lines[*i]).is_some())
            .collect();
        let (Some(first), [call]) = (loose.first().copied(), reads.as_slice()) else {
            continue;
        };
        let call = *call;
        let Some(read) = read_by(&lines[call]).cloned() else {
            continue;
        };
        let length = lines[call].split_once(&read).and_then(|(_, rest)| {
            let end = close_of(rest)?;
            (!rest[end..].contains(&read)).then(|| rest[..end].to_string())
        });
        let Some(length) = length else {
            continue;
        };
        let later = loose.last().is_some_and(|last| *last > call);
        let unnamed = match in_loop(&lines, first) {
            true => taken_unnamed(&lines),
            false => taken_unnamed(&lines[..first]),
        };
        let loop_local = !unnamed
            && earlier_blocks_taken(&lines, &block, first)
            && !(first..=call).any(|i| loop_open(&lines[i]));
        let behind = !lies_at_free_memory(&lines, &block, first) && !loop_local;
        let again = placings(&lines, &block)
            .iter()
            .any(|t| (first..=call).contains(t));
        let one_way = stands_under(&lines, first, call);
        let calm = lines[first..call].iter().all(quiet);
        if again || later || behind || kept_as_values(&lines, &block) || !one_way || !calm {
            continue;
        }
        let taking = format!(
            "{}_take({block} + ({length}));",
            " ".repeat(depth_of(&lines[call]))
        );
        let naming = format!("{}{block} = _free();", " ".repeat(depth_of(&lines[first])));
        written_as_calls(&mut lines[first..call], &block);
        lines.insert(call, taking);
        lines.insert(first, naming);
    }
    lines
}

fn one_value(line: &str) -> String {
    let code = line.trim_start();
    let inner = code
        .strip_prefix("return (")
        .and_then(|r| r.strip_suffix(");"));
    let Some(inner) = inner else {
        return line.to_string();
    };
    let mut depth = 0i32;
    for c in inner.chars() {
        depth += i32::from(c == '(') - i32::from(c == ')');
        // A comma at the top makes it a list, and a closed bracket means the outer
        // pair was two pairs, as in `(a) + (b)`.
        if depth < 0 || (depth == 0 && c == ',') {
            return line.to_string();
        }
    }
    let indent = &line[..line.len() - code.len()];
    format!("{indent}return {inner};")
}

/* The printer assigns a value that two paths give without declaring it, as the place
of the first assignment is not always in scope for the last use. Every such name is
declared once at the top. */
/* The printer saves a stored value it will need after the slot is written, and declares
the save a word. A variable that holds an address or a flag is saved as one. */
fn saved_as_stored(c: &Contract, renamed: &[(String, String)], text: &str) -> String {
    let shown = |name: &str| {
        let new = renamed.iter().find(|(old, _)| old == name);
        new.map_or(name.to_string(), |(_, new)| new.clone())
    };
    let stored = |value: &str| {
        let (name, keys) = value.split_at(value.find('[').unwrap_or(value.len()));
        let var = c
            .storage
            .iter()
            .find(|v| v.fields.is_empty() && shown(&v.name) == name)?;
        let ty = var.ty.rsplit(" => ").next()?.trim_end_matches(')');
        let depth = var.ty.matches(" => ").count();
        (keys.matches('[').count() == depth && matches!(ty, "address" | "bool")).then_some(ty)
    };
    let fixed = text.lines().map(|line| {
        let code = line.trim_start();
        let saved = code
            .strip_prefix("uint256 ")
            .and_then(|c| c.strip_suffix(';'));
        let ty = saved
            .and_then(|s| s.split_once(" = "))
            .and_then(|(_, value)| stored(value));
        match ty {
            Some(ty) => line.replacen("uint256", ty, 1),
            None => line.to_string(),
        }
    });
    fixed.collect::<Vec<_>>().join("\n")
}

fn list_target(text: &str) -> bool {
    let end = text.find(|c: char| !is_word(c)).unwrap_or(text.len());
    if !identifier(&text[..end]) {
        return false;
    }
    let mut rest = &text[end..];
    while !rest.is_empty() {
        if let Some(inner) = rest.strip_prefix('[') {
            let Some(close) = closing(inner, '[', ']') else {
                return false;
            };
            if close == 0 {
                return false;
            }
            rest = &inner[close + 1..];
        } else if let Some(member) = rest.strip_prefix('.') {
            let end = member.find(|c: char| !is_word(c)).unwrap_or(member.len());
            if !identifier(&member[..end]) {
                return false;
            }
            rest = &member[end..];
        } else {
            return false;
        }
    }
    true
}

/* What a compiler writes for `push` and `pop`: the length moves by one and the last
element is written or cleared, between the compiler's own tests for an index past the end
and for an empty list. A file says it with the one word, which makes the same tests. */
fn pushed(lines: Vec<String>) -> Vec<String> {
    fn unwrapped(s: &str) -> &str {
        s.strip_prefix("unchecked(")
            .and_then(|inner| inner.strip_suffix(')'))
            .unwrap_or(s)
    }
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let code = lines[i].trim_start();
        let pad = &lines[i][..lines[i].len() - code.len()];
        let at = |k: usize| lines.get(i + k).map(|l| l.trim_start());
        let grown = code.split_once(".length = ").and_then(|(list, rest)| {
            // Code built since 0.8 makes the step without a test, as its `push` does.
            let stepped = unwrapped(rest.strip_suffix(';')?);
            let saved = stepped.strip_suffix(" + 1")?;
            let read = format!("uint256 {saved} = {list}.length;");
            let just_read = out.last().is_some_and(|l| l.trim_start() == read);
            (just_read && list_target(list)).then_some((list, saved))
        });
        if let Some((list, saved)) = grown {
            let within = [
                format!("if ({saved} >= {list}.length) _panic(0x32);"),
                format!("assert({saved} < {list}.length);"),
                format!("require({saved} < {list}.length);"),
            ];
            let tested = usize::from(at(1).is_some_and(|l| within.iter().any(|t| t == l)));
            let store = format!("{list}[{saved}] = ");
            let stored = at(1 + tested).and_then(|l| l.strip_prefix(&store)?.strip_suffix(';'));
            if let Some(value) = stored {
                let after = &lines[i + 2 + tested..];
                if !mentions(value, saved) && !after.iter().any(|l| mentions(l, saved)) {
                    out.pop();
                }
                out.push(format!("{pad}{list}.push({value});"));
                i += 2 + tested;
                continue;
            }
        }
        let emptied = code
            .strip_prefix("if (")
            .and_then(|rest| rest.strip_suffix(".length == 0) _panic(0x31);"))
            .or_else(|| {
                code.strip_prefix("assert(")
                    .and_then(|rest| rest.strip_suffix(".length != 0);"))
            })
            .filter(|list| list_target(list));
        if let Some(list) = emptied {
            let last = format!("{list}.length - 1");
            let within = [
                format!("if ({last} >= {list}.length) _panic(0x32);"),
                format!("if (unchecked({last}) >= {list}.length) _panic(0x32);"),
                format!("assert({last} < {list}.length);"),
            ];
            let tested = usize::from(at(1).is_some_and(|l| within.iter().any(|t| t == l)));
            let cleared = at(1 + tested).is_some_and(|l| {
                l.strip_prefix(&format!("{list}["))
                    .and_then(|rest| rest.split_once("] = "))
                    .and_then(|(idx, val)| Some((idx, val.strip_suffix(';')?)))
                    .is_some_and(|(idx, val)| {
                        unwrapped(idx) == last
                            && matches!(val, "0" | "address(0)" | "false" | "bytes32(0)")
                    })
            });
            let shrunk = at(2 + tested).is_some_and(|l| {
                l.strip_prefix(&format!("{list}.length = "))
                    .and_then(|rest| rest.strip_suffix(';'))
                    .is_some_and(|expr| unwrapped(expr) == last)
            });
            if cleared && shrunk {
                out.push(format!("{pad}{list}.pop();"));
                i += 3 + tested;
                continue;
            }
        }
        out.push(lines[i].clone());
        i += 1;
    }
    out
}

// The opposite of a test, as an author writes it where the test is one comparison.
fn negated(test: &str) -> String {
    let mut depth = 0i32;
    let mut top = String::new();
    for c in test.chars() {
        depth += i32::from(c == '(' || c == '[') - i32::from(c == ')' || c == ']');
        top.push(if depth == 0 || (depth == 1 && "([".contains(c)) {
            c
        } else {
            '_'
        });
    }
    let joined = [" && ", " || ", " ? ", " & ", " | ", " ^ "];
    let pairs = [
        (" == ", " != "),
        (" != ", " == "),
        (" < ", " >= "),
        (" >= ", " < "),
    ];
    let both = pairs.iter().chain(&[(" > ", " <= "), (" <= ", " > ")]);
    let found: Vec<(usize, &str, &str)> = both
        .flat_map(|(sign, other)| top.match_indices(sign).map(|(at, _)| (at, *sign, *other)))
        .collect();
    let whole = top.starts_with("!(") && top.ends_with(')') && !top[2..top.len() - 1].contains(')');
    let simple = !joined.iter().any(|j| top.contains(j));
    match found[..] {
        _ if whole => test[2..test.len() - 1].to_string(),
        [(at, sign, other)] if simple => {
            format!("{}{other}{}", &test[..at], &test[at + sign.len()..])
        }
        _ if test
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.') =>
        {
            format!("!{test}")
        }
        _ => format!("!({test})"),
    }
}

fn label_of(line: &str) -> Option<&str> {
    let name = line.trim().strip_suffix(':')?;
    let digits = name.strip_prefix('L')?;
    digits
        .chars()
        .all(|c| c.is_ascii_hexdigit())
        .then_some(name)
}

/* Code two branches share is printed once, in the branch that reaches it first, and the
other branch jumps to it. Where the jump is the last thing its branch does, and every
other way through that branch leaves the function or the loop, the shared code is what
follows the two branches, and is written there. */
fn shared_tails(lines: Vec<String>) -> Vec<String> {
    let leaves = |code: &str| {
        let ways = [
            "return",
            "revert",
            "continue;",
            "break;",
            "_return(",
            "_revert(",
            "_fail(",
        ];
        code == HANDED_ON || ways.iter().any(|w| code.starts_with(w))
    };
    // The jumps a run of lines ends with, where every way through it ends by leaving or
    // by such a jump.
    fn ends(
        lines: &[String],
        (from, to): (usize, usize),
        jump: &str,
        leaves: &dyn Fn(&str) -> bool,
    ) -> Option<Vec<usize>> {
        let last = to.checked_sub(1).filter(|last| *last >= from)?;
        let code = lines[last].trim();
        if code == jump || leaves(code) {
            return Some(Vec::from_iter((code == jump).then_some(last)));
        }
        let depth = |i: usize| depth_of(&lines[i]);
        let level = |i: &usize| depth(*i) <= depth(last) && label_of(&lines[*i]).is_none();
        let other = (from..last).rev().find(level)?;
        let opened = (from..other).rev().find(level)?;
        let branched = code == "}"
            && lines[other].trim() == "} else {"
            && lines[opened].trim().starts_with("if (")
            && depth(opened) == depth(last);
        let mut jumps = ends(lines, (opened + 1, other), jump, leaves).filter(|_| branched)?;
        jumps.extend(ends(lines, (other + 1, last), jump, leaves)?);
        Some(jumps)
    }
    let moved = (0..lines.len()).find_map(|at| {
        let name = label_of(&lines[at])?;
        let jump = format!("goto {name};");
        let level = |depth: usize| {
            let lines = &lines;
            move |i: &usize| depth_of(&lines[*i]) <= depth && label_of(&lines[*i]).is_none()
        };
        /* From the label outwards, to the branch whose other side jumps to it. The
        shared code runs to the end of its block. Each block around that has to end
        where the one around it does, and every way through the branch beside it has
        to leave or jump to the label, as the shared code would otherwise run after a
        branch that never reached it. */
        let mut depth = depth_of(&lines[at]);
        let end = (at + 1..lines.len()).find(level(depth))?;
        let mut close = end;
        let mut jumps: Vec<usize> = Vec::new();
        let closed = loop {
            let open = (0..at).rev().find(level(depth))?;
            let fits = depth_of(&lines[open]) == depth && depth_of(&lines[close]) == depth;
            let (beside, last) = match (lines[open].trim(), lines[close].trim()) {
                (test, "} else {") if fits && test.starts_with("if (") => {
                    let last = (close + 1..lines.len()).find(level(depth))?;
                    ((close + 1, last), last)
                }
                ("} else {", "}") if fits => {
                    let test = (0..open).rev().find(level(depth))?;
                    ((test + 1, open), close)
                }
                _ => return None,
            };
            let found =
                ends(&lines, beside, &jump, &leaves).filter(|_| lines[last].trim() == "}")?;
            let reached = !found.is_empty() && beside.0 > at;
            jumps.extend(found);
            if reached {
                break last;
            }
            let outer = lines.get(last + 1).filter(|l| label_of(l).is_none())?;
            (depth, close) = (depth_of(outer) < depth).then(|| (depth_of(outer), last + 1))?;
        };
        let all = (0..lines.len())
            .filter(|i| lines[*i].contains(&jump))
            .count();
        (all == jumps.len()).then_some((at, end, jumps, closed, depth))
    });
    let Some((at, end, jumps, closed, depth)) = moved else {
        return lines;
    };
    let nearer = depth_of(&lines[at]) + 4 - depth;
    let mut out: Vec<String> = Vec::new();
    let mut emptied: Vec<usize> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        if i == at || jumps.contains(&i) {
            emptied.push(out.len());
        }
        if !(at..end).contains(&i) && !jumps.contains(&i) {
            out.push(line.clone());
        }
        if i == closed {
            let shared = lines[at + 1..end].iter();
            out.extend(shared.map(|l| l[nearer.min(depth_of(l))..].to_string()));
        }
    }
    // A block that held nothing but the shared code or the jump is left empty, and goes.
    for at in emptied.into_iter().rev() {
        let (before, after) = (out[at - 1].trim().to_string(), out[at].trim().to_string());
        let test = before
            .strip_prefix("if (")
            .and_then(|t| t.strip_suffix(") {"));
        match (test, after.as_str()) {
            (Some(test), "} else {") => {
                let pad = " ".repeat(depth_of(&out[at - 1]));
                out[at - 1] = format!("{pad}if ({}) {{", negated(test));
                out.remove(at);
            }
            (None, "}") if before == "} else {" => drop(out.remove(at - 1)),
            _ => {}
        }
    }
    shared_tails(out)
}

const HANDED_ON: &str =
    "assembly { returndatacopy(0, 0, returndatasize()) revert(0, returndatasize()) }";

/* The printer leaves a copy to memory the file does not own in a notation no compiler
reads, as a compiler may keep values of its own there. Two such copies are safe all the
same. After a copy of the data a call gave back, code that only hands that data on and
leaves reads nothing a compiler put in memory. And a copy of the whole call data that is
only read back whole is the call data. */
#[cfg(test)]
fn copies_kept(lines: Vec<String>) -> Vec<String> {
    copies_kept_for(lines, true)
}

fn copies_kept_for(mut lines: Vec<String>, buildable: bool) -> Vec<String> {
    let flag_test = |code: &str| {
        let test = code.strip_prefix("if (").map(|t| t.trim_start_matches('!'));
        let flag = test.and_then(|t| Some((t, numbered_name(t, "success_")?)));
        flag.is_some_and(|(test, flag)| &test[flag.len()..] == ") {")
    };
    let writes_quietly = |code: &str| {
        (raw_write(code).is_some() || WRITERS.iter().any(|w| code.starts_with(w)))
            && quiet(code, &[])
    };
    let leaves = |code: &str| {
        (code.starts_with("_return(") || code.starts_with("_revert("))
            && quiet(code, &["_return", "_revert"])
    };
    for i in 0..lines.len() {
        let code = lines[i].trim();
        let wanted = buildable || (code.contains(":+") && code.contains("] = returndata["));
        let Some(stored) =
            raw_write(code).filter(|s| wanted && !s.contains("mem[") && quiet(code, &[]))
        else {
            continue;
        };
        let depth = depth_of(&lines[i]);
        let passed = |code: &str| {
            flag_test(code)
                || leaves(code)
                || (buildable && writes_quietly(code))
                || matches!(code, HANDED_ON | "}" | "} else {")
        };
        let mut after = lines[i + 1..].iter().map(|l| (depth_of(l), l.trim()));
        let end =
            after.find(|(at, code)| *at < depth || !passed(code) || (*at == depth && leaves(code)));
        let left = end.is_some_and(|(at, code)| at == depth && leaves(code));
        if left {
            lines[i] = format!("{}{stored}", " ".repeat(depth));
        }
    }
    let copied = |l: &String| -> Option<String> {
        let block = numbered_name(l.trim().strip_prefix("mem[")?, "ptr")?;
        let whole = format!("mem[{block}:+msg.data.length] = msg.data[0:+msg.data.length];");
        (l.trim() == whole).then(|| block.to_string())
    };
    let Some((at, block)) = (0..lines.len()).find_map(|i| Some((i, copied(&lines[i])?))) else {
        return lines;
    };
    let read = format!("_range({block}, msg.data.length)");
    let freed = format!("{block} = _free();");
    let takes = [
        format!("_take({block} + (msg.data.length));"),
        format!("_take({block} + msg.data.length);"),
    ];
    let taken = lines
        .get(at + 1)
        .is_some_and(|l| takes.iter().any(|t| l.trim() == t));
    let own = |i: usize, l: &String| i == at || l.trim() == freed || (taken && i == at + 1);
    let only_read_whole = lines.iter().enumerate().all(|(i, l)| {
        let in_time = i > at && (taken || i == at + 1);
        own(i, l) || (!mentions(&l.replace(&read, ""), &block) && (in_time || !l.contains(&read)))
    });
    if !only_read_whole {
        return lines;
    }
    let all = lines.iter().enumerate().filter(|(i, l)| !own(*i, l));
    let kept: Vec<String> = all.map(|(_, l)| l.replace(&read, "msg.data")).collect();
    copies_kept_for(kept, buildable)
}

/* A variable kept at the hash of a name, as a proxy keeps its implementation, has no
place in the order a file declares variables in. An author reads and writes it through
two small functions, and so does this. Only a variable that fills its slot is taken: an
address or a whole word. */
fn hashed_variables(c: &Contract) -> Vec<(&str, &str, &str)> {
    let hashed = |v: &&crate::decompile::StorageVar| {
        let whole = matches!(v.ty.as_str(), "address" | "uint256" | "bytes32");
        let named = identifier(&v.name) && !v.name.starts_with("stor_");
        let taken = c
            .functions
            .iter()
            .any(|f| f.name.trim_start_matches('_') == v.name);
        // A slot too far from the others to count up to is reached the same way.
        let far = u64::from_str_radix(v.slot.trim_start_matches("0x"), 16);
        let apart = v.slot.len() > 18 || far.is_ok_and(|at| at > WIDEST_GAP);
        apart && whole && named && !taken && v.fields.is_empty() && v.members.is_empty()
    };
    let all = c.storage.iter().filter(hashed);
    all.map(|v| (v.name.as_str(), v.slot.as_str(), v.ty.as_str()))
        .collect()
}

fn through_accessors(text: &str, hashed: &[(&str, &str, &str)]) -> String {
    let mut lines: Vec<String> = Vec::new();
    for line in text.lines() {
        let code = line.trim_start();
        let pad = &line[..line.len() - code.len()];
        let set = hashed.iter().find_map(|(name, _, _)| {
            let value = code
                .strip_prefix(name)?
                .strip_prefix(" = ")?
                .strip_suffix(';')?;
            Some(format!("{pad}_set_{name}({value});"))
        });
        lines.push(set.unwrap_or_else(|| line.to_string()));
    }
    let read = |(name, _, _): &(&str, &str, &str)| (name.to_string(), format!("_{name}()"));
    let reads: Vec<(String, String)> = hashed.iter().map(read).collect();
    renamed(&lines.join("\n"), &reads)
}

fn accessors(out: &str, hashed: &[(&str, &str, &str)]) -> String {
    let mut text = String::new();
    for (name, slot, ty) in hashed {
        // An address is read as its twenty bytes, as the code that uses it reads it.
        let read = match *ty {
            "address" => format!("and(sload({slot}), 0xffffffffffffffffffffffffffffffffffffffff)"),
            _ => format!("sload({slot})"),
        };
        if out.contains(&format!("_{name}()")) {
            text.push_str(&format!(
                "    function _{name}() private view returns ({ty} value) {{\n        \
                 assembly {{\n            value := {read}\n        }}\n    }}\n\n"
            ));
        }
        // shortcut: the whole slot is written, upgrade if a variable at a hashed place
        // is ever found to share its slot
        if out.contains(&format!("_set_{name}(")) {
            text.push_str(&format!(
                "    function _set_{name}({ty} value) private {{\n        \
                 assembly {{\n            sstore({slot}, value)\n        }}\n    }}\n\n"
            ));
        }
    }
    text
}

/* A value the compiler reads as one type, stated as another. Each is the same word read
another way, or the cut to fewer bytes that a store to a variable of that type makes. */
fn converted(from: &str, to: &str, value: &str) -> Option<String> {
    let width = |ty: &str, kind: &str| ty.strip_prefix(kind).and_then(|n| n.parse::<u32>().ok());
    let plain = |ty: &'static str| move |t: &str| t.strip_suffix(" payable").unwrap_or(t) == ty;
    let from = match from.strip_prefix("int_const ") {
        Some(number) if number.starts_with('-') => return None,
        Some(_) => "uint256",
        None => from,
    };
    let (unsigned, signed, bytes) = (
        width(from, "uint"),
        width(from, "int"),
        width(from, "bytes"),
    );
    let (address, flag) = (plain("address")(from), from == "bool");
    let held = match value.contains(' ') {
        true => format!("({value})"),
        false => value.to_string(),
    };
    let to = to.strip_suffix(" payable").unwrap_or(to);
    let stated = match (to, width(to, "uint"), width(to, "int"), width(to, "bytes")) {
        ("address", ..) if unsigned.is_some() => format!("address(uint160({value}))"),
        ("address", ..) if bytes == Some(32) => format!("address(uint160(uint256({value})))"),
        ("bool", ..) if unsigned.is_some() => format!("({held} != 0)"),
        ("bool", ..) if address => format!("({held} != address(0))"),
        (_, Some(256), ..) if address => format!("uint256(uint160({value}))"),
        (_, Some(_), ..) if flag => format!("({held} ? 1 : 0)"),
        (_, Some(256), ..) if bytes == Some(32) => format!("uint256({value})"),
        (_, Some(256), ..) if bytes.is_some() => format!("uint256(bytes32({value}))"),
        (_, Some(n), ..) if signed == Some(n) => format!("uint{n}({value})"),
        (_, Some(256), ..) if signed.is_some() => format!("uint256(int256({value}))"),
        (_, Some(n), ..) if unsigned.is_some_and(|m| m > n) => format!("uint{n}({value})"),
        (_, _, Some(n), _) if unsigned == Some(n) => format!("int{n}({value})"),
        (_, _, Some(n), _) if unsigned == Some(256) => format!("int{n}(int256({value}))"),
        (_, _, _, Some(32)) if unsigned == Some(256) => format!("bytes32({value})"),
        (_, _, _, Some(n)) if unsigned == Some(256) => format!("bytes{n}(bytes32({value}))"),
        (_, _, _, Some(n)) if bytes.is_some_and(|m| m > n) => format!("bytes{n}({value})"),
        (_, _, _, Some(32)) if address => format!("bytes32(uint256(uint160({value})))"),
        _ => return None,
    };
    Some(stated)
}

/* What an error of the compiler asks for, where it asks for a value of another type: the
text the error is about, with that type stated. An operator given two kinds of value
has the one that is no number stated as the number it is. */
fn asked(message: &str, value: &str) -> Option<String> {
    let first = |text: &'_ str| {
        text.split(". ")
            .next()
            .unwrap_or(text)
            .trim_end_matches('.')
            .to_string()
    };
    let wanted = [
        ("Type ", " is not implicitly convertible to expected type "),
        (
            "Return argument type ",
            " is not implicitly convertible to expected type (type of first return variable) ",
        ),
        (
            "Invalid type for argument in function call. Invalid implicit conversion from ",
            " to ",
        ),
    ];
    for (opens, between) in wanted {
        let found = message
            .strip_prefix(opens)
            .and_then(|rest| rest.split_once(between));
        if let Some((from, to)) = found {
            let to = first(to);
            // The error for a value declared with its first value is about the whole line.
            let (kept, given) = match split_top(value, " = ") {
                Some((declared, given)) => (&value[..declared.len() + 3], given),
                None => ("", value),
            };
            let stated = converted(from, to.strip_suffix(" requested").unwrap_or(&to), given);
            return stated.map(|given| format!("{kept}{given}"));
        }
    }
    // A contract or a payable address is made from an address, not from a number.
    let made = message
        .strip_prefix("Explicit type conversion not allowed from \"")
        .and_then(|rest| rest.split_once("\" to \""))
        .and_then(|(from, to)| {
            let to = to.split('"').next().unwrap_or(to);
            let (maker, given) = value.strip_suffix(')')?.split_once('(')?;
            let holder = to.starts_with("contract ") || to == "address payable";
            // A few bytes are the first bytes of a word, not a number cut short.
            let first_bytes = to.starts_with("bytes") && to != "bytes32";
            let stated = match (holder, first_bytes) {
                (true, _) => converted(from, "address", given)?,
                (false, true) => converted(from, "bytes32", given)?,
                (false, false) => return None,
            };
            Some(format!("{maker}({stated})"))
        });
    if made.is_some() {
        return made;
    }
    let member = message.strip_prefix("Member \"").and_then(|rest| {
        let (name, rest) =
            rest.split_once("\" not found or not visible after argument-dependent lookup in ")?;
        let holder = value.strip_suffix(name)?.strip_suffix('.')?;
        let known = ["code", "balance", "call", "staticcall", "delegatecall"].contains(&name);
        let as_address = converted(&first(rest), "address", holder).filter(|_| known)?;
        Some(format!("{as_address}.{name}"))
    });
    if member.is_some() {
        return member;
    }
    let told = [
        ("Built-in binary operator ", " cannot be applied to types "),
        ("Operator ", " not compatible with types "),
    ];
    let (sign, kinds) = told
        .iter()
        .find_map(|(opens, between)| message.strip_prefix(opens)?.split_once(between))?;
    let kinds = first(kinds);
    let (left, right) = kinds.split_once(" and ")?;
    let spaced = format!(" {sign} ");
    let at = (0..value.len()).rev().find(|at| {
        let before = value.get(..*at).unwrap_or("");
        let depth = before.chars().fold(0i32, |depth, c| {
            depth + i32::from(matches!(c, '(' | '[')) - i32::from(matches!(c, ')' | ']'))
        });
        depth == 0
            && value
                .get(*at..)
                .is_some_and(|rest| rest.starts_with(&spaced))
    })?;
    let (one, other) = (&value[..at], &value[at + spaced.len()..]);
    let unsigned = |kind: &str| kind.starts_with("uint") || kind.starts_with("int_const");
    // A signed number against an unsigned one is another test, not another spelling.
    let signed = |kind: &str| kind.starts_with("int") && !unsigned(kind);
    let number = |kind: &str, side: &str| match unsigned(kind) {
        true => None,
        false => converted(kind, "uint256", side),
    };
    let (new_one, new_other) = (number(left, one), number(right, other));
    let stated = !signed(left) && !signed(right) && (new_one.is_some() || new_other.is_some());
    stated.then(|| {
        let one = new_one.unwrap_or_else(|| one.to_string());
        format!(
            "{one}{spaced}{}",
            new_other.unwrap_or_else(|| other.to_string())
        )
    })
}

/* Changes to the text of a draft, each inside one function, made from the last to the
first so that the places of the others hold. One that lies around another is left for
the next time the compiler is asked. */
fn edited(draft: &Draft, mut edits: Vec<(usize, usize, String)>) -> Option<Draft> {
    edits.sort_by_key(|(start, ..)| std::cmp::Reverse(*start));
    let (mut text, mut spans) = (draft.text.clone(), draft.spans.clone());
    let mut low = usize::MAX;
    for (start, end, new) in edits {
        // The header of a helper stands just before what is kept as the helper.
        let line = text.get(..start).and_then(|before| before.rfind('\n'));
        let header = text[line.map_or(0, |at| at + 1)..].starts_with("    function ");
        let within = |(from, to, _): &(usize, usize, usize)| *from <= start && end <= *to;
        let inside = header || spans.iter().any(within);
        if end > low || !inside || text.get(start..end).is_none() {
            continue;
        }
        text.replace_range(start..end, &new);
        let moved = |at: &mut usize| {
            if *at > start {
                *at = *at + new.len() - (end - start);
            }
        };
        spans.iter_mut().for_each(|(from, to, _)| {
            moved(from);
            moved(to);
        });
        low = start;
    }
    (low != usize::MAX).then_some(Draft { text, spans })
}

// The lines of a draft, each with where it starts and the function it is in.
fn lines_of(draft: &Draft) -> impl Iterator<Item = (usize, Option<usize>, &str)> {
    let mut at = 0;
    draft.text.split('\n').map(move |line| {
        let start = at;
        at += line.len() + 1;
        let within = draft
            .spans
            .iter()
            .find(|(from, to, _)| *from <= start && start < *to);
        let headed = || {
            let after = draft.spans.iter().filter(|(from, _, _)| *from >= start);
            let next = after.min_by_key(|(from, _, _)| *from);
            next.filter(|_| line.starts_with("    function "))
        };
        (start, within.or_else(headed).map(|(_, _, i)| *i), line)
    })
}

type Mends = BTreeMap<(usize, String), String>;

// How often the compiler is asked again about one draft after its conversions are stated.
const CONVERSIONS: usize = 24;

/* A line the compiler was satisfied by once is written that way each time the file is
made again, so the compiler is asked about it once. */
fn mended(draft: Draft, mends: &Mends) -> Draft {
    let known = lines_of(&draft).filter_map(|(start, within, line)| {
        let mut new = mends.get(&(within?, line.to_string()))?;
        for _ in 0..8 {
            match mends.get(&(within?, new.clone())) {
                Some(next) => new = next,
                None => break,
            }
        }
        Some((start, start + line.len(), new.clone()))
    });
    let known: Vec<(usize, usize, String)> = known.collect();
    edited(&draft, known).unwrap_or(draft)
}

/* A function the printer declared as reading nothing, or changing nothing, where the
compiler finds that it does: the word in its header that says so, and what stands there
after. The compiler names what the function needs. */
fn declared_wrong(draft: &Draft, at: usize, message: &str) -> Option<(usize, usize, String)> {
    // A function that reads the ether it was sent takes ether, whatever its header said.
    let from = draft.text.get(..at)?.rfind("\n    function ")? + 1;
    if message.starts_with("\"msg.value\" and \"callvalue()\" can only be used in payable") {
        let head = &draft.text[from..at];
        let head = &head[..head.find(" {\n")?];
        let stated = [" external view", " external pure", " external"];
        let (found, word) = stated.iter().find_map(|w| Some((head.find(w)?, *w)))?;
        let paid = (!head.contains(" payable")).then(|| " external payable".to_string())?;
        return Some((from + found, from + found + word.len(), paid));
    }
    let worded = [
        ("Function declared as ", ", but this expression"),
        (
            "Function cannot be declared as ",
            " because this expression",
        ),
    ];
    let (was, rest) = worded
        .iter()
        .find_map(|(opens, then)| message.strip_prefix(opens)?.split_once(then))?;
    let needs = match rest.contains("requires \"view\"") || rest.contains("reads from") {
        true => " view",
        false if rest.contains("modifies the state") => "",
        false => return None,
    };
    let head = &draft.text[from..at];
    let head = &head[..head.find(" {\n")?];
    let word = format!(" {was}");
    let found = head
        .rfind(&word)
        .filter(|_| matches!(was, "pure" | "view"))?;
    Some((from + found, from + found + word.len(), needs.to_string()))
}

/* The draft with every conversion the compiler asked for stated, and those conversions
remembered by the line they were made on. */
fn converting(
    draft: &Draft,
    errors: &[(usize, usize, String)],
    mends: &mut Mends,
) -> Option<Draft> {
    let stated = errors.iter().filter_map(|(start, end, message)| {
        let value = draft.text.get(*start..*end)?;
        let converted = asked(message, value).map(|new| (*start, *end, new));
        converted.or_else(|| declared_wrong(draft, *start, message))
    });
    let mut stated: Vec<(usize, usize, String)> = stated.collect();
    stated.sort();
    stated.dedup();
    let better = edited(draft, stated)?;
    let before = lines_of(draft).zip(better.text.split('\n'));
    for ((_, within, old), new) in before.filter(|((_, _, old), new)| old != new) {
        if let Some(function) = within {
            mends.insert((function, old.to_string()), new.to_string());
        }
    }
    Some(better)
}

/* Framed code keeps every variable in a slot of its own and reads, writes and returns
the whole word. A file that declares such a variable an address or a flag would cut the
word to the type on the way in and out, which the code does not do. So each is declared
a word, and so is each value a function gives back. Where a line needs the address or
the flag in it, the compiler says so and the conversion is stated there. */
fn in_whole_words(c: &Contract) -> Contract {
    fn word(ty: &str) -> String {
        if let Some((key, value)) = ty
            .strip_prefix("mapping(")
            .and_then(|m| m.split_once(" => "))
        {
            let value = value.strip_suffix(')').unwrap_or(value);
            return format!("mapping({key} => {})", word(value));
        }
        if let Some((element, count)) = ty.rsplit_once('[') {
            return format!("{}[{count}", word(element));
        }
        match (elementary(ty), ty.starts_with("bytes")) {
            (true, true) => "bytes32".to_string(),
            (true, false) => "uint256".to_string(),
            (false, _) => ty.to_string(),
        }
    }
    let mut whole = c.clone();
    let alone = |v: &&mut crate::decompile::StorageVar| v.fields.is_empty() && v.members.is_empty();
    for v in whole.storage.iter_mut().filter(alone) {
        v.ty = word(&v.ty);
    }
    for f in whole.functions.iter_mut() {
        f.returns = f.returns.iter().map(|ty| word(ty)).collect();
    }
    whole
}

/* The draft names the contract every chain has for copying memory, and shows the copy
on the line after the call. A file calls it at its address. */
fn copies_called(text: &str) -> String {
    let lines = text.lines().map(|line| {
        let called = line.split_once(" = identity.").and_then(|(answer, call)| {
            let name = answer.trim_start();
            let pad = &answer[..answer.len() - name.len()];
            let one = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
            one.then(|| format!("{pad}({name}, ) = address(4).{call}"))
        });
        called.unwrap_or_else(|| line.to_string())
    });
    lines.collect::<Vec<String>>().join("\n")
}

// shortcut: a place worked out as the code runs is taken to lie within this much of the
// highest fixed place, give the frame its true end if code is found to reach past it
const FRAME_SLACK: u64 = 0x1_0000;

fn frame_end(c: &Contract) -> Option<u64> {
    let reached = c
        .functions
        .iter()
        .filter_map(|f| Some(f.framed.as_ref()?.1));
    reached
        .max()
        .map(|reach| crate::emit::FRAME + reach + FRAME_SLACK)
}

/* The bytes of the original that the text reads at places it works out as it runs, kept
in the file, with the two functions that read them. A place below the first one a call
names cannot be answered and stops the call, which the check then reports. */
fn own_code(out: &str, runtime: &[u8]) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let fixed = |name: &'static str, place: usize| {
        let calls = out.match_indices(name);
        let calls = calls.filter(move |(at, _)| !out[..*at].ends_with(word));
        calls.map(move |(at, _)| {
            let inside = &out[at + name.len()..];
            let mut rest = &inside[..close_of(inside).unwrap_or(0)];
            for _ in 0..place {
                rest = split_top(rest, ", ").map_or("", |(_, after)| after);
            }
            let stated = split_top(rest, ", ").map_or(rest, |(first, _)| first);
            stated.parse::<usize>().unwrap_or(0)
        })
    };
    let Some(start) = fixed("_code(", 2).chain(fixed("_coded(", 1)).min() else {
        return String::new();
    };
    let kept = runtime.get(start..).unwrap_or(&[]);
    format!(
        "    bytes private constant _CODE = hex\"{}\";

    function _code(uint256 to, uint256 from, uint256 fixed_, uint256 size) private pure {{
        bytes memory code = _CODE;
        assembly {{
            from := add(from, fixed_)
            if lt(from, {start}) {{
                invalid()
            }}
            from := sub(from, {start})
            calldatacopy(to, calldatasize(), size)
            let held := mload(code)
            if lt(from, held) {{
                let length := sub(held, from)
                if gt(length, size) {{
                    length := size
                }}
                let source := add(add(code, 32), from)
                for {{ let i := 0 }} lt(i, length) {{ i := add(i, 1) }} {{
                    mstore8(add(to, i), byte(0, mload(add(source, i))))
                }}
            }}
        }}
    }}

    function _coded(uint256 from, uint256 fixed_) private pure returns (uint256 word) {{
        bytes memory code = _CODE;
        assembly {{
            from := add(from, fixed_)
            if lt(from, {start}) {{
                invalid()
            }}
            from := sub(from, {start})
            let held := mload(code)
            if lt(from, held) {{
                word := mload(add(add(code, 32), from))
                let left := sub(held, from)
                if lt(left, 32) {{
                    word := and(word, not(shr(mul(8, left), not(0))))
                }}
            }}
        }}
    }}

",
        crate::hex::encode_plain(kept)
    )
}

fn closing(text: &str, open: char, close: char) -> Option<usize> {
    let mut depth = 1i32;
    text.char_indices().find_map(|(i, c)| {
        depth += i32::from(c == open) - i32::from(c == close);
        (depth == 0).then_some(i)
    })
}

/* A slot the code works out as it runs has no name a file can declare, and the draft
shows it as the slot in brackets. A file that is built reads and writes it as the code
does. A slot that is then indexed is left as it is: the text does not say whether the
index is a key or a place in a list. */
fn through_slots(text: &str, framed: bool, layout: &str) -> String {
    fn word(c: char) -> bool {
        c.is_ascii_alphanumeric() || c == '_'
    }
    /* A slot the layout could not declare is still named by its number in the text: one
    at a hash, or one whose bytes are declared piece by piece and that is read here as
    the whole word. It is read and written as the slot it is. */
    let named = |name: &str| {
        let number = name.starts_with(|c: char| c.is_ascii_digit()) && !name.contains('_');
        number && !layout.contains(&format!(" stor_{name};"))
    };
    // Framed text names a slot whole, so what follows the brackets is done to the word.
    let read = |text: &str| slots_read(text, framed, &named);
    fn slots_read(text: &str, framed: bool, named: &dyn Fn(&str) -> bool) -> String {
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(at) = rest.find("stor") {
            let transient = rest[..at].ends_with('t');
            let start = at - usize::from(transient);
            let after = &rest[at + 4..];
            let whole = |end: usize| framed || !after[end..].starts_with(['[', '.']);
            let place = match after.strip_prefix('[') {
                Some(inner) => closing(inner, '[', ']')
                    .filter(|end| whole(end + 2))
                    .map(|end| (slots_read(&inner[..end], framed, named), end + 2)),
                None => after.strip_prefix('_').and_then(|name| {
                    let end = name.find(|c: char| !word(c)).unwrap_or(name.len());
                    let number = match transient {
                        true => name.starts_with(|c: char| c.is_ascii_digit()),
                        false => named(&name[..end]),
                    };
                    (number && whole(end + 1)).then(|| (name[..end].to_string(), end + 1))
                }),
            };
            match place.filter(|_| !rest[..start].ends_with(word)) {
                Some((slot, used)) => {
                    let reader = if transient { "_tload" } else { "_sload" };
                    out.push_str(&format!("{}{reader}({slot})", &rest[..start]));
                    rest = &after[used..];
                }
                None => {
                    out.push_str(&rest[..at + 4]);
                    rest = after;
                }
            }
        }
        out + rest
    }
    let written = |code: &str| -> Option<String> {
        let code = code.strip_suffix(';')?;
        let worked_out = [("stor[", "_sstore"), ("tstor[", "_tstore")];
        let worked_out = worked_out.into_iter().find_map(|(open, writer)| {
            let inner = code.strip_prefix(open)?;
            let end = closing(inner, '[', ']')?;
            let value = inner[end + 1..].strip_prefix(" = ")?;
            Some((writer, &inner[..end], value))
        });
        let fixed = || {
            let (name, value) = code.strip_prefix("tstor_")?.split_once(" = ")?;
            let number = name.starts_with(|c: char| c.is_ascii_digit()) && name.chars().all(word);
            number.then_some(("_tstore", name, value))
        };
        let undeclared = || {
            let (name, value) = code.strip_prefix("stor_")?.split_once(" = ")?;
            (name.chars().all(word) && named(name)).then_some(("_sstore", name, value))
        };
        let (writer, slot, value) = worked_out.or_else(fixed).or_else(undeclared)?;
        let one = !value.contains(';');
        one.then(|| format!("{writer}({}, {});", read(slot), read(value)))
    };
    let lines = text.lines().map(|line| {
        let code = line.trim_start();
        let pad = &line[..line.len() - code.len()];
        match written(code) {
            Some(write) => format!("{pad}{write}"),
            None => read(line),
        }
    });
    lines.collect::<Vec<String>>().join("\n")
}

fn hashed_slot(slot: u64) -> String {
    let mut word = [0u8; 32];
    word[24..].copy_from_slice(&slot.to_be_bytes());
    format!("0x{}", crate::hex::encode_plain(&keccak::keccak256(&word)))
}

fn word_context(line: &str, at: usize, end: usize, c: &Contract) -> bool {
    if line[..at].matches('"').count() % 2 == 1 {
        return false;
    }
    let before = line[..at].trim_end();
    let after = line[end..].trim_start();
    if after.starts_with(['.', '[', '(']) {
        return false;
    }
    let ops = [
        "&", "|", "^", ">>", "<<", "+", "-", "*", "/", "%", "==", "!=", "<", ">",
    ];
    if ops
        .iter()
        .any(|op| after.starts_with(op) || before.ends_with(op))
        || before.ends_with('~')
    {
        return true;
    }
    let code = line.trim_start();
    if before.ends_with(" =") && after.starts_with(';') {
        if code.starts_with("uint256 ") {
            return true;
        }
        if let Some((lhs, _)) = code.split_once(" = ") {
            if numbered_name(lhs, "v") == Some(lhs) || numbered_name(lhs, "t") == Some(lhs) {
                return true;
            }
        }
    }
    let mut depth = 0i32;
    let mut arg_idx = 0usize;
    let mut open_pos = None;
    for (i, ch) in line[..at].char_indices().rev() {
        match ch {
            ')' | ']' => depth += 1,
            '(' | '[' => {
                if depth == 0 {
                    if ch == '(' {
                        open_pos = Some(i);
                    }
                    break;
                }
                depth -= 1;
            }
            ',' if depth == 0 => arg_idx += 1,
            _ => {}
        }
    }
    if let Some(open) = open_pos {
        let callee_start = line[..open].rfind(|ch| !is_word(ch)).map_or(0, |i| i + 1);
        let callee = &line[callee_start..open];
        let raw_arg = matches!(
            callee,
            "_store"
                | "_sstore"
                | "_tstore"
                | "_byte"
                | "_wrapping_add"
                | "_wrapping_sub"
                | "_wrapping_mul"
                | "_wrapping_exp"
                | "_div"
                | "_mod"
                | "_sdiv"
                | "_smod"
        );
        if raw_arg {
            return true;
        }
        if let Some(helper) = c
            .functions
            .iter()
            .find(|h| h.kind == FnKind::Internal && h.name == callee)
        {
            if helper
                .params
                .get(arg_idx)
                .is_some_and(|p| p.ty == "uint256")
            {
                return true;
            }
        }
    }
    false
}

fn storage_name<'a>(renamed_vars: &'a [(String, String)], orig: &'a str) -> &'a str {
    renamed_vars
        .iter()
        .find(|(from, _)| from == orig)
        .map_or(orig, |(_, to)| to.as_str())
}

struct TopString<'a> {
    name: &'a str,
    slot: u64,
    base: String,
}

struct MemberString<'a> {
    name: &'a str,
    slot: u64,
    member: &'a str,
    offset: u64,
}

struct VyperMap<'a> {
    name: &'a str,
    slot: u64,
    depth: usize,
    val_ty: &'a str,
}

/* Solidity rejects bitwise and raw word accesses on `string` and `bytes` storage refs.
Lowering those raw accesses to `_sload` and `_sstore` leaves valid `return name` reads
intact while matching EVM storage layout. */
fn through_raw_strings(
    c: &Contract,
    f: &Function,
    renamed_vars: &[(String, String)],
    text: &str,
) -> String {
    let shadowed = |name: &str| {
        f.params.iter().any(|p| p.name == name) || f.locals.iter().any(|(l, _)| l == name)
    };
    let string_params: BTreeSet<&str> = f
        .params
        .iter()
        .filter(|p| matches!(p.ty.as_str(), "string" | "bytes"))
        .map(|p| p.name.as_str())
        .collect();
    let parse_slot = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok();
    let top_strings: Vec<TopString<'_>> = c
        .storage
        .iter()
        .filter(|v| {
            v.fields.is_empty()
                && v.members.is_empty()
                && matches!(v.ty.as_str(), "string" | "bytes")
        })
        .filter_map(|v| {
            let name = storage_name(renamed_vars, &v.name);
            let slot = parse_slot(&v.slot)?;
            (!shadowed(name) && mentions(text, name)).then(|| TopString {
                name,
                slot,
                base: hashed_slot(slot),
            })
        })
        .collect();
    let string_vars: BTreeSet<&str> = top_strings.iter().map(|s| s.name).collect();
    let member_strings: Vec<MemberString<'_>> = c
        .storage
        .iter()
        .filter(|v| {
            !v.members.is_empty()
                && v.ty.starts_with("mapping(")
                && v.ty.matches(" => ").count() == 1
        })
        .flat_map(|v| {
            let name = storage_name(renamed_vars, &v.name);
            let slot = parse_slot(&v.slot);
            v.members.iter().filter_map(move |m| {
                let raw_member =
                    matches!(m.ty.as_str(), "string" | "bytes") || m.ty.ends_with("[]");
                let slot = slot?;
                (raw_member && !shadowed(name) && mentions(text, name)).then_some(MemberString {
                    name,
                    slot,
                    member: m.name.as_str(),
                    offset: m.offset,
                })
            })
        })
        .collect();
    if top_strings.is_empty() && member_strings.is_empty() {
        return text.to_string();
    }
    let replace_reads = |line: &str, name: &str, slot: u64, base: &str| -> String {
        let mut line = line.to_string();
        let indexed = format!("{name}[");
        let mut from = 0;
        while let Some(found) = line[from..].find(&indexed) {
            let at = from + found;
            let inside = at + indexed.len();
            let apart = !line[..at].ends_with(is_word) && !line[..at].ends_with('.');
            let Some(end) = closing(&line[inside..], '[', ']').filter(|_| apart) else {
                from = inside;
                continue;
            };
            let idx = line[inside..inside + end].trim();
            let read = match idx {
                "0" => format!("_sload({base})"),
                _ => format!("_sload({base} + ({idx}))"),
            };
            line.replace_range(at..inside + end + 1, &read);
            from = at + read.len();
        }
        let mut from = 0;
        while let Some(found) = line[from..].find(name) {
            let at = from + found;
            let end = at + name.len();
            let apart = !line[..at].ends_with(is_word)
                && !line[..at].ends_with('.')
                && !line[end..].starts_with(is_word);
            if apart && word_context(&line, at, end, c) {
                let read = format!("_sload({slot})");
                line.replace_range(at..end, &read);
                from = at + read.len();
            } else {
                from = end;
            }
        }
        line
    };
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    for var in &top_strings {
        let indexed_open = format!("{}[", var.name);
        let assign_open = format!("{} = ", var.name);
        for line in &mut lines {
            let code = line.trim_start();
            let pad = &line[..line.len() - code.len()];
            if let Some(rest) = code.strip_prefix(&indexed_open) {
                if let Some(end) = closing(rest, '[', ']') {
                    if let Some(val) = rest[end + 1..]
                        .strip_prefix(" = ")
                        .and_then(|v| v.strip_suffix(';'))
                    {
                        let idx = rest[..end].trim();
                        let target = match idx {
                            "0" => var.base.clone(),
                            _ => format!("{} + ({idx})", var.base),
                        };
                        let val = replace_reads(val, var.name, var.slot, &var.base);
                        *line = format!("{pad}_sstore({target}, {val});");
                        continue;
                    }
                }
            }
            if let Some(val) = code
                .strip_prefix(&assign_open)
                .and_then(|v| v.strip_suffix(';'))
            {
                let vtrim = val.trim();
                let is_str_val = vtrim.starts_with('"')
                    || vtrim.starts_with("hex\"")
                    || vtrim.starts_with("string(")
                    || vtrim.starts_with("bytes(")
                    || vtrim.starts_with("_string(")
                    || vtrim.starts_with("_bytes(")
                    || string_params.contains(vtrim)
                    || string_vars.contains(vtrim);
                if !is_str_val {
                    let val = replace_reads(val, var.name, var.slot, &var.base);
                    *line = format!("{pad}_sstore({}, {val});", var.slot);
                    continue;
                }
            }
            *line = replace_reads(line, var.name, var.slot, &var.base);
        }
    }
    for var in &member_strings {
        let open = format!("{}[", var.name);
        let suffix = format!(".{}", var.member);
        for line in &mut lines {
            let mut from = 0;
            while let Some(found) = line[from..].find(&open) {
                let at = from + found;
                let inside = at + open.len();
                let apart = !line[..at].ends_with(is_word) && !line[..at].ends_with('.');
                let Some(end) = closing(&line[inside..], '[', ']').filter(|_| apart) else {
                    from = inside;
                    continue;
                };
                let after_bracket = inside + end + 1;
                if !line[after_bracket..].starts_with(&suffix) {
                    from = inside;
                    continue;
                }
                let expr_end = after_bracket + suffix.len();
                if line[expr_end..].starts_with(is_word) || !word_context(line, at, expr_end, c) {
                    from = expr_end;
                    continue;
                }
                let key = &line[inside..inside + end];
                let base = format!(
                    "uint256(keccak256(abi.encode({key}, uint256({}))))",
                    var.slot
                );
                let addr = match var.offset {
                    0 => base,
                    off => format!("{base} + {off}"),
                };
                let read = format!("_sload({addr})");
                line.replace_range(at..expr_end, &read);
                from = at + read.len();
            }
        }
    }
    lines.join("\n")
}

// Vyper hashes mapping keys as `keccak256(slot, key)`, opposite to Solidity's `(key, slot)`.
fn through_vyper_maps(
    c: &Contract,
    f: &Function,
    renamed_vars: &[(String, String)],
    text: &str,
) -> String {
    let shadowed = |name: &str| {
        f.params.iter().any(|p| p.name == name) || f.locals.iter().any(|(l, _)| l == name)
    };
    let parse_slot = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok();
    let maps: Vec<VyperMap<'_>> = c
        .storage
        .iter()
        .filter(|v| v.fields.is_empty() && v.members.is_empty() && v.ty.starts_with("mapping("))
        .filter_map(|v| {
            let name = storage_name(renamed_vars, &v.name);
            let slot = parse_slot(&v.slot)?;
            let (keys, val_ty) = read_under(&v.ty);
            let simple = matches!(val_ty, "uint256" | "address" | "bool" | "bytes32");
            (simple && !keys.is_empty() && !shadowed(name) && mentions(text, name)).then_some(
                VyperMap {
                    name,
                    slot,
                    depth: keys.len(),
                    val_ty,
                },
            )
        })
        .collect();
    if maps.is_empty() {
        return text.to_string();
    }
    let parse_indices = |s: &str, depth: usize| -> Option<(Vec<String>, usize)> {
        let mut keys = Vec::with_capacity(depth);
        let mut pos = 0;
        for _ in 0..depth {
            if !s[pos..].starts_with('[') {
                return None;
            }
            let close = closing(&s[pos + 1..], '[', ']')?;
            keys.push(s[pos + 1..pos + 1 + close].to_string());
            pos += close + 2;
        }
        (!s[pos..].starts_with('[')).then_some((keys, pos))
    };
    let vyper_slot = |slot: u64, keys: &[String]| -> String {
        let mut expr = format!("uint256({slot})");
        for key in keys {
            expr = format!("uint256(keccak256(abi.encode({expr}, {key})))");
        }
        expr
    };
    let read_as = |slot_expr: &str, val_ty: &str| -> String {
        match val_ty {
            "address" => format!("address(uint160(_sload({slot_expr})))"),
            "bool" => format!("(_sload({slot_expr}) != 0)"),
            "bytes32" => format!("bytes32(_sload({slot_expr}))"),
            _ => format!("_sload({slot_expr})"),
        }
    };
    let write_as = |val: &str, val_ty: &str| -> String {
        match val_ty {
            "address" => format!("uint256(uint160({val}))"),
            "bool" => format!("({val} ? 1 : 0)"),
            "bytes32" => format!("uint256({val})"),
            _ => val.to_string(),
        }
    };
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    for map in &maps {
        let open = format!("{}[", map.name);
        let replace_reads = |s: &str| -> String {
            let mut line = s.to_string();
            let mut from = 0;
            while let Some(found) = line[from..].find(&open) {
                let at = from + found;
                let apart = !line[..at].ends_with(is_word) && !line[..at].ends_with('.');
                let bracket = at + map.name.len();
                let Some((keys, used)) = apart
                    .then(|| parse_indices(&line[bracket..], map.depth))
                    .flatten()
                else {
                    from = bracket + 1;
                    continue;
                };
                let slot_expr = vyper_slot(map.slot, &keys);
                let read = read_as(&slot_expr, map.val_ty);
                line.replace_range(at..bracket + used, &read);
                from = at + read.len();
            }
            line
        };
        for line in &mut lines {
            let code = line.trim_start();
            let pad = &line[..line.len() - code.len()];
            if let Some(rest) = code.strip_prefix(map.name) {
                if let Some((keys, used)) = parse_indices(rest, map.depth) {
                    if let Some(val) = rest[used..]
                        .strip_prefix(" = ")
                        .and_then(|v| v.strip_suffix(';'))
                    {
                        let keys: Vec<String> = keys.iter().map(|k| replace_reads(k)).collect();
                        let val = replace_reads(val);
                        let slot_expr = vyper_slot(map.slot, &keys);
                        *line =
                            format!("{pad}_sstore({slot_expr}, {});", write_as(&val, map.val_ty));
                        continue;
                    }
                }
            }
            *line = replace_reads(line);
        }
    }
    lines.join("\n")
}

/* An array the code never asks the length of is not one a file can index. Old Vyper
keeps a list where Solidity keeps the elements of an array, at the hash of its slot, and
keeps no length beside it. Solidity tests every index against the length, finds nothing
there, and fails. Such an array is read and written through two functions that go to the
element as the code does. Only arrays of whole words are taken, where an element is a slot. */
fn lists_without_length<'a>(c: &'a Contract, renamed: &'a [(String, String)]) -> Vec<&'a str> {
    let unasked = |name: &str| {
        let asks = [
            format!("{name}.length"),
            format!("{name}.push("),
            format!("{name}.pop("),
        ];
        let asked = |f: &Function| asks.iter().any(|a| f.code.contains(a));
        !c.functions.iter().any(asked)
    };
    let listed = |v: &&crate::decompile::StorageVar| {
        matches!(v.ty.as_str(), "address[]" | "uint256[]") && !v.fixed_array && unasked(&v.name)
    };
    let now = |v: &'a crate::decompile::StorageVar| {
        let given = renamed.iter().find(|(from, _)| *from == v.name);
        given.map_or(v.name.as_str(), |(_, to)| to.as_str())
    };
    c.storage.iter().filter(listed).map(now).collect()
}

fn through_items(text: &str, lists: &[&str]) -> String {
    let mut text = text.to_string();
    for list in lists {
        let open = format!("{list}[");
        let mut out: Vec<String> = Vec::new();
        for line in text.lines() {
            let code = line.trim_start();
            let pad = &line[..line.len() - code.len()];
            // A line that sets an element, then every place one is read.
            let set = code.strip_prefix(&open).and_then(|rest| {
                let end = closing(rest, '[', ']')?;
                let value = rest[end + 1..].strip_prefix(" = ")?.strip_suffix(';')?;
                Some(format!("{pad}_put({list}, {}, {value});", &rest[..end]))
            });
            let mut line = set.unwrap_or_else(|| line.to_string());
            let mut from = 0;
            while let Some(found) = line[from..].find(&open) {
                let at = from + found;
                let inside = at + open.len();
                let apart = !line[..at].ends_with(is_word) && !line[..at].ends_with("_put(");
                let Some(end) = closing(&line[inside..], '[', ']').filter(|_| apart) else {
                    from = inside;
                    continue;
                };
                let read = format!("_item({list}, {})", &line[inside..inside + end]);
                line.replace_range(at..inside + end + 1, &read);
                from = at + read.len();
            }
            out.push(line);
        }
        text = out.join("\n");
    }
    text
}

fn words_of(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
}

const ERC20: [&str; 6] = [
    "totalSupply()",
    "balanceOf(address)",
    "transfer(address,uint256)",
    "transferFrom(address,address,uint256)",
    "approve(address,uint256)",
    "allowance(address,address)",
];

// An interface is named after the standard its function belongs to, or after the
// variable that holds the contract where an author named one.
fn interface(target: &str, signature: &str) -> String {
    if ERC20.contains(&signature) {
        return "IERC20".to_string();
    }
    let name = target.trim_start_matches('_');
    let own = !name.is_empty() && name.chars().all(|c| c.is_ascii_alphabetic());
    match (own, name.chars().next()) {
        (true, Some(first)) => format!("I{}{}", first.to_ascii_uppercase(), &name[1..]),
        _ => "IContract".to_string(),
    }
}

struct Outside<'a> {
    number: &'a str,
    target: &'a str,
    method: &'a str,
    options: &'a str,
    signature: &'a str,
    given: &'a str,
}

fn outside_call(code: &str) -> Option<Outside<'_>> {
    let (number, rest) = code.strip_prefix("(success_")?.split_once(", ")?;
    let (_, rest) = rest.split_once(") = ")?;
    let (head, rest) = rest.split_once("(abi.encodeWithSignature(\"")?;
    let (signature, rest) = rest.split_once('"')?;
    let given = rest.strip_suffix("));")?;
    let given = given.strip_prefix(", ").unwrap_or(given);
    let (head, options) = match head.strip_suffix('}') {
        Some(opened) => opened.rsplit_once('{')?,
        None => (head, ""),
    };
    let (target, method) = head.rsplit_once('.')?;
    let call = Outside {
        number,
        target,
        method,
        options,
        signature,
        given,
    };
    matches!(method, "call" | "staticcall").then_some(call)
}

// The name a value a call gave back goes by: the function's own, without the words an
// author leaves out, and unlike every name the function already has.
fn answer_name(function: &str, taken: &BTreeSet<String>) -> String {
    const RESERVED: [&str; 12] = [
        "address", "after", "default", "length", "match", "now", "of", "payable", "this", "type",
        "var", "in",
    ];
    let cut = function.strip_prefix("get").unwrap_or(function);
    let cut = cut.strip_suffix("Of").unwrap_or(cut);
    let cut = cut.trim_matches('_');
    let base: String = match cut.chars().next() {
        Some(first) if first.is_ascii_alphabetic() => {
            format!("{}{}", first.to_ascii_lowercase(), &cut[1..])
        }
        _ => "answer".to_string(),
    };
    let free = |name: &String| !taken.contains(name) && !RESERVED.contains(&name.as_str());
    let numbered = (2..).map(|i| format!("{base}{i}"));
    std::iter::once(base.clone())
        .chain(numbered)
        .find(free)
        .unwrap_or(base)
}

/* What a compiler writes for a call made by name: a test that the address holds code,
the call, the failure handed on as it came, a test that the answer is long enough, and
for a narrow type a test that the word holds nothing else. A call the text shows with all
of that is the call by name, and the tests go, as the compiler writes them again. A call
that lacks one of them was not made by name, or not by a compiler that tests, and stays
as it is. */
fn typed_call(
    lines: &[String],
    at: usize,
    taken: &mut BTreeSet<String>,
    validated: bool,
    called: &Called,
) -> Option<Vec<String>> {
    let depth = depth_of(&lines[at]);
    let call = outside_call(lines[at].trim())?;
    let (flag, data) = (
        format!("success_{}", call.number),
        format!("returned_{}", call.number),
    );
    let code = |i: usize| lines.get(i).map_or("", |l| l.trim());
    let mut rest: Vec<String> = if code(at + 1) == format!("if (!{flag}) {{") {
        let shaped = code(at + 2) == HANDED_ON && code(at + 3) == "}";
        lines.get(at + 4..).filter(|_| shaped)?.to_vec()
    } else if code(at + 1) == format!("if ({flag}) {{") {
        let close = (at + 2..lines.len()).find(|i| depth_of(&lines[*i]) <= depth)?;
        let shaped = lines[close] == format!("{}}} else {{", " ".repeat(depth))
            && code(close + 1) == HANDED_ON
            && code(close + 2) == "}";
        let inner = lines[at + 2..close]
            .iter()
            .map(|l| l[4.min(l.len())..].to_string());
        let after = lines.get(close + 3..).filter(|_| shaped)?;
        inner.chain(after.iter().cloned()).collect()
    } else {
        return None;
    };
    let size = |code: &str| -> Option<usize> {
        let test = code.strip_prefix("require(")?.strip_suffix(");")?;
        let signed = test.strip_prefix("int256(_returndatasize()) >= ");
        let least = signed.or_else(|| test.strip_prefix("_returndatasize() >= "))?;
        let bytes = least
            .parse::<usize>()
            .ok()
            .filter(|b| *b > 0 && b % 32 == 0)?;
        Some(bytes / 32)
    };
    // A compiler rounds the length of the answer up to whole words before it reads it.
    let rounded = rest.first().and_then(|l| {
        let (name, value) = l.trim().split_once(" = _returndatasize() + 31 & 0x")?;
        let whole_words = value.strip_suffix("e0;")?.chars().all(|c| c == 'f');
        let read = lines[..at]
            .iter()
            .chain(&rest[1..])
            .any(|l| mentions(l, name));
        (whole_words && numbered_name(name, "v") == Some(name) && !read).then_some(())
    });
    if rounded.is_some() {
        rest.remove(0);
    }
    let tested = format!("require({}.code.length != 0);", call.target);
    let holds_code = at > 0 && lines[at - 1] == format!("{}{tested}", " ".repeat(depth));
    let in_scope = |l: &String| l.trim().is_empty() || depth_of(l) >= depth;
    let words = rest
        .first()
        .filter(|l| in_scope(l))
        .and_then(|l| size(l.trim()));
    match words {
        Some(_) => drop(rest.remove(0)),
        None if holds_code => {}
        None => return None,
    }
    let mut types = vec!["uint256".to_string(); words.unwrap_or(0)];
    let word = |i: usize| format!("_word({data}, {})", 32 * i);
    loop {
        let line = rest.first().filter(|_| validated).map_or("", |l| l.trim());
        let found = (0..types.len()).find_map(|i| {
            let test = line.strip_prefix(&format!("require({} == ", word(i)))?;
            let cast = test.strip_suffix(");")?;
            let ty = match cast.strip_suffix(&format!("({})", word(i))) {
                Some(ty) if sized(ty, "uint", |bits| bits % 8 == 0 && bits < 256) => ty,
                _ if cast == format!("address(uint160({}))", word(i)) => "address",
                _ if cast == format!("({} != 0)", word(i)) => "bool",
                _ => return None,
            };
            Some((i, ty.to_string()))
        });
        let Some((i, ty)) = found.filter(|(i, _)| types[*i] == "uint256") else {
            break;
        };
        types[i] = ty;
        rest.remove(0);
    }
    let scope = rest.iter().position(|l| !in_scope(l)).unwrap_or(rest.len());
    let before = lines[..at].iter().chain(&rest[scope..]);
    let own = lines[..at].iter().chain(&rest);
    if before.clone().any(|l| mentions(l, &data)) || own.clone().any(|l| mentions(l, &flag)) {
        return None;
    }
    let reads = |i: usize| rest[..scope].iter().any(|l| l.contains(&word(i)));
    let function = crate::sigs::name_of(call.signature);
    let mut names: Vec<Option<String>> = Vec::new();
    for i in 0..types.len() {
        let numbered = match types.len() {
            1 => function.to_string(),
            _ => format!("{function}{i}"),
        };
        let name = reads(i).then(|| answer_name(&numbered, taken));
        taken.extend(name.clone());
        names.push(name);
    }
    for line in &mut rest[..scope] {
        for (i, name) in names.iter().enumerate() {
            let (Some(name), read) = (name, word(i)) else {
                continue;
            };
            let (narrow, wide) = match types[i].as_str() {
                "uint256" => (read.clone(), name.clone()),
                "address" => (
                    format!("address(uint160({read}))"),
                    format!("uint256(uint160({name}))"),
                ),
                "bool" => (format!("({read} != 0)"), format!("({name} ? 1 : 0)")),
                ty => (format!("{ty}({read})"), format!("uint256({name})")),
            };
            *line = line.replace(&narrow, name).replace(&read, &wide);
        }
    }
    if rest[..scope].iter().any(|l| mentions(l, &data)) {
        return None;
    }
    let listed = match names.iter().filter(|n| n.is_some()).count() {
        0 => String::new(),
        _ if names.len() == 1 => format!("{} {} = ", types[0], names[0].clone()?),
        _ if lines[at].contains("unchecked(") => return None,
        _ => {
            let each = |(ty, name): (&String, &Option<String>)| match name {
                Some(name) => format!("{ty} {name}"),
                None => String::new(),
            };
            let all: Vec<String> = types.iter().zip(&names).map(each).collect();
            format!("({}) = ", all.join(", "))
        }
    };
    let named = interface(call.target, call.signature);
    let mut tail = "external".to_string();
    if call.method == "staticcall" {
        tail.push_str(" view");
    }
    if call.options.contains("value: ") {
        tail.push_str(" payable");
    }
    if !types.is_empty() {
        tail.push_str(&format!(" returns ({})", types.join(", ")));
    }
    let key = (named.clone(), call.signature.to_string());
    let declared = called.borrow().get(&key).cloned();
    if declared.is_some_and(|as_before| as_before != tail) {
        return None;
    }
    called.borrow_mut().insert(key, tail);
    let options = match call.options {
        "" => String::new(),
        given => format!("{{{given}}}"),
    };
    let made = format!(
        "{}{listed}{named}({}).{function}{options}({});",
        " ".repeat(depth),
        call.target,
        call.given
    );
    /* A current compiler makes the test for code only where no answer is read, so beside
    a call that reads one the test stays as a line of its own. It is not idle there: the
    contracts a chain provides hold no code and answer all the same, and only the test
    stops a call to one of them. */
    let kept = at - usize::from(holds_code && words.is_none());
    let mut out = lines[..kept].to_vec();
    out.push(made);
    out.extend(rest);
    Some(out)
}

fn typed_calls(text: &str, taken: BTreeSet<&str>, validated: bool, called: &Called) -> String {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut taken: BTreeSet<String> = taken
        .into_iter()
        .chain(words_of(text))
        .map(String::from)
        .collect();
    let mut at = 0;
    while at < lines.len() {
        match typed_call(&lines, at, &mut taken, validated, called) {
            Some(folded) => lines = folded,
            None => at += 1,
        }
    }
    lines.join("\n")
}

// The interfaces the calls by name go through, each with the functions called.
fn interfaces_declared(called: &Called) -> String {
    let mut out = String::new();
    let mut open = "";
    let called = called.borrow();
    for ((name, signature), tail) in called.iter() {
        if open != name {
            out.push_str(if open.is_empty() { "" } else { "}\n\n" });
            out.push_str(&format!("interface {name} {{\n"));
            open = name;
        }
        let function = crate::sigs::name_of(signature);
        // A value of no fixed length is declared with the place it is read from.
        let placed = |ty: String| match ty.ends_with(']') || ty == "bytes" || ty == "string" {
            true => format!("{ty} calldata"),
            false => ty,
        };
        let params = crate::sigs::params_of(signature).into_iter().map(placed);
        let params = params.collect::<Vec<_>>().join(", ");
        out.push_str(&format!("    function {function}({params}) {tail};\n"));
    }
    if !open.is_empty() {
        out.push_str("}\n\n");
    }
    out
}

fn mentions(line: &str, name: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    line.match_indices(name)
        .any(|(at, _)| !line[..at].ends_with(word) && !line[at + name.len()..].starts_with(word))
}

/* A value is declared where it is given, when everything that reads it lies after that
in the same block. A value given afresh in several blocks is declared in each. The
compiler frees the place of a value when its block ends, which a long function needs to
stay within the sixteen values it can reach. A value read before it is given, or read
outside the block that gave it, is declared once at the top. */
fn placed(text: &str, declared: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let closes = |from: usize| {
        let depth = depth_of(lines[from]);
        let ends = |l: &&str| !l.trim().is_empty() && depth_of(l) < depth;
        let rest = lines[from + 1..].iter().position(ends);
        rest.map_or(lines.len(), |k| from + 1 + k)
    };
    let mut top = String::new();
    let mut inner: BTreeMap<usize, String> = BTreeMap::new();
    for declaration in declared.lines() {
        let stated = declaration.trim().trim_end_matches(';');
        let name = stated.rsplit(' ').next().unwrap_or(stated);
        let gives = |at: usize| {
            let (targets, value) = lines[at].trim().split_once(" = ").unwrap_or(("", ""));
            let listed = targets.starts_with('(') && targets.ends_with(')');
            let given = targets == name || (listed && mentions(targets, name));
            given && !mentions(value, name) && depth_of(lines[at]) > 8
        };
        let uses = (0..lines.len()).filter(|i| mentions(lines[*i], name));
        let mut given_at: Vec<usize> = Vec::new();
        let mut covered = 0;
        let mut scoped = true;
        for at in uses {
            if at < covered {
                continue;
            }
            scoped &= gives(at);
            given_at.push(at);
            covered = closes(at);
        }
        if !scoped || given_at.is_empty() {
            top.push_str(&format!("{declaration}\n"));
            continue;
        }
        for at in given_at {
            let pad = " ".repeat(depth_of(lines[at]));
            let here = inner.entry(at).or_default();
            here.push_str(&format!("{pad}{}\n", declaration.trim()));
        }
    }
    let mut out = top;
    for (i, line) in lines.iter().enumerate() {
        out.push_str(inner.get(&i).map_or("", String::as_str));
        out.push_str(line);
        if i + 1 < lines.len() {
            out.push('\n');
        }
    }
    out
}

pub fn close_of(text: &str) -> Option<usize> {
    closing(text, '(', ')')
}

// A sum on an address in memory is the compiler's own, which it never tests.
fn past_addresses(code: &str) -> &str {
    if let Some((_, rest)) = code.split_once(" = _free(); _take(") {
        return past_addresses(rest.split_once("); ").map_or("", |(_, after)| after));
    }
    let helpers = [
        ("_take(", 1),
        ("_store(", 1),
        ("_store8(", 1),
        ("_copy(", 2),
        ("_copy_calldata(", 2),
        ("_copy_returned(", 2),
    ];
    let Some((name, addresses)) = helpers.iter().find(|(name, _)| code.starts_with(name)) else {
        return code;
    };
    let (mut depth, mut left) = (0i32, *addresses);
    for (i, c) in code[name.len()..].char_indices() {
        depth += i32::from(c == '(') - i32::from(c == ')');
        left -= usize::from(c == ',' && depth == 0);
        if left == 0 {
            return &code[name.len() + i..];
        }
    }
    code
}

/* The printer marks arithmetic the code does not test for overflow. A file can say so
only for a whole statement. A statement goes in an unchecked block when every sum in it
is marked, as a block around one that is tested would stop the test. */
/* Arithmetic that must not be tested, inside a line that also has arithmetic that must,
or a text. A file can only mark a whole statement, so the untested part is worked out
on a line of its own just before, and the line reads the result. That is the same where
the line works everything out whichever way it goes: not in a test with `&&`, `||` or
`?`, where a part may never be reached, and not in the test of a loop. */
fn unchecked_ahead(line: &str, at: usize) -> Option<String> {
    const MARK: &str = "unchecked(";
    let code = line.trim_start();
    let indent = &line[..line.len() - code.len()];
    let simple = code.ends_with(';') || (code.starts_with("if (") && code.ends_with('{'));
    // Marks are looked for outside texts, which may hold anything.
    let mut outside = String::new();
    for (i, part) in code.split('"').enumerate() {
        outside.push_str(&match i % 2 {
            0 => part.to_string(),
            _ => "_".repeat(part.len() + 2),
        });
    }
    let outside = match code.matches('"').count() % 2 {
        0 => outside,
        _ => return None,
    };
    let either = [" && ", " || ", " ? "]
        .iter()
        .any(|way| outside.contains(way));
    if !simple || either || !outside.contains(MARK) {
        return None;
    }
    let (mut ahead, mut reads, mut from) = (String::new(), String::new(), 0);
    let mut count = 0;
    while let Some(found) = outside[from..].find(MARK) {
        let start = from + found;
        let joined = outside[..start].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
        let inner = &outside[start + MARK.len()..];
        let end = close_of(inner)?;
        let worked = code[start + MARK.len()..start + MARK.len() + end].replace(MARK, "(");
        if joined || worked.contains("checked(") || worked.contains('"') {
            return None;
        }
        let name = format!("u{at}_{count}");
        count += 1;
        ahead.push_str(&format!(
            "{indent}uint256 {name};\n{indent}unchecked {{ {name} = {worked}; }}\n"
        ));
        reads.push_str(&code[from..start]);
        reads.push_str(&name);
        from = start + MARK.len() + end + 1;
    }
    reads.push_str(&code[from..]);
    Some(format!("{ahead}{indent}{reads}"))
}

/* Arithmetic that must not be tested, in a line that cannot be given a line before it:
a test with `&&`, `||` or `?`, where a part may never be reached, or the test of a loop,
which is worked out again on every pass. Each step is a call to a function that does the
one step untested, and what it is handed is worked out the usual way. */
fn wrapping_calls(line: &str) -> String {
    const MARK: &str = "unchecked(";
    let (mut out, mut rest) = (String::new(), line);
    while let Some(at) = rest.find(MARK) {
        let inner = &rest[at + MARK.len()..];
        let quoted = rest[..at].matches('"').count() % 2 == 1;
        let joined = rest[..at].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
        let Some(end) = close_of(inner).filter(|_| !quoted && !joined) else {
            out.push_str(&rest[..at + MARK.len()]);
            rest = inner;
            continue;
        };
        out.push_str(&rest[..at]);
        out.push_str(&wrapping(&inner[..end]));
        rest = &inner[end + 1..];
    }
    out.push_str(rest);
    out
}

type Helper<'a> = (&'a str, &'a str);

fn last_top_level_sign<'a>(text: &str, helpers: &[Helper<'a>]) -> Option<(usize, Helper<'a>)> {
    let (mut depth, mut quoted, mut found) = (0usize, false, None);
    for (i, ch) in text.char_indices() {
        match ch {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth == 0 && !quoted {
            let here = helpers.iter().find(|(sign, _)| text[i..].starts_with(sign));
            found = here.map(|helper| (i, *helper)).or(found);
        }
    }
    found
}

fn wrapping(text: &str) -> String {
    const POWER: Helper = (" ** ", "_wrapping_exp");
    let text = text.trim();
    let whole = |open: &str| {
        let inner = text.strip_prefix(open)?;
        (close_of(inner) == Some(inner.len().checked_sub(1)?)).then(|| &inner[..inner.len() - 1])
    };
    let steps: [&[Helper]; 2] = [
        &[(" + ", "_wrapping_add"), (" - ", "_wrapping_sub")],
        &[(" * ", "_wrapping_mul"), (" / ", "_div"), (" % ", "_mod")],
    ];
    for helpers in steps {
        if let Some((at, (sign, name))) = last_top_level_sign(text, helpers) {
            let (left, right) = (&text[..at], &text[at + sign.len()..]);
            return format!("{name}({}, {})", wrapping(left), wrapping(right));
        }
    }
    // A power of a power is worked out from the right, so the first sign splits it.
    let outside = |at: &usize| {
        let upto = &text[..at + POWER.0.len()];
        last_top_level_sign(upto, &[POWER]).is_some_and(|(found, _)| found == *at)
    };
    let mut powers = text.match_indices(POWER.0).map(|(at, _)| at);
    if let Some(at) = powers.find(outside) {
        let (base, exponent) = (&text[..at], &text[at + POWER.0.len()..]);
        let (base, exponent) = (wrapping(base), wrapping(exponent));
        return format!("{}({base}, {exponent})", POWER.1);
    }
    if let Some(inner) = whole("unchecked(").or_else(|| whole("(")) {
        return wrapping(inner);
    }
    // A step that is neither may still hold one further in, under a shift or a call.
    match whole("checked(") {
        Some(inner) => format!("({})", wrapping_calls(inner)),
        None => wrapping_calls(text),
    }
}

fn unchecked_statement(line: &str) -> String {
    const MARK: &str = "unchecked(";
    let code = line.trim_start();
    if !code.contains(MARK) || !code.ends_with(';') || code.contains('"') {
        return line.to_string();
    }
    let (mut bare, mut outside, mut rest) = (String::new(), String::new(), code);
    while let Some(at) = rest.find(MARK) {
        let inner = &rest[at + MARK.len()..];
        let Some(end) = close_of(inner) else {
            return line.to_string();
        };
        outside.push_str(&rest[..at]);
        bare.push_str(&format!(
            "{}({})",
            &rest[..at],
            inner[..end].replace(MARK, "(")
        ));
        rest = &inner[end + 1..];
    }
    outside.push_str(rest);
    bare.push_str(rest);
    if past_addresses(&outside).contains(['+', '-', '*', '/', '%']) || bare.contains("checked(") {
        return line.to_string();
    }
    let indent = &line[..line.len() - code.len()];
    let declared = bare.split_once(" = ").and_then(|(left, value)| {
        let (ty, name) = left.split_once(' ')?;
        (elementary(ty) && identifier(name)).then_some((ty, name, value))
    });
    match declared {
        Some((ty, name, value)) => {
            format!("{indent}{ty} {name};\n{indent}unchecked {{ {name} = {value} }}")
        }
        None => format!("{indent}unchecked {{ {bare} }}"),
    }
}

/* A value a helper gave back can be a flag where this function returns a number, or a
number where it returns a flag. The types were worked out one function at a time. */
fn returned_as_declared(returns: &[String], declared: &str, text: &str) -> String {
    let [wanted] = returns else {
        return text.to_string();
    };
    let is = |ty: &str, name: &str| declared.contains(&format!("        {ty} {name};\n"));
    let fixed = text.lines().map(|line| {
        let code = line.trim_start();
        let indent = &line[..line.len() - code.len()];
        let value = code
            .strip_prefix("return ")
            .and_then(|c| c.strip_suffix(';'));
        // What the code returns from memory is held at an address, a number to the text.
        let held = value.filter(|v| is("uint256", v));
        match (value, wanted.as_str(), held) {
            (_, "uint256[]", Some(at)) => return format!("{indent}return _words({at});"),
            (_, "bytes", Some(at)) => return format!("{indent}return _bytes({at});"),
            (_, "string", Some(at)) => return format!("{indent}return string(_bytes({at}));"),
            _ => {}
        }
        match value {
            Some(v) if wanted.starts_with("uint") && is("bool", v) => {
                format!("{indent}return {v} ? 1 : 0;")
            }
            Some(v) if wanted == "bool" && is("uint256", v) => format!("{indent}return {v} != 0;"),
            _ => line.to_string(),
        }
    });
    fixed.collect::<Vec<_>>().join("\n")
}

// What a helper gives back has the type the helper declares for it.
fn result_type(c: &Contract, text: &str, name: &str) -> Option<String> {
    let (_, position) = name.rsplit_once('_')?;
    let given = text.lines().find_map(|l| {
        let (targets, value) = l.trim_start().split_once(" = ")?;
        let mut own = targets.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        own.any(|t| t == name).then_some(value)
    })?;
    let callee = given.split('(').next()?;
    let called = |f: &&Function| f.kind == FnKind::Internal && f.name == callee;
    let helper = c.functions.iter().find(called)?;
    let ty = helper.returns.get(position.parse::<usize>().ok()?)?;
    written(ty, "memory").filter(|_| helper.returns.len() == helper.n_rets)
}

fn declarations(c: &Contract, f: &Function, text: &str) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let words: BTreeSet<&str> = text.split(|c: char| !word(c)).collect();
    let numbered = |w: &str, prefix: &str| {
        let rest = w.strip_prefix(prefix);
        rest.is_some_and(|r| !r.is_empty() && r.chars().all(|c| c.is_ascii_digit() || c == '_'))
    };
    let mut out = String::new();
    for (name, ty) in f
        .locals
        .iter()
        .filter(|(name, _)| words.contains(name.as_str()))
    {
        out.push_str(&format!("        {ty} {name};\n"));
    }
    for (prefix, ty) in [("success_", "bool"), ("returned_", "bytes memory")] {
        for name in words.iter().filter(|w| numbered(w, prefix)) {
            out.push_str(&format!("        {ty} {name};\n"));
        }
    }
    // A block is a variable only where a line gives it its place. Any other use of one
    // is memory this text does not account for, and has to fail to build.
    for name in words.iter().filter(|w| numbered(w, "ptr")) {
        let given = [format!("{name} = "), format!("assembly {{ {name} := ")];
        let gives = |l: &str| given.iter().any(|g| l.trim_start().starts_with(g));
        if text.lines().any(gives) {
            out.push_str(&format!("        uint256 {name};\n"));
        }
    }
    let amounts = ["deployed_", "withdrawn_"];
    let amount = |w: &str| amounts.iter().any(|prefix| numbered(w, prefix));
    for name in words.iter().filter(|w| amount(w)) {
        out.push_str(&format!("        uint256 {name};\n"));
    }
    // A word the function kept in memory for itself is a local value, and a run of them
    // a struct in memory.
    for name in words
        .iter()
        .filter(|w| numbered(w, "s") && w.ends_with("_0"))
    {
        out.push_str(&format!("        uint256 {name};\n"));
    }
    for name in words
        .iter()
        .filter(|w| numbered(w, "s") && !w.contains('_'))
    {
        let field = format!("{name}.w");
        let fields = text.match_indices(&field).filter_map(|(at, held)| {
            let apart = !text[..at].ends_with(word);
            let digits = text[at + held.len()..].split(|c: char| !c.is_ascii_digit());
            digits
                .take(1)
                .find_map(|d| d.parse::<u64>().ok())
                .filter(|_| apart)
        });
        if let Some(last) = fields.max() {
            out.push_str(&format!("        Words{} memory {name};\n", last + 1));
        }
    }
    for name in words.iter().filter(|w| numbered(w, "ret_")) {
        let ty = result_type(c, text, name).unwrap_or_else(|| "uint256".to_string());
        out.push_str(&format!("        {ty} {name};\n"));
    }
    // Vyper framed locals (`loc_<hex>`) are declared as Solidity locals only when the
    // body does not also read raw memory addresses that could alias them.
    let raw_mem = [
        "_return(", "_revert(", "_memory(", "_range(", "_keccak(", "mem[", "_copy",
    ]
    .iter()
    .any(|m| text.contains(m));
    if !raw_mem {
        let hex_loc = |w: &str| {
            w.strip_prefix("loc_")
                .is_some_and(|r| !r.is_empty() && r.chars().all(|c| c.is_ascii_hexdigit()))
        };
        for name in words
            .iter()
            .filter(|w| hex_loc(w) && !f.locals.iter().any(|(l, _)| l == *w))
        {
            let assign = format!("{name} = ");
            let given = text
                .lines()
                .find_map(|l| l.trim_start().strip_prefix(&assign)?.strip_suffix(';'));
            let Some(rhs) = given else {
                continue;
            };
            let ty = f
                .params
                .iter()
                .find(|p| p.name == rhs && elementary(&p.ty))
                .map_or("uint256", |p| p.ty.as_str());
            out.push_str(&format!("        {ty} {name};\n"));
        }
    }
    out
}

// The helpers the functions written out reach. A helper only a function in its exact
// form calls is text nothing runs, and the check would never try it.
fn helpers(c: &Contract, plain: &BTreeSet<usize>, mut work: Vec<usize>) -> BTreeSet<usize> {
    let at = |pc: usize| {
        c.functions
            .iter()
            .position(|f| f.pc == pc && f.kind == FnKind::Internal)
    };
    let mut found = BTreeSet::new();
    while let Some(i) = work.pop() {
        for callee in c.functions[i].calls.iter().filter_map(|pc| at(*pc)) {
            if plain.contains(&callee) && found.insert(callee) {
                work.push(callee);
            }
        }
    }
    found
}

/* What plain Solidity has no word for, written once and called by name: a string taken
as the place it lies at and back, a word of the data a call gave back, and how much it
gave. */
const HELPERS: [(&str, &str); 47] = [
    (
        "_byte(",
        "    function _byte(uint256 at, uint256 word) private pure returns (uint256 found) {
        assembly {
            found := byte(at, word)
        }
    }

",
    ),
    (
        "_keccak(",
        "    function _keccak(uint256 at, uint256 size) private pure returns (bytes32 hash) {
        assembly {
            hash := keccak256(at, size)
        }
    }

",
    ),
    (
        "_create(",
        "    function _create(uint256 sent, uint256 at, uint256 size) private \
         returns (uint256 made) {
        assembly {
            made := create(sent, at, size)
        }
    }

",
    ),
    (
        "_create2(",
        "    function _create2(uint256 sent, uint256 at, uint256 size, uint256 salt) \
         private returns (uint256 made) {
        assembly {
            made := create2(sent, at, size, salt)
        }
    }

",
    ),
    (
        "_returned(",
        "    function _returned(bytes memory data, uint256 size) private pure {
        assembly {
            return(add(data, 32), size)
        }
    }

",
    ),
    (
        "_wrapping_add(",
        "    function _wrapping_add(uint256 a, uint256 b) private pure returns (uint256 c) {
        unchecked {
            c = a + b;
        }
    }

",
    ),
    (
        "_wrapping_sub(",
        "    function _wrapping_sub(uint256 a, uint256 b) private pure returns (uint256 c) {
        unchecked {
            c = a - b;
        }
    }

",
    ),
    (
        "_wrapping_mul(",
        "    function _wrapping_mul(uint256 a, uint256 b) private pure returns (uint256 c) {
        unchecked {
            c = a * b;
        }
    }

",
    ),
    (
        "_wrapping_exp(",
        "    function _wrapping_exp(uint256 a, uint256 b) private pure returns (uint256 c) {
        unchecked {
            c = a ** b;
        }
    }

",
    ),
    (
        "_log0(",
        "    function _log0(uint256 at, uint256 size) private {
        assembly {
            log0(at, size)
        }
    }

",
    ),
    (
        "_log1(",
        "    function _log1(uint256 at, uint256 size, uint256 first) private {
        assembly {
            log1(at, size, first)
        }
    }

",
    ),
    (
        "_log2(",
        "    function _log2(uint256 at, uint256 size, uint256 first, uint256 second) private {
        assembly {
            log2(at, size, first, second)
        }
    }

",
    ),
    (
        "_log3(",
        "    function _log3(uint256 at, uint256 size, uint256 first, uint256 second, \
         uint256 third) private {
        assembly {
            log3(at, size, first, second, third)
        }
    }

",
    ),
    (
        "_log4(",
        "    function _log4(uint256 at, uint256 size, uint256 first, uint256 second, \
         uint256 third, uint256 fourth) private {
        assembly {
            log4(at, size, first, second, third, fourth)
        }
    }

",
    ),
    (
        "_div(",
        "    function _div(uint256 a, uint256 b) private pure returns (uint256 c) {
        assembly {
            c := div(a, b)
        }
    }

",
    ),
    (
        "_mod(",
        "    function _mod(uint256 a, uint256 b) private pure returns (uint256 c) {
        assembly {
            c := mod(a, b)
        }
    }

",
    ),
    (
        "_sdiv(",
        "    function _sdiv(uint256 a, uint256 b) private pure returns (uint256 c) {
        assembly {
            c := sdiv(a, b)
        }
    }

",
    ),
    (
        "_smod(",
        "    function _smod(uint256 a, uint256 b) private pure returns (uint256 c) {
        assembly {
            c := smod(a, b)
        }
    }

",
    ),
    (
        "_sload(",
        "    function _sload(uint256 slot) private view returns (uint256 word) {
        assembly {
            word := sload(slot)
        }
    }

",
    ),
    (
        "_sstore(",
        "    function _sstore(uint256 slot, uint256 word) private {
        assembly {
            sstore(slot, word)
        }
    }

",
    ),
    (
        "_tload(",
        "    function _tload(uint256 slot) private view returns (uint256 word) {
        assembly {
            word := tload(slot)
        }
    }

",
    ),
    (
        "_tstore(",
        "    function _tstore(uint256 slot, uint256 word) private {
        assembly {
            tstore(slot, word)
        }
    }

",
    ),
    (
        "_item(",
        "    function _item(uint256[] storage list, uint256 at) private view \
         returns (uint256 value) {
        assembly {
            mstore(0, list.slot)
            value := sload(add(keccak256(0, 32), at))
        }
    }

    function _item(address[] storage list, uint256 at) private view returns (address value) {
        assembly {
            mstore(0, list.slot)
            value := and(sload(add(keccak256(0, 32), at)), \
         0xffffffffffffffffffffffffffffffffffffffff)
        }
    }

",
    ),
    (
        "_put(",
        "    function _put(uint256[] storage list, uint256 at, uint256 value) private {
        assembly {
            mstore(0, list.slot)
            sstore(add(keccak256(0, 32), at), value)
        }
    }

    function _put(address[] storage list, uint256 at, address value) private {
        assembly {
            mstore(0, list.slot)
            sstore(add(keccak256(0, 32), at), value)
        }
    }

",
    ),
    (
        "_free(",
        "    function _free() private pure returns (uint256 at) {
        assembly {
            at := mload(0x40)
        }
    }

",
    ),
    (
        "_take(",
        "    function _take(uint256 end) private pure {
        assembly {
            if gt(end, mload(0x40)) {
                mstore(0x40, end)
            }
        }
    }

",
    ),
    (
        "_store(",
        "    function _store(uint256 at, uint256 word) private pure {
        assembly {
            mstore(at, word)
        }
    }

",
    ),
    (
        "_store8(",
        "    function _store8(uint256 at, uint256 word) private pure {
        assembly {
            mstore8(at, word)
        }
    }

",
    ),
    (
        "_copy_calldata(",
        "    function _copy_calldata(uint256 to, uint256 from, uint256 size) private pure {
        assembly {
            calldatacopy(to, from, size)
        }
    }

",
    ),
    (
        "_copy_returned(",
        "    function _copy_returned(uint256 to, uint256 from, uint256 size) private pure {
        assembly {
            returndatacopy(to, from, size)
        }
    }

",
    ),
    (
        "_copy(",
        "    function _copy(uint256 to, uint256 from, uint256 size) private pure {
        assembly {
            let i := 0
            for { } lt(add(i, 31), size) { i := add(i, 32) } {
                mstore(add(to, i), mload(add(from, i)))
            }
            if lt(i, size) {
                let kept := shr(mul(8, sub(size, i)), not(0))
                let last := and(mload(add(from, i)), not(kept))
                mstore(add(to, i), or(last, and(mload(add(to, i)), kept)))
            }
        }
    }

",
    ),
    (
        "_memory(",
        "    function _memory(uint256 at) private pure returns (uint256 word) {
        assembly {
            word := mload(at)
        }
    }

",
    ),
    (
        "_place(",
        "    function _place(bytes memory data) private pure returns (uint256 at) {
        assembly {
            at := data
        }
    }

",
    ),
    (
        "_words(",
        "    function _words(uint256 at) private pure returns (uint256[] memory held) {
        assembly {
            held := at
        }
    }

",
    ),
    (
        "_bytes(",
        "    function _bytes(uint256 at) private pure returns (bytes memory data) {
        assembly {
            data := at
        }
    }

",
    ),
    (
        "_range(",
        "    function _range(uint256 at, uint256 size) private pure returns (bytes memory data) {
        data = new bytes(size);
        assembly {
            for { let i := 0 } lt(i, size) { i := add(i, 32) } {
                mstore(add(add(data, 32), i), mload(add(at, i)))
            }
        }
    }

",
    ),
    (
        "_return(",
        "    function _return(uint256 at, uint256 size) private pure {
        assembly {
            return(at, size)
        }
    }

",
    ),
    (
        "_revert(",
        "    function _revert(uint256 at, uint256 size) private pure {
        assembly {
            revert(at, size)
        }
    }

",
    ),
    (
        "_calldata(",
        "    function _calldata(uint256 at) private pure returns (uint256 word) {
        assembly {
            word := calldataload(at)
        }
    }

",
    ),
    (
        "_panic(",
        "    function _panic(uint256 code) private pure {
        assembly {
            mstore(0, 0x4e487b7100000000000000000000000000000000000000000000000000000000)
            mstore(4, code)
            revert(0, 36)
        }
    }

",
    ),
    (
        "_fail(",
        "    function _fail(bytes memory data) private pure {
        assembly {
            revert(add(data, 32), mload(data))
        }
    }

",
    ),
    (
        "_pointer(",
        "    function _pointer(string memory text) private pure returns (uint256 at) {
        assembly {
            at := text
        }
    }

",
    ),
    (
        "_string(",
        "    function _string(uint256 at) private pure returns (string memory text) {
        assembly {
            text := at
        }
    }

",
    ),
    (
        "_word(",
        "    function _word(bytes memory data, uint256 at) private pure returns (uint256 word) {
        assembly {
            word := mload(add(add(data, 32), at))
            let missing := sub(add(at, 32), mload(data))
            if slt(0, missing) {
                word := mul(lt(missing, 32), and(word, not(sub(shl(mul(8, missing), 1), 1))))
            }
        }
    }

",
    ),
    (
        "_returndatasize(",
        "    function _returndatasize() private pure returns (uint256 size) {
        assembly {
            size := returndatasize()
        }
    }

",
    ),
    (
        "_returned_word(",
        "    function _returned_word(uint256 at) private pure returns (uint256 word) {
        assembly {
            returndatacopy(0, at, 32)
            word := mload(0)
        }
    }

",
    ),
    (
        "_returned_selector(",
        "    function _returned_selector() private pure returns (uint256 selector) {
        assembly {
            returndatacopy(0, 0, 4)
            selector := shr(224, mload(0))
        }
    }

",
    ),
];

pub struct Draft {
    pub text: String,
    spans: Vec<(usize, usize, usize)>,
}

/* The tuples the arguments of the contract's functions are made of, each after the ones
it is made of. A file has no type for a tuple but a struct it declares, so each tuple
gets one, named by its place in this list. */
fn tuples(c: &Contract) -> Vec<String> {
    let outward = c.functions.iter().filter(|f| f.kind == FnKind::External);
    let types = outward.flat_map(|f| &f.params).map(|p| p.ty.as_str());
    tuples_in(types)
}

// A type that starts with a tuple, as the tuple and what follows it: the marks of a list.
fn tuple_of(ty: &str) -> Option<(&str, &str)> {
    let inner = ty.strip_prefix('(')?;
    let closed = "(".len() + close_of(inner)? + ")".len();
    Some(ty.split_at(closed))
}

fn tuple_name(at: usize) -> String {
    format!("Tuple{}", at + 1)
}

fn tuples_in<'a>(types: impl Iterator<Item = &'a str>) -> Vec<String> {
    fn within(ty: &str, found: &mut Vec<String>) {
        let Some((tuple, _)) = tuple_of(ty) else {
            return;
        };
        for part in abi::split_top(&tuple[1..tuple.len() - 1]) {
            within(part, found);
        }
        if !found.iter().any(|known| known == tuple) {
            found.push(tuple.to_string());
        }
    }
    let mut found = Vec::new();
    for ty in types {
        within(ty, &mut found);
    }
    found
}

fn struct_typed(ty: &str, tuples: &[String]) -> Option<String> {
    let Some((tuple, lists)) = tuple_of(ty) else {
        return Some(ty.to_string());
    };
    let at = tuples.iter().position(|known| known == tuple)?;
    Some(format!("{}{lists}", tuple_name(at)))
}

/* An argument that is a tuple is given the struct declared for the tuple. The body
reads the argument from the call data as the code does, so nothing in it depends on the
names of the fields. */
fn drafted_header(f: &Function, tuples: &[String]) -> String {
    let mut head = crate::decompile::fmt_function_header(f);
    for p in f.params.iter().filter(|p| p.ty.starts_with('(')) {
        if let Some(named) = struct_typed(&p.ty, tuples) {
            let (as_tuple, as_struct) = (format!("{} calldata", p.ty), format!("{named} calldata"));
            head = head.replace(&as_tuple, &as_struct);
        }
    }
    head
}

// A struct is declared only where the text names it, or names one made of it.
fn tuples_declared(tuples: &[String], text: &str) -> String {
    let fields = |tuple: &str| -> Vec<String> {
        let inner = &tuple[1..tuple.len() - 1];
        let parts = abi::split_top(inner).into_iter();
        parts
            .filter_map(|part| struct_typed(part, tuples))
            .collect()
    };
    let mut needed: Vec<bool> = (0..tuples.len())
        .map(|at| mentions(text, &tuple_name(at)))
        .collect();
    // A tuple comes after the ones it is made of, so one pass from the last finds them.
    for at in (0..tuples.len()).rev() {
        let made_of = fields(&tuples[at]);
        for inner in 0..at {
            let part = made_of.iter().any(|f| mentions(f, &tuple_name(inner)));
            needed[inner] |= needed[at] && part;
        }
    }
    let mut out = String::new();
    for at in (0..tuples.len()).filter(|at| needed[*at]) {
        let listed = fields(&tuples[at]).into_iter().enumerate();
        let listed: String = listed.map(|(k, ty)| format!(" {ty} f{k};")).collect();
        out.push_str(&format!("    struct {} {{{listed} }}\n", tuple_name(at)));
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

// A struct of plain words, for each length of one a function keeps in memory.
fn structs_declared(text: &str) -> String {
    let named = text.match_indices("Words").filter_map(|(at, held)| {
        let rest = &text[at + held.len()..];
        let digits = rest.split(|c: char| !c.is_ascii_digit()).next()?;
        let words = digits.parse::<u64>().ok()?;
        rest[digits.len()..]
            .starts_with(" memory ")
            .then_some(words)
    });
    let lengths: BTreeSet<u64> = named.collect();
    let mut out = String::new();
    for words in lengths {
        let fields: String = (0..words).map(|i| format!(" uint256 w{i};")).collect();
        out.push_str(&format!("    struct Words{words} {{{fields} }}\n"));
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

// An error the text fails with by name is one the printer knew by its whole signature.
fn errors_declared(text: &str) -> String {
    let mut found = BTreeSet::new();
    for (at, _) in text.match_indices("revert ") {
        let rest = &text[at + "revert ".len()..];
        let Some((name, given)) = rest.split_once('(') else {
            continue;
        };
        let values = close_of(given).map(|end| abi::split_top(&given[..end]).len());
        let known = values.and_then(|n| crate::sigs::error_named(name, n));
        found.extend(known.filter(|_| identifier(name)));
    }
    let mut out: String = found.iter().map(|e| format!("    error {e};\n")).collect();
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

// The test a function opens with that only lets one caller in: where its header ends,
// where the test starts, and the test.
fn caller_test(function: &str) -> Option<(usize, usize, &str)> {
    let mut lines = function.split_inclusive('\n');
    let mut at = 0;
    let head = lines.find(|l| {
        at += l.len();
        l.starts_with("    function ")
    })?;
    let opened = at - head.len() + head.strip_suffix(" {\n")?.len();
    let first = lines.find(|l| {
        at += l.len();
        l.trim() != "unchecked {"
    })?;
    let test = first.trim().strip_prefix("require(msg.sender == ")?;
    test.ends_with(");")
        .then_some((opened, at - first.len(), first))
}

fn modifier_name(test: &str) -> Option<String> {
    let allowed = test.trim().strip_prefix("require(msg.sender == ")?;
    let allowed = allowed.split([',', ')']).next()?;
    let name = allowed.trim_start_matches('_');
    match (allowed, name.chars().next()) {
        ("address(this", _) => Some("onlySelf".to_string()),
        (_, Some(first)) if name.chars().all(|c| c.is_ascii_alphanumeric()) => {
            Some(format!("only{}{}", first.to_ascii_uppercase(), &name[1..]))
        }
        _ => None,
    }
}

// A header with one more modifier, which goes after the ones it has and before what
// the function returns.
fn guarded_by(head: &str, name: &str) -> String {
    let (before, after) = match head.rfind(" returns (") {
        Some(returns) => head.split_at(returns),
        None => (head, ""),
    };
    format!("{before} {name}{after}")
}

fn functions_rewritten(
    out: &mut String,
    spans: &mut [(usize, usize, usize)],
    rewritten: impl Fn(&str) -> Option<String>,
) {
    let mut rebuilt = String::new();
    let mut copied = 0;
    for span in spans.iter_mut() {
        rebuilt.push_str(&out[copied..span.0]);
        let function = &out[span.0..span.1];
        let start = rebuilt.len();
        match rewritten(function) {
            Some(text) => rebuilt.push_str(&text),
            None => rebuilt.push_str(function),
        }
        copied = span.1;
        *span = (start, rebuilt.len(), span.2);
    }
    rebuilt.push_str(&out[copied..]);
    *out = rebuilt;
}

struct Lock {
    test: String,
    set: String,
    reset: String,
    head_end: usize,
    body: String,
}

/* A function that tests a lock, sets it, and sets it back before every way out that
returns is one an author wrote under a modifier. The lines of the lock go, and what is
left is the body. A way out that fails needs no setting back, as failing undoes the lock.
A value handed back is worked out before the modifier sets the lock back, so it has to be
one that working out cannot change. */
fn locked(function: &str) -> Option<Lock> {
    let head_end = function
        .find(" {\n")
        .filter(|_| function.starts_with("    function "))?;
    let all: Vec<&str> = function[head_end + 3..]
        .strip_suffix("    }\n\n")?
        .lines()
        .collect();
    let wrapped =
        all.first().is_some_and(|l| l.trim() == "unchecked {") && all.last() == Some(&"        }");
    let lines = match wrapped {
        true => &all[1..all.len() - 1],
        false => &all[..],
    };
    let local = |l: &&str| {
        let named = l.trim().strip_suffix(';').and_then(|l| l.rsplit_once(' '));
        named.is_some_and(|(ty, name)| elementary(ty) && identifier(name))
    };
    let value = |v: &str| !v.is_empty() && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    let first = lines.iter().position(|l| !local(l))?;
    let (test, set) = (lines.get(first)?.trim(), lines.get(first + 1)?.trim());
    let (lock, _) = set
        .strip_suffix(';')?
        .split_once(" = ")
        .filter(|(l, v)| identifier(l) && value(v))?;
    let tested = test.strip_prefix("require(")?.strip_suffix(");")?;
    let tested = tested.split(", \"").next()?.trim_start_matches('!');
    let against = tested.strip_prefix(lock)?;
    let plain = against.is_empty()
        || [" == ", " != "]
            .iter()
            .any(|sign| against.strip_prefix(sign).is_some_and(value));
    let rest = &lines[first + 2..];
    let reset = rest.iter().map(|l| l.trim()).find(|l| {
        l.strip_prefix(lock)
            .and_then(|v| v.strip_prefix(" = "))
            .is_some()
    })?;
    let leaves = |code: &str| {
        let ways = ["revert", "_return(", "_revert(", "_fail(", "_panic("];
        code == HANDED_ON || ways.iter().any(|w| code.starts_with(w))
    };
    // The lines that set the lock back as the last thing before the function ends.
    fn last_of(lines: &[&str], reset: &str, leaves: &dyn Fn(&str) -> bool) -> Option<Vec<usize>> {
        let last = lines.len().checked_sub(1)?;
        let code = lines[last].trim();
        if code == reset {
            return Some(vec![last]);
        }
        if code.starts_with("return") || leaves(code) {
            return Some(Vec::new());
        }
        let depth = depth_of(lines[last]);
        let level = |i: &usize| depth_of(lines[*i]) <= depth;
        let other = (0..last)
            .rev()
            .find(level)
            .filter(|i| lines[*i].trim() == "} else {")?;
        let opened = (0..other)
            .rev()
            .find(level)
            .filter(|i| lines[*i].trim().starts_with("if ("))?;
        let then = last_of(&lines[opened + 1..other], reset, leaves)?;
        let otherwise = last_of(&lines[other + 1..last], reset, leaves)?;
        let then = then.into_iter().map(|i| i + opened + 1);
        Some(
            then.chain(otherwise.into_iter().map(|i| i + other + 1))
                .collect(),
        )
    }
    let mut gone = last_of(rest, reset, &leaves).filter(|_| plain)?;
    for (at, line) in rest.iter().enumerate() {
        let Some(value) = line.trim().strip_prefix("return") else {
            continue;
        };
        // A cast is worked out the same whenever it is, where a call may not be.
        let cast = |(at, _): (usize, &str)| {
            let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
            let named = &value[value[..at].rfind(word).map_or(0, |i| i + 1)..at];
            named.is_empty() || elementary(named)
        };
        let plain = |c: char| c.is_ascii_alphanumeric() || " _,;()".contains(c);
        let fixed = value.chars().all(plain) && value.match_indices('(').all(cast);
        let before = at
            .checked_sub(1)
            .filter(|i| rest[*i].trim() == reset && depth_of(rest[*i]) == depth_of(line));
        gone.push(before.filter(|_| fixed)?);
    }
    let all_rest = rest.iter().enumerate();
    let kept: Vec<&str> = all_rest
        .filter(|(at, _)| !gone.contains(at))
        .map(|(_, l)| *l)
        .collect();
    if kept.iter().any(|l| mentions(l, lock)) {
        return None;
    }
    let open = all.iter().take(usize::from(wrapped));
    let close = all.iter().rev().take(usize::from(wrapped));
    let body = open.chain(&lines[..first]).chain(&kept).chain(close);
    Some(Lock {
        test: test.to_string(),
        set: set.to_string(),
        reset: reset.to_string(),
        head_end,
        body: body.map(|l| format!("{l}\n")).collect(),
    })
}

fn with_locks(out: &mut String, spans: &mut [(usize, usize, usize)]) -> String {
    let key = |lock: &Lock| {
        format!(
            "{}\n        {}\n        _;\n        {}",
            lock.test, lock.set, lock.reset
        )
    };
    let mut uses: BTreeMap<String, usize> = BTreeMap::new();
    for (start, end, _) in spans.iter() {
        if let Some(lock) = locked(&out[*start..*end]) {
            *uses.entry(key(&lock)).or_default() += 1;
        }
    }
    let mut several: Vec<(&String, &usize)> = uses.iter().filter(|(_, n)| **n > 1).collect();
    several.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
    let numbered = |i: usize| match i {
        0 => "nonReentrant".to_string(),
        i => format!("nonReentrant{}", i + 1),
    };
    let named: Vec<(String, String)> = several
        .iter()
        .enumerate()
        .map(|(i, (lines, _))| (numbered(i), lines.to_string()))
        .filter(|(name, _)| !mentions(out, name))
        .collect();
    let guarded = |function: &str| {
        let lock = locked(function)?;
        let (name, _) = named.iter().find(|(_, lines)| *lines == key(&lock))?;
        let head = guarded_by(&function[..lock.head_end], name);
        Some(format!("{head} {{\n{}    }}\n\n", lock.body))
    };
    functions_rewritten(out, spans, guarded);
    let declared = |(name, lines): &(String, String)| {
        format!("    modifier {name}() {{\n        {lines}\n    }}\n\n")
    };
    named.iter().map(declared).collect()
}

/* A test of the caller that several functions open with is what an author writes once
as a modifier. The test runs first either way, after the arguments are read. */
fn with_modifiers(out: &mut String, spans: &mut [(usize, usize, usize)]) -> String {
    let mut uses: BTreeMap<String, usize> = BTreeMap::new();
    for (start, end, _) in spans.iter() {
        if let Some((_, _, test)) = caller_test(&out[*start..*end]) {
            *uses.entry(test.trim().to_string()).or_default() += 1;
        }
    }
    let mut named: BTreeMap<String, String> = BTreeMap::new();
    for (test, count) in &uses {
        let Some(name) = modifier_name(test).filter(|n| *count > 1 && !mentions(out, n)) else {
            continue;
        };
        let more_used = |(other, n): (&String, &usize)| {
            n > count && modifier_name(other).as_ref() == Some(&name)
        };
        if !uses.iter().any(more_used) {
            named.entry(name).or_insert_with(|| test.clone());
        }
    }
    let of_test = |test: &str| {
        named
            .iter()
            .find(|(_, t)| *t == test.trim())
            .map(|(n, _)| n)
    };
    let guarded = |function: &str| {
        let (opened, at, test) = caller_test(function)?;
        let head = guarded_by(&function[..opened], of_test(test)?);
        Some(format!(
            "{head}{}{}",
            &function[opened..at],
            &function[at + test.len()..]
        ))
    };
    functions_rewritten(out, spans, guarded);
    let declared = |(name, test): (&String, &String)| {
        format!("    modifier {name}() {{\n        {test}\n        _;\n    }}\n\n")
    };
    named.iter().map(declared).collect()
}

struct Header<'a> {
    before: &'a str,
    name: &'a str,
    params: Vec<(&'a str, &'a str)>,
    words: Vec<&'a str>,
    returns: &'a str,
    body: &'a str,
}

// A function of the file taken apart: what stands before it, its header and its lines.
fn header_of(function: &str) -> Option<Header<'_>> {
    let at = match function.starts_with("    function ") {
        true => 0,
        false => function.find("\n    function ")? + 1,
    };
    let (head, rest) = function[at..].split_once(" {\n")?;
    let (name, listed) = head.strip_prefix("    function ")?.split_once('(')?;
    let close = close_of(listed)?;
    let params: Option<Vec<(&str, &str)>> = match listed[..close].trim().is_empty() {
        true => Some(Vec::new()),
        false => abi::split_top(&listed[..close])
            .into_iter()
            .map(|p| p.trim().rsplit_once(' '))
            .collect(),
    };
    let after = &listed[close + 1..];
    let (words, returns) = match after.find(" returns (") {
        Some(given) => after.split_at(given),
        None => (after, ""),
    };
    Some(Header {
        before: &function[..at],
        name,
        params: params?,
        words: words.split_whitespace().collect(),
        returns,
        body: rest.strip_suffix("    }\n\n")?,
    })
}

/* A compiler puts the body of a function in a place of its own and has the function jump
there, so the body comes out as a helper only that function calls. An author wrote the
body in the function, and so does this: the helper's lines go where the call was, under
the names the function gives its arguments. */
fn wrapper_filled(function: &str, helper: &str) -> Option<(String, String)> {
    let (outer, inner) = (header_of(function)?, header_of(helper)?);
    let stated = |l: &&str| !matches!(l.trim(), "unchecked {" | "}");
    let local = |l: &str| {
        let named = l.trim().strip_suffix(';').and_then(|l| l.rsplit_once(' '));
        named.is_some_and(|(ty, name)| elementary(ty) && identifier(name))
    };
    let lines: Vec<&str> = outer
        .body
        .lines()
        .filter(stated)
        .filter(|l| !local(l))
        .collect();
    let leaves_early = inner.body.lines().any(|l| l.trim() == "return;");
    let (call, after) = match lines[..] {
        [only] if outer.returns.is_empty() && inner.returns.is_empty() => (only.trim(), ""),
        [given, back] if outer.returns == inner.returns => {
            let (result, call) = given.trim().split_once(" = ")?;
            let handed = back.trim() == format!("return {result};") && identifier(result);
            (handed.then_some(call)?, "")
        }
        // What the function does after the call it does after the helper's last line.
        [only, back] if inner.returns.is_empty() && !leaves_early => (only.trim(), back),
        _ => return None,
    };
    let after = match after.trim() {
        "" => String::new(),
        back => format!("        {back}\n"),
    };
    if !after.is_empty() && !after.trim().starts_with("return ") {
        return None;
    }
    let given = call
        .strip_prefix(inner.name)?
        .strip_prefix('(')?
        .strip_suffix(");")?;
    let given = match given.trim().is_empty() {
        true => Vec::new(),
        false => abi::split_top(given),
    };
    let external = outer
        .words
        .iter()
        .any(|w| matches!(*w, "external" | "public"));
    if !external || !inner.words.contains(&"internal") || given.len() != inner.params.len() {
        return None;
    }
    let written = |name: &str| {
        let sets = |l: &str| {
            l.split_once(" = ")
                .is_some_and(|(left, _)| mentions(left, name))
        };
        inner.body.lines().any(sets)
    };
    let mut names: Vec<(String, String)> = Vec::new();
    let mut locals = String::new();
    for ((ty, name), value) in inner.params.iter().zip(&given) {
        let value = value.trim();
        let same = outer
            .params
            .iter()
            .any(|(held, own)| own == &value && held == ty);
        let fixed = matches!(value, "msg.sender" | "address(this)") && !written(name);
        match () {
            () if same || fixed => names.push((name.to_string(), value.to_string())),
            () if !mentions(inner.body, name) => {}
            () if elementary(ty) => locals.push_str(&format!("        {ty} {name} = {value};\n")),
            () => return None,
        }
    }
    // A name of the function that the helper uses for something else would become one.
    let renamed_away = |name: &str| names.iter().any(|(from, _)| from == name);
    let shared = |(_, name): &(&str, &str)| mentions(inner.body, name) && !renamed_away(name);
    if outer.params.iter().any(shared) {
        return None;
    }
    let reach = |words: &[&str]| match words {
        w if w.contains(&"pure") => 0,
        w if w.contains(&"view") => 1,
        _ => 2,
    };
    let stated = [
        "internal", "external", "public", "private", "view", "pure", "payable",
    ];
    let visible = outer
        .words
        .iter()
        .filter(|w| !matches!(**w, "view" | "pure"));
    let reads = ["pure", "view"].get(reach(&outer.words).max(reach(&inner.words)));
    let guards = inner.words.iter().filter(|w| !stated.contains(w));
    let words: Vec<&str> = visible.chain(reads).chain(guards).copied().collect();
    let params: Vec<String> = outer
        .params
        .iter()
        .map(|(ty, name)| format!("{ty} {name}"))
        .collect();
    let head = format!(
        "{}{}    function {}({}) {}{} {{\n",
        outer.before,
        inner.before,
        outer.name,
        params.join(", "),
        words.join(" "),
        outer.returns
    );
    Some((
        head,
        format!("{locals}{}{after}", renamed(inner.body, &names)),
    ))
}

fn wrappers_filled(out: &mut String, spans: &mut Vec<(usize, usize, usize)>) {
    loop {
        let mut calls: BTreeMap<&str, usize> = BTreeMap::new();
        for (at, _) in out.match_indices('(') {
            let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
            let start = out[..at].rfind(word).map_or(0, |i| i + 1);
            *calls.entry(&out[start..at]).or_default() += 1;
        }
        let text = |span: &(usize, usize, usize)| &out[span.0..span.1];
        let mut filled: BTreeMap<usize, (usize, String, String)> = BTreeMap::new();
        let mut taken: BTreeSet<usize> = BTreeSet::new();
        for (at, helper) in spans.iter().enumerate() {
            let name = header_of(text(helper)).map_or("", |h| h.name);
            if calls.get(name) != Some(&2) || taken.contains(&at) {
                continue;
            }
            let called = format!("{name}(");
            let free = |(i, s): &(usize, &(usize, usize, usize))| {
                *i != at && !taken.contains(i) && text(s).contains(&called)
            };
            let mut callers = spans.iter().enumerate().filter(free);
            let found =
                callers.find_map(|(i, s)| Some((i, wrapper_filled(text(s), text(helper))?)));
            if let Some((from, (head, body))) = found {
                taken.extend([at, from]);
                filled.insert(from, (at, head, body));
            }
        }
        if filled.is_empty() {
            return;
        }
        let helpers: BTreeSet<usize> = filled.values().map(|(helper, _, _)| *helper).collect();
        let mut rebuilt = String::new();
        let mut moved = Vec::new();
        let mut copied = 0;
        for (at, span) in spans.iter().enumerate() {
            rebuilt.push_str(&out[copied..span.0]);
            copied = span.1;
            let start = rebuilt.len();
            if let Some((helper, head, body)) = filled.get(&at) {
                rebuilt.push_str(head);
                moved.push((start, rebuilt.len(), span.2));
                let start = rebuilt.len();
                rebuilt.push_str(body);
                moved.push((start, rebuilt.len(), spans[*helper].2));
                rebuilt.push_str("    }\n\n");
            } else if !helpers.contains(&at) {
                rebuilt.push_str(&out[span.0..span.1]);
                moved.push((start, rebuilt.len(), span.2));
            }
        }
        rebuilt.push_str(&out[copied..]);
        *out = rebuilt;
        *spans = moved;
    }
}

fn compose(c: &Contract, name: &str, shape: &Shape, plain: Option<&Plain<'_>>) -> Draft {
    let own = version(c).filter(|_| shape.own_version);
    let pragma = match own {
        Some((a, b, patch)) => format!("{a}.{b}.{patch}"),
        None => MODERN.to_string(),
    };
    // The pragma names a compiler that reads this text, which for older code is not the
    // one the contract was built with.
    let built = match own {
        Some(_) => String::new(),
        None => format!("// Originally compiled with {}.\n", c.language),
    };
    let licence = "// SPDX-License-Identifier: UNLICENSED";
    let mut out = format!("{licence}\npragma solidity {pragma};\n{built}\n");
    let mut spans = Vec::new();
    let interfaces_at = out.len();
    if let Some(plain) = plain {
        plain.called.borrow_mut().clear();
    }
    out.push_str(&format!("contract {name} {{\n"));
    if let Some(plain) = plain.filter(|p| !p.layout.text.is_empty()) {
        out.push_str(&plain.layout.text);
        out.push('\n');
    }
    if shape.events {
        let events: BTreeSet<String> = c.events.iter().filter_map(|e| declared(e)).collect();
        // Only the first of two a compiler takes for one is declared. No text logs
        // either: see `events_declared_twice`.
        let mut shapes = BTreeSet::new();
        for event in events
            .iter()
            .filter(|e| shapes.insert(e.replace(" indexed", "")))
        {
            out.push_str(&format!("    event {event};\n"));
        }
        if !events.is_empty() {
            out.push('\n');
        }
    }
    let errors_at = out.len();
    let mut written = BTreeSet::new();
    let structs = tuples(c);
    let mut renamed: Vec<(u32, u32)> = Vec::new();
    for (i, f) in c.functions.iter().enumerate() {
        if plain.is_some_and(|p| p.public.contains(&i)) {
            continue;
        }
        // The file no compiler sees writes a function without a signature its own way,
        // further down.
        let own_way = |p: &&Plain<'_>| p.drafted && f.signature.is_none();
        let whole = plain.filter(|p| p.functions.contains(&i) && f.kind == FnKind::External);
        let whole = whole.filter(|p| !own_way(p));
        if let Some((plain, head)) = whole.and_then(|p| Some((p, header(f, shape, true)?))) {
            let head = widened(head, plain.relaxed.get(&i));
            if written.insert(head.clone()) {
                let start = out.len();
                let (kept, text) = packed_body(c, f, i, plain);
                let (head, text) = taking_value(head, text, plain.paid.contains(&i));
                let head = held_in_memory(&head, &text);
                out.push_str(&format!("{kept}    {head} {{\n{text}    }}\n\n"));
                spans.push((start, out.len(), i));
            }
            continue;
        }
        let external = f.kind == FnKind::External && !f.inlined;
        let drafted = |p: &&Plain<'_>| p.drafted && external && p.functions.contains(&i);
        if let Some(plain) = plain.filter(drafted) {
            let head = drafted_header(f, &structs);
            let head = widened(head, plain.relaxed.get(&i));
            let (kept, text) = packed_body(c, f, i, plain);
            let (head, text) = taking_value(head, text, plain.paid.contains(&i));
            let head = held_in_memory(&head, &text);
            let start = out.len();
            out.push_str(&format!("{kept}{head}{text}    }}\n\n"));
            spans.push((start, out.len(), i));
            let code = selector(f).filter(|_| f.signature.is_none());
            renamed.extend(code.map(|code| (written_selector(f), code)));
            continue;
        }
        let note = plain.and_then(|p| p.notes.get(&i));
        let kept = selector(f).filter(|s| !shape.outside.contains(s) && !shape.fallback_only);
        let head = kept.and_then(|_| header(f, shape, false));
        let stub = head.filter(|head| written.insert(head.clone()));
        if let Some(note) = note.filter(|_| f.kind != FnKind::Internal) {
            out.push_str(note);
        }
        match stub {
            Some(head) => out.push_str(&format!("    {head} {{\n        _original();\n    }}\n\n")),
            None if note.is_some() && f.kind != FnKind::Internal => out.push('\n'),
            None => {}
        }
    }
    if let Some(plain) = plain {
        let inside = |(i, _): &(&usize, &String)| c.functions[**i].kind == FnKind::Internal;
        let coded = |(i, _): &(&usize, &String)| plain.bridged.contains_key(*i);
        for (_, note) in plain.notes.iter().filter(inside).filter(|n| !coded(n)) {
            out.push_str(&format!("{note}\n"));
        }
    }
    let clean = plain.is_some_and(|p| p.clean);
    if !clean {
        out.push_str("    fallback() external payable {\n        _original();\n    }\n\n");
    }
    if let Some(plain) = plain {
        let unnamed = |f: &Function| matches!(f.kind, FnKind::Fallback | FnKind::Receive);
        let all = c.functions.iter().enumerate();
        let own = all.filter(|(i, f)| clean && unnamed(f) && plain.functions.contains(i));
        let mut printed: Vec<usize> = own.map(|(i, _)| i).collect();
        let callers = printed.iter().chain(spans.iter().map(|(_, _, i)| i));
        printed.extend(helpers(c, plain.functions, callers.copied().collect()));
        /* Code that no function reaches is still code the contract holds. The file that is
        not built shows it. The one that is built leaves out what could never run. */
        if plain.drafted {
            let unreached = |(i, f): (usize, &Function)| {
                (f.kind == FnKind::Orphan && plain.functions.contains(&i)).then_some(i)
            };
            let all = c.functions.iter().enumerate();
            let orphans: Vec<usize> = all.filter_map(unreached).collect();
            let theirs = helpers(c, plain.functions, orphans.clone());
            let more = orphans.into_iter().chain(theirs);
            let more: Vec<usize> = more.filter(|i| !printed.contains(i)).collect();
            printed.extend(more);
        }
        for i in printed {
            let f = &c.functions[i];
            let start = out.len();
            let head = crate::decompile::fmt_function_header(f);
            let head = widened(head, plain.relaxed.get(&i));
            let (kept, text) = packed_body(c, f, i, plain);
            let (head, text) = taking_value(head, text, plain.paid.contains(&i));
            out.push_str(&format!("{kept}{head}{text}    }}\n\n"));
            spans.push((start, out.len(), i));
        }
    }
    if let Some(plain) = plain.filter(|p| !p.bridged.is_empty()) {
        let printed = spans.iter().map(|(_, _, i)| *i);
        let called = |i: usize| {
            let at = |pc: &usize| c.functions.iter().position(|f| f.pc == *pc);
            c.functions[i].calls.iter().filter_map(at)
        };
        let wanted: BTreeSet<usize> = printed.flat_map(called).collect();
        let kept: Vec<(usize, &Bridge)> = plain.bridged.iter().map(|(i, b)| (*i, b)).collect();
        let kept: Vec<(usize, &Bridge)> = kept
            .into_iter()
            .filter(|(i, _)| wanted.contains(i))
            .collect();
        let starts: BTreeSet<usize> = kept
            .iter()
            .flat_map(|(_, b)| b.starts.iter().copied())
            .collect();
        let starts: Vec<usize> = starts.into_iter().collect();
        let code = &c.info.runtime;
        let end = c.info.metadata.as_ref().map_or(code.len(), |m| m.offset);
        let framed = c.functions.iter().any(|f| f.framed.is_some());
        let shift = if framed { crate::emit::FRAME } else { 0 };
        let renamed = own.is_none_or(|v| v >= RENAMED);
        if let Some(run) =
            exact::machine(code, end, renamed, &starts, shift).filter(|_| !kept.is_empty())
        {
            for (i, b) in kept {
                if let Some(note) = plain.notes.get(&i) {
                    out.push_str(note);
                }
                out.push_str(&bridged(&c.functions[i], b));
            }
            out.push_str(&format!(
                "    function _machine(uint256 from, uint256 top) private \
                 returns (uint256 left) {{\n        assembly {{\n{run}        }}\n    }}\n\n"
            ));
        }
    }
    let declared = declared_names(&out);
    // Only a file that is built answers other selectors than the code did.
    let built = c.refused == Refused::KeptAsCode && !renamed.is_empty();
    let as_called = (built && reads_before_the_arguments(&out)).then(|| read_as_called(&renamed));
    for (used, helper) in HELPERS {
        if out.contains(used) {
            let read = as_called.as_deref().filter(|_| used == "_calldata(");
            out.push_str(&unshadowed(read.unwrap_or(helper), &declared));
        }
    }
    let kept = accessors(&out, &hashed_variables(c)) + &own_code(&out, &c.info.runtime);
    out.push_str(&kept);
    let modifiers = with_modifiers(&mut out, &mut spans) + &with_locks(&mut out, &mut spans);
    wrappers_filled(&mut out, &mut spans);
    let errors = format!(
        "{}{}{}{modifiers}",
        tuples_declared(&structs, &out[errors_at..]),
        structs_declared(&out[errors_at..]),
        errors_declared(&out[errors_at..])
    );
    out.insert_str(errors_at, &errors);
    let interfaces = plain.map_or(String::new(), |p| interfaces_declared(p.called));
    out.insert_str(interfaces_at, &interfaces);
    let moved = errors.len() + interfaces.len();
    for span in &mut spans {
        *span = (span.0 + moved, span.1 + moved, span.2);
    }
    if clean {
        out.truncate(out.trim_end().len());
        out.push_str("\n}\n");
        return Draft { text: out, spans };
    }
    out.push_str("    function _original() private {\n        assembly {\n");
    // A file made again and again to be read here has its code written in once, at the end.
    match plain.is_some_and(|p| p.drafted) {
        true => out.push_str(CODE_GOES_HERE),
        false => out.push_str(&unshadowed(&own_translation(c, own), &declared)),
    }
    out.push_str("        }\n    }\n}\n");
    Draft { text: out, spans }
}

const CODE_GOES_HERE: &str = "            // the code of the contract\n";

// What a contract declares by name: its variables, functions, events, errors and structs.
fn declared_names(text: &str) -> BTreeSet<String> {
    // The text may still be open at its end, and is read as far as it goes.
    let closed = format!("{text}\n}}\n");
    let file = syntax::with_room(|| syntax::parse(&closed));
    let members = file.units.iter().flat_map(|unit| unit.members.iter());
    let name = |member: &syntax::Member| match member {
        syntax::Member::Variable(v) => v.name.clone(),
        syntax::Member::Struct(s) => s.name.clone(),
        syntax::Member::Event(e) | syntax::Member::Error(e) => e.name.clone(),
        syntax::Member::Function(f) => f.name.clone(),
    };
    members.map(name).collect()
}

/* A compiler refuses a name declared in assembly that the contract declares too. The
assembly written here has names of its own choosing, so where a contract happens to
declare one of them, the name in the assembly is given a tail. The header of a helper
stands before its assembly and is left as it is. */
fn unshadowed(code: &str, declared: &BTreeSet<String>) -> String {
    let (head, body) = code.split_at(code.find("assembly {").unwrap_or(0));
    let words = syntax::assembly_words(body);
    let own: BTreeSet<&str> = syntax::assembly_declared(&words).into_iter().collect();
    if !own.iter().any(|name| declared.contains(*name)) {
        return code.to_string();
    }
    let fresh = |name: &str| {
        let mut tailed = format!("{name}_");
        while declared.contains(&tailed) || own.contains(tailed.as_str()) {
            tailed.push('_');
        }
        tailed
    };
    let mut out = head.to_string();
    let mut copied = 0;
    for (at, word) in words {
        if own.contains(word) && declared.contains(word) {
            out.push_str(&body[copied..at]);
            out.push_str(&fresh(word));
            copied = at + word.len();
        }
    }
    out.push_str(&body[copied..]);
    out
}

fn own_translation(c: &Contract, own: Option<(u64, u64, u64)>) -> String {
    let code = &c.info.runtime;
    let end = c.info.metadata.as_ref().map_or(code.len(), |m| m.offset);
    exact::translate(code, end, own.is_none_or(|v| v >= RENAMED))
}

#[must_use]
pub fn file(c: &Contract, shape: &Shape) -> String {
    compose(c, NAME, shape, None).text
}

#[cfg(feature = "rpc")]
pub struct Output {
    pub source: String,
    pub compiler: String,
    pub report: crate::check::Report,
    pub headers: usize,
    pub refused: Vec<String>,
    pub plain: Vec<String>,
    // Helpers the plain functions call that are kept as the code they are, not as text.
    pub kept: Vec<String>,
    pub shape: Shape,
}

#[cfg(feature = "rpc")]
fn attempt(c: &Contract, mut shape: Shape, runs: usize) -> Result<Output, String> {
    use crate::check;
    // A header makes the compiler decode the arguments its own way before the code
    // runs. Where the original decodes differently, the function goes back behind the
    // fallback, which adds nothing.
    for _ in 0..4 {
        let source = file(c, &shape);
        // The optimizer takes minutes on a block this long and then gives up on it.
        let built = crate::solc::compile_with(&source, false).map_err(|r| r.message)?;
        let built = built.into_iter().next().ok_or("nothing was built")?;
        let mut named: Vec<(u32, String)> = built.signatures.clone().into_iter().collect();
        named.sort();
        let entries = check::entries(c, &named);
        let report = check::compare(&c.info.runtime, &built.runtime, &entries, runs);
        let headed = |text: &Option<String>| {
            let s = text
                .as_deref()
                .and_then(|t| u32::from_str_radix(&t[2..], 16).ok());
            s.filter(|s| built.signatures.contains_key(s))
        };
        let differing = report.functions.iter().filter(|f| f.differs.is_some());
        let moved: Vec<u32> = differing.filter_map(|f| headed(&f.selector)).collect();
        if moved.is_empty() {
            return Ok(Output {
                source,
                compiler: built.compiler,
                report,
                headers: built.signatures.len(),
                refused: Vec::new(),
                plain: Vec::new(),
                kept: Vec::new(),
                shape,
            });
        }
        shape.outside.extend(moved);
    }
    Err("headers kept differing".to_string())
}

#[cfg(feature = "rpc")]
pub fn exact_file(c: &Contract, runs: usize) -> Result<Output, String> {
    let mut refused = Vec::new();
    for shape in shapes(c) {
        match attempt(c, shape, runs) {
            Ok(output) => return Ok(Output { refused, ..output }),
            Err(why) => refused.push(why),
        }
    }
    Err(refused.pop().unwrap_or_default())
}

fn uncast(text: &str) -> &str {
    let inner = text.split_once('(').filter(|(ty, _)| elementary(ty));
    let inner = inner.and_then(|(_, rest)| rest.strip_suffix(')'));
    let whole = |i: &&str| {
        let mut depth = 0i32;
        i.chars().all(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth >= 0
        })
    };
    inner.filter(whole).unwrap_or(text)
}

fn getters(c: &Contract) -> Vec<(usize, String)> {
    let read = |(i, f): (usize, &Function)| Some((i, getter(c, f)?.to_string()));
    let mut public: Vec<(usize, String)> =
        c.functions.iter().enumerate().filter_map(read).collect();
    // Two functions can read one variable, as `owner` and `getOwner` do. The variable
    // takes the name an author is more likely to have given it.
    let plainness = |i: usize| {
        let name = &c.functions[i].name;
        (name.starts_with("get"), name.len())
    };
    public.sort_by_key(|(i, var)| (var.clone(), plainness(*i)));
    public.dedup_by(|later, first| later.1 == first.1);
    public
}

fn printable(c: &Contract) -> BTreeSet<usize> {
    let kinds = [
        FnKind::External,
        FnKind::Internal,
        FnKind::Fallback,
        FnKind::Receive,
    ];
    let shown = |f: &&Function| !f.inlined && kinds.contains(&f.kind);
    let all = c.functions.iter().enumerate();
    all.filter(|(_, f)| shown(f)).map(|(i, _)| i).collect()
}

fn shapes(c: &Contract) -> Vec<Shape> {
    let full = Shape {
        names: true,
        events: true,
        ..Shape::default()
    };
    let few = Shape {
        few_arguments: true,
        ..Shape::default()
    };
    let bare = Shape {
        fallback_only: true,
        ..Shape::default()
    };
    let details = [full, Shape::default(), few];
    let versions: &[bool] = match version(c) {
        Some(_) => &[true, false],
        None => &[false],
    };
    let mut shapes = Vec::new();
    for own_version in versions {
        shapes.extend(details.iter().map(|d| Shape {
            own_version: *own_version,
            ..d.clone()
        }));
    }
    shapes.push(bare);
    shapes
}

/* A block of memory is shown as a struct of its words. A word that is read and that no
line of the function writes is one whose write was folded away: the code wrote across
two words and the text kept only the first. The text would read nothing where the code
reads what it wrote. */
fn unwritten_word(text: &str) -> Option<&str> {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let numbered = |name: &str| {
        let digits = name.strip_prefix('s').unwrap_or_default();
        !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
    };
    let mut from = 0;
    while let Some(dot) = text[from..].find(".w").map(|i| i + from) {
        let start = text[..dot].rfind(|c| !word(c)).map_or(0, |i| i + 1);
        let digits = text[dot + 2..].find(|c: char| !c.is_ascii_digit());
        let end = dot + 2 + digits.unwrap_or(text.len() - dot - 2);
        from = end;
        let (name, field) = (&text[start..dot], &text[start..end]);
        if !numbered(name) || end == dot + 2 {
            continue;
        }
        let assigned = format!("{field} = ");
        let mut set = text.match_indices(&assigned);
        let set = set.any(|(i, _)| !text[i + assigned.len()..].starts_with('='));
        let handed = [
            format!("{name} = "),
            format!("({name},"),
            format!("({name})"),
            format!(", {name})"),
            format!(", {name},"),
            format!(":= {name} "),
        ];
        if !set && !handed.iter().any(|whole| text.contains(whole.as_str())) {
            return Some(field);
        }
    }
    None
}

const LATE_TEST: &str =
    "It tests an argument after it has used another, where a header tests them all first";

// A flag has no cast to be held against, and the printer holds it against itself.
fn fit_tested(code: &str) -> Option<&str> {
    let inner = code.strip_prefix("require(")?.strip_suffix(");")?;
    let (name, cut) = inner.split_once(" == ")?;
    let cast = cut.strip_suffix(')').and_then(|c| c.split_once('('));
    let fits = cut == name || cast.is_some_and(|(ty, of)| of == name && elementary(ty));
    (identifier(name) && fits).then_some(name)
}

// A test that a name lies under a number, which fails with nothing said.
fn held_under(code: &str) -> Option<(&str, u128)> {
    let inner = code.strip_prefix("require(")?.strip_suffix(");")?;
    let (name, most) = inner.split_once(" < ")?;
    Some((name, most.parse().ok()?))
}

// The tests a decoder makes fail the same way, so they stand first in any order.
fn tests_first(code: &str) -> bool {
    fit_tested(code).is_some() || held_under(code).is_some()
}

/* Code that takes an argument only under a number its type can hold turns away every
word a header of that type would, with the same nothing said. That is the test of an
enum. It stands for the header's where it is made with the first tests. */
fn held_by_its_range(text: &str, p: &Param) -> bool {
    let bits: u32 = match p.ty.as_str() {
        "bool" => 1,
        "address" => 160,
        ty => ty
            .strip_prefix("uint")
            .map_or(0, |b| b.parse().unwrap_or(0)),
    };
    let fits = |most: u128| bits >= u128::BITS || most <= 1 << bits;
    let mut first = doing(text).take_while(|line| tests_first(line));
    bits > 0
        && first.any(|line| held_under(line).is_some_and(|(n, most)| n == p.name && fits(most)))
}

// A line that only declares a value does nothing, and neither do the braces of a
// block, so neither stands between a function's start and its first test.
fn doing(text: &str) -> impl Iterator<Item = &str> {
    let lines = text.lines().map(str::trim);
    let body = lines.skip_while(|line| !line.ends_with('{')).skip(1);
    let declares = |line: &str| !line.contains(['(', '=']) && line.contains(' ');
    body.filter(move |line| !matches!(*line, "unchecked {" | "}" | "") && !declares(line))
}

/* A header with a type narrower than a word makes the compiler turn away a call whose
argument does not fit, before anything else happens. Code that tests an argument only
where it first uses it fails for another reason first, with other words. */
fn tests_an_argument_late(text: &str) -> bool {
    let mut after_the_first = doing(text).skip_while(|line| tests_first(line));
    after_the_first.next().is_some() && after_the_first.any(|line| fit_tested(line).is_some())
}

const TWO_EVENTS: &str =
    "It logs an event the code logs in two layouts, which a file cannot declare apart";

/* Two events of one name and the same types are one to a compiler, whichever of their
values are indexed. Code that logs one event both ways cannot have both declared, and
text that logs it would be read against the one that is. */
fn events_declared_twice(c: &Contract) -> BTreeSet<String> {
    let mut shapes = BTreeSet::new();
    let declared = c.events.iter().filter_map(|e| declared(e));
    let twice = declared.filter(|e| !shapes.insert(e.replace(" indexed", "")));
    let names = twice.filter_map(|e| e.split('(').next().map(str::to_string));
    names.collect()
}

fn unheld(f: &Function, text: &str) -> bool {
    let narrow = f.unheld.iter().filter_map(|at| f.params.get(*at));
    narrow.into_iter().any(|p| !held_by_its_range(text, p))
}

const UNHELD: &str =
    "Its header would turn away an argument that does not fit its type, which the code takes";
const SHORT_CALL: &str =
    "Its header would turn away a call shorter than its arguments, which the code does not";

fn lies_elsewhere(ty: &str) -> bool {
    let parts = tuple_of(ty).map(|(tuple, _)| abi::split_top(&tuple[1..tuple.len() - 1]));
    let part = parts.is_some_and(|parts| parts.into_iter().any(lies_elsewhere));
    part || ty.contains("[]")
        || ty.starts_with("bytes[")
        || ty.starts_with("string")
        || ty == "bytes"
}

// The words an argument takes at the head of a call: one where its data lies elsewhere.
fn head_words(ty: &str) -> usize {
    if lies_elsewhere(ty) {
        return 1;
    }
    let (base, lists) = match tuple_of(ty) {
        Some(split) => split,
        None => ty.split_at(ty.find('[').unwrap_or(ty.len())),
    };
    let inner = match base.strip_prefix('(') {
        Some(_) => abi::split_top(&base[1..base.len() - 1])
            .into_iter()
            .map(head_words)
            .sum(),
        None => 1,
    };
    let counts = lists
        .split('[')
        .skip(1)
        .map(|l| l.trim_end_matches(']').parse::<usize>());
    counts.fold(inner, |words, count| words * count.unwrap_or(1))
}

/* A header turns away a call whose data is shorter than its arguments, before anything
else happens. The text leaves that test out as the compiler's own, which it is only
where the code makes it among its first tests, and for the same length. A compiler that
keeps its decoder apart hands it the length of the call and where the arguments start,
and the decoder's first test is that one. */
fn tests_its_length(c: &Contract, f: &Function) -> bool {
    let head: usize = f.params.iter().map(|p| head_words(&p.ty)).sum();
    let wanted = [
        format!("require(msg.data.length - 4 >= {});", 32 * head),
        format!("require(msg.data.length >= {});", 32 * head + 4),
    ];
    let first = |line: &&str| {
        *line == "require(msg.value == 0);" || decoder_test(line) || fit_tested(line).is_some()
    };
    let lines = || f.code.lines().map(str::trim);
    let own = lines()
        .take_while(first)
        .any(|line| wanted.iter().any(|w| w == line));
    let by_decoder = || {
        let handed = lines().find(|line| !first(line))?;
        let (called, given) = handed.split_once("(int256(msg.data.length), 4)")?;
        let name = called.rsplit(' ').next().filter(|_| given == ";")?;
        let decoder = |h: &&Function| h.kind == FnKind::Internal && h.name == name;
        let test = c
            .functions
            .iter()
            .find(decoder)?
            .code
            .lines()
            .next()?
            .trim();
        let whole = test.starts_with("require(int256(") && test.contains("arg0) - arg1");
        Some(whole && test.ends_with(&format!(" >= {});", 32 * head)))
    };
    head == 0 || own || by_decoder() == Some(true)
}

const BY_SLOT: &str = "It reaches into a list slot by slot, and the list is declared item by item";
const VYPER_MAP: &str = "Vyper keeps a mapping or a list at other slots than a Solidity file does";

/* A variable is declared the way Solidity lays it out. Text that reads it another way
reads other slots: a list whose items take more than one slot each, reached by a
worked-out slot number, and any mapping or list of a Vyper contract, which hashes a key
with its slot in the other order. */
fn kept_another_way(c: &Contract, layout: &str, text: &str) -> Option<&'static str> {
    let declared = layout.lines().filter_map(|line| {
        let line = line.trim().strip_suffix(';')?;
        let (ty, name) = line.rsplit_once(' ')?;
        Some((ty.strip_suffix(" public").unwrap_or(ty), name))
    });
    let vyper = c.compiler.kind == Kind::Vyper;
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    for (ty, name) in declared {
        let list = ty.ends_with("[]");
        let hashed = list || ty.starts_with("mapping(");
        let reached = format!("{name}[");
        for (at, _) in text.match_indices(&reached) {
            if text[..at].ends_with(word) {
                continue;
            }
            if vyper && hashed {
                return Some(VYPER_MAP);
            }
            let index = &text[at + reached.len()..];
            let index = &index[..closing(index, '[', ']').unwrap_or(index.len())];
            if list && (index.contains(" << ") || index.contains(" * ")) {
                return Some(BY_SLOT);
            }
        }
    }
    None
}

const OWN_SELECTOR: &str =
    "It reads the selector it was called by, and a name of its own would give it another";

const COPIED_BY_GUESS: &str =
    "Its header would copy an argument into memory by a type that is only worked out";

/* A header that holds an argument in memory has the compiler copy it there before the
body runs, and the copy fails by the type: a list too long for memory fails otherwise
than bytes that long. A signature gives the type. With none it is worked out, and a
function is not given a copy made on that. */
fn copies_an_argument(text: &str) -> bool {
    let header = text
        .lines()
        .find(|l| l.trim_start().starts_with("function "));
    let params = header
        .and_then(|h| h.split_once('('))
        .and_then(|(_, rest)| rest.split_once(')'));
    params.is_some_and(|(listed, _)| listed.contains(" memory "))
}

/* A function no signature is known for is written under a name made from its selector,
and built that way it answers another selector. Its text is right as long as it does not
look at the first four bytes of the call. A read of one word of the call data is made
right wherever it lands, by `read_as_called`. The whole of the data, a copy of it and
the selector by name are not. */
fn reads_its_selector(text: &str) -> bool {
    let whole_data = text.match_indices("msg.data").any(|(at, found)| {
        let after = &text[at + found.len()..];
        !after.starts_with(".length") && !after.starts_with("[4:")
    });
    let copied = text.contains("_copy_calldata(") || text.contains("calldatacopy(");
    text.contains("msg.sig") || whole_data || copied
}

// A read of a word of the call data at a place that is not a number past the selector.
fn reads_before_the_arguments(text: &str) -> bool {
    const READ: &str = "_calldata(";
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    text.match_indices(READ).any(|(at, _)| {
        let place = &text[at + READ.len()..];
        let place = &place[..close_of(place).unwrap_or(0)];
        !text[..at].ends_with(word) && place.parse::<u64>().map_or(true, |at| at < 4)
    })
}

// The selector the header of a function answers once a compiler has built it.
fn written_selector(f: &Function) -> u32 {
    let types: Vec<&str> = f.params.iter().map(|p| p.ty.as_str()).collect();
    keccak::selector_u32(&format!("{}({})", f.name, types.join(",")))
}

/* A function that goes by a name of its own answers another selector than its code
did, so the first four bytes of a call to it are not the ones the code saw. A read of a
word that reaches them is given the code's four in their place. `renamed` has, for each
such function, the selector its header answers and the one its code did. */
fn read_as_called(renamed: &[(u32, u32)]) -> String {
    let known = |(written, code): &(u32, u32)| {
        format!("        if (msg.sig == {written:#010x}) return {code:#010x};\n")
    };
    let known: String = renamed.iter().map(known).collect();
    format!(
        "    function _calldata(uint256 at) private pure returns (uint256 word) {{
        assembly {{
            word := calldataload(at)
        }}
        if (at < 4) {{
            word &= type(uint256).max >> (8 * (4 - at));
            word |= uint256(_called_by()) << (224 + 8 * at);
        }}
    }}

    function _called_by() private pure returns (uint32) {{
{known}        return uint32(msg.sig);
    }}

"
    )
}

const OLD_START: &str = "It reaches memory through a place where free memory started once \
                         and no longer does, which a block taken since may lie on";

const OTHER_SELECTOR: &str = "Its header would answer another selector than the code does";

fn answers_its_selector(f: &Function) -> bool {
    f.signature.is_none() || Some(written_selector(f)) == selector(f)
}

/* The text a function has in a draft. A helper only one function calls is written into
that function: the caller's own part is then its header alone and the helper's is the
body, so each is given back whole. */
fn text_of(c: &Contract, draft: &Draft, i: usize) -> String {
    let Some(at) = draft.spans.iter().position(|(_, _, f)| *f == i) else {
        return String::new();
    };
    let part = |at: usize| {
        let span = draft.spans.get(at)?;
        draft.text.get(span.0..span.1)
    };
    let own = part(at).unwrap_or_default();
    let open = own.trim_end().ends_with('{');
    match (headed(draft, i), open, part(at + 1)) {
        (true, true, Some(body)) => format!("{own}{body}    }}\n"),
        (false, ..) => {
            let head = crate::decompile::fmt_function_header(&c.functions[i]);
            format!("{head}{own}    }}\n")
        }
        _ => own.to_string(),
    }
}

/* A reader is told at the top how much of the file is code, and a builder how to build
it: the optimizer works on a block that long for minutes and then refuses it. */
fn with_code_noted(text: String, kept: usize, of: usize) -> String {
    let Some(at) = text.find("\ncontract ") else {
        return text;
    };
    let which = match kept {
        0 => "A function that has no header a compiler takes is".to_string(),
        _ => format!("{kept} of {of} functions are"),
    };
    let note = format!(
        "// {which} kept as the code of the contract, in `_original`.\n// Above each stands \
         the text it would have had, which a compiler would refuse.\n// Build this file \
         without the optimizer, which gives up on a block that long.\n"
    );
    format!("{}\n{note}{}", &text[..at], &text[at..])
}

/* What a function does is read from its code and stands as written. Names and some
types are not in the code: they are worked out, and a reader is told at the top which
ones, so that a name or a type is not taken for more than it is. */
fn with_reading_notes(text: String) -> String {
    let Some(at) = text.find("\ncontract ") else {
        return text;
    };
    let lines = || text[at..].lines();
    let unnamed =
        lines().filter(|l| l.starts_with("    // selector ") && l.contains("(unknown signature"));
    let stood_in =
        lines().filter(|l| l.starts_with("    event Event_") && l.ends_with(" anonymous;"));
    let by_slot = lines().any(|l| {
        let declared = l.starts_with("    ") && !l.starts_with("     ") && l.ends_with(';');
        declared
            && l.rsplit(' ')
                .next()
                .is_some_and(|name| name.starts_with("stor_"))
    });
    let returns = lines().any(|l| l.starts_with("    function ") && l.contains(" returns ("));
    let marked = lines().any(|l| {
        l.starts_with("    event ") && l.contains(" indexed") && !l.ends_with(" anonymous;")
    });
    let mut notes: Vec<String> = Vec::new();
    match unnamed.count() {
        0 => {}
        n => notes.push(format!(
            "// - Functions with no known signature ({n}) go by their selectors, as `func_...`.\n\
             //   The types of their arguments are worked out from what the code does with each."
        )),
    }
    if returns {
        notes.push(
            "// - A type a function gives back is the one its code cuts the value to, and a whole\n\
             //   word (uint256) where it cuts nothing."
                .to_string(),
        );
    }
    if by_slot {
        notes.push(
            "// - A variable named `stor_N` is the one at slot N. No function names it, and its\n\
             //   type is worked out from use."
                .to_string(),
        );
    }
    if marked {
        notes.push(
            "// - Which values of an event are `indexed` is not in its name. They are worked out\n\
             //   from how the code logs it, and where more than one choice fits the first is \
             taken."
                .to_string(),
        );
    }
    match stood_in.count() {
        0 => {}
        n => notes.push(format!(
            "// - Events known only by their first topic ({n}) go by it, as `Event_...`. Each is\n\
             //   declared anonymous with that topic as its first indexed value, which writes the\n\
             //   same log."
        )),
    }
    if notes.is_empty() {
        return text;
    }
    let head = "// Read from the bytecode. What each function does is its code. Not in the code, \
                and worked out:";
    format!(
        "{}\n{head}\n{}\n{}",
        &text[..at],
        notes.join("\n"),
        &text[at..]
    )
}

const UNCALLED: &str = "Only functions kept as code call it";

fn headed(draft: &Draft, i: usize) -> bool {
    let span = draft.spans.iter().find(|(_, _, f)| *f == i);
    let text = span.and_then(|(from, to, _)| draft.text.get(*from..*to));
    let text = text.unwrap_or_default().trim_start();
    text.starts_with("function ")
        || text.starts_with("//")
        || text.starts_with("fallback()")
        || text.starts_with("receive()")
        || text.starts_with("struct Locals_")
}

fn refusal(message: &str, about: &str) -> String {
    let about = about.split_whitespace().collect::<Vec<_>>().join(" ");
    let shown: String = about.chars().take(60).collect();
    let message = message.trim_end_matches('.');
    let refused = "A compiler would refuse this text";
    match shown.is_empty() || shown.starts_with("function ") {
        true => format!("{refused}: {message}"),
        false => format!("{refused}: {message}, at `{shown}`"),
    }
}

/* A function left as its code is still worth reading. The text it would have had stands
above it as a comment, with what a compiler would refuse in it. */
fn noted(why: &str, text: &str) -> String {
    let mut note = format!("    // Kept as the code it was. {why}.\n");
    for line in text.trim_end().lines() {
        note.push_str(&format!("    // {line}\n"));
    }
    note
}

// The file with every function left as its code, in the fullest form that reads as Solidity.
fn all_as_code(c: &Contract, name: &str) -> String {
    let mut last = String::new();
    for shape in shapes(c) {
        last = compose(c, name, &shape, None).text;
        if sema::faults(&last).is_empty() {
            break;
        }
    }
    last
}

/* What the rounds of a draft settle: which functions are still written as text, and
what each was given on the way. */
#[derive(Default)]
struct Settled {
    plain: BTreeSet<usize>,
    relaxed: BTreeMap<usize, Reach>,
    paid: BTreeSet<usize>,
    packed: BTreeSet<usize>,
    notes: BTreeMap<usize, String>,
    /* A function refused in its plain text is written once more with every place in
    memory as the number the code has for it. What it was first refused for, and that
    text, are kept for the note it gets if the second text is refused too. */
    numbered: BTreeSet<usize>,
    tried: BTreeMap<usize, (String, String)>,
}

/* A header holds each argument to its type and the call to the length of its
arguments. Code from before 0.8 and Vyper do so their own way, and their files are
compared on the calls a caller would make. Other code is held to both. */
fn validating(c: &Contract) -> bool {
    let first_strict = crate::compiler::Version::new(0, 8, 0);
    let older = c.compiler.version.is_some_and(|v| v < first_strict)
        || c.compiler.below.is_some_and(|v| v <= first_strict);
    c.compiler.kind != Kind::Vyper && !older
}

/* Text a compiler takes may still say something the code does not. Each function
written as text is held to what its header and its names promise beyond the body, and
one that fails is given back with why. `read` has the variables read by a getter. */
fn unsound(
    c: &Contract,
    draft: &Draft,
    layout: &str,
    read: &BTreeSet<usize>,
    settled: &Settled,
) -> Vec<(usize, String)> {
    let plain = &settled.plain;
    // A function whose name is known answers the selector of that name only if its
    // header has the types the name is known with.
    let misnamed = |(i, f): (usize, &Function)| {
        let written = plain.contains(&i) && f.kind == FnKind::External && !f.inlined;
        (written && !read.contains(&i) && !answers_its_selector(f)).then_some(i)
    };
    let named = c.functions.iter().enumerate().filter_map(misnamed);
    let mut found: Vec<(usize, String)> = named.map(|i| (i, OTHER_SELECTOR.to_string())).collect();
    let walked = RefCell::default();
    let mirrors = |name: &str| quiet_helper(c, name, &TAKES, &walked);
    let twice = events_declared_twice(c);
    let held = validating(c);
    for (from, to, i) in draft.spans.iter().filter(|(_, _, i)| plain.contains(i)) {
        let text = draft.text.get(*from..*to).unwrap_or_default();
        let outward = c.functions[*i].kind == FnKind::External;
        // Only a function on its second text is in the list of those tried.
        let tried = settled.tried.get(i);
        if let Some((why, _)) = tried.filter(|_| !layout_kept(text, &mirrors)) {
            found.push((*i, why.clone()));
            continue;
        }
        if let Some(why) = kept_another_way(c, layout, text) {
            found.push((*i, why.to_string()));
            continue;
        }
        let lifted = c.functions[*i].lifted.as_ref();
        if lifted.is_some_and(crate::lift::Lifted::reaches_stale_memory) {
            found.push((*i, OLD_START.to_string()));
            continue;
        }
        if twice
            .iter()
            .any(|event| text.contains(&format!("emit {event}(")))
        {
            found.push((*i, TWO_EVENTS.to_string()));
            continue;
        }
        let renamed = outward && c.functions[*i].signature.is_none();
        let reads_selector = || {
            let own = std::iter::once(*i).chain(helpers(c, plain, vec![*i]));
            own.into_iter()
                .any(|f| reads_its_selector(&text_of(c, draft, f)))
        };
        if renamed && reads_selector() {
            found.push((*i, OWN_SELECTOR.to_string()));
        } else if renamed && copies_an_argument(text) {
            found.push((*i, COPIED_BY_GUESS.to_string()));
        } else if let Some(word) = unwritten_word(text) {
            let why = format!("It reads `{word}`, a word the text never writes");
            found.push((*i, why));
        } else if outward && tests_an_argument_late(text) {
            found.push((*i, LATE_TEST.to_string()));
        } else if outward && held && unheld(&c.functions[*i], text) {
            found.push((*i, UNHELD.to_string()));
        } else if outward && held && !tests_its_length(c, &c.functions[*i]) {
            found.push((*i, SHORT_CALL.to_string()));
        }
    }
    found
}

/* A fault a compiler would find is mended where a header can say more: that its
function takes ether, reads the state or writes it, or moves locals into memory. Any
other is a fault of the function it lies in, and goes to `failed`. Says whether a header
or body was given more room. */
fn eased(
    draft: &Draft,
    faults: &[sema::Fault],
    settled: &mut Settled,
    failed: &mut Vec<(usize, String)>,
) -> bool {
    let mut eased = false;
    let mut newly_packed = BTreeSet::new();
    for fault in faults {
        let within = |(from, to, _): &(usize, usize, usize)| {
            *from <= fault.span.from && fault.span.from < *to
        };
        let Some(at) = draft.spans.iter().position(within) else {
            continue;
        };
        let i = draft.spans[at].2;
        // What a header has to say is said by the function the header belongs to,
        // which for a helper written into its caller is the caller.
        let owner = match headed(draft, i) || at == 0 {
            true => i,
            false => draft.spans[at - 1].2,
        };
        let more = match fault.needs {
            Some(syntax::Mutability::Payable) => settled.paid.insert(owner),
            Some(syntax::Mutability::View) => {
                let new = !settled.relaxed.contains_key(&owner);
                if new {
                    settled.relaxed.insert(owner, Reach::Reads);
                }
                new
            }
            Some(_) => settled.relaxed.insert(owner, Reach::Writes) != Some(Reach::Writes),
            None if fault.message == "Stack too deep." && !settled.tried.contains_key(&i) => {
                let helper = draft
                    .spans
                    .get(at + 1)
                    .map(|(_, _, h)| *h)
                    .filter(|h| !headed(draft, *h));
                let target = helper.unwrap_or(i);
                if settled.packed.insert(target) {
                    newly_packed.insert(target);
                    true
                } else {
                    newly_packed.contains(&target)
                }
            }
            None => false,
        };
        eased |= more;
        if !more {
            let about = draft.text.get(fault.span.from..fault.span.to);
            failed.push((i, refusal(&fault.message, about.unwrap_or_default())));
        }
    }
    eased
}

/* Each function that failed is given its second text if it has one, and otherwise
leaves the plain ones with a note of why, and takes its callers with it. Says whether
anything changed. */
fn left(
    c: &Contract,
    draft: &Draft,
    mut failed: Vec<(usize, String)>,
    settled: &mut Settled,
) -> bool {
    let callers = |of: usize| {
        let pc = c.functions[of].pc;
        let all = c.functions.iter().enumerate();
        all.filter(move |(_, f)| f.calls.contains(&pc))
            .map(|(i, _)| i)
    };
    let mut moved = false;
    // The first fault of a function is the one a reader meets first.
    failed.reverse();
    // A function that fails because one it calls did is mended by no other text.
    let mut followed: BTreeSet<usize> = BTreeSet::new();
    // A function has one entry for each fault. Its later ones this time round are
    // faults of the text it is about to leave.
    let mut retried: BTreeSet<usize> = BTreeSet::new();
    while let Some((i, why)) = failed.pop() {
        if !settled.plain.contains(&i) || retried.contains(&i) {
            continue;
        }
        let other_text = c.functions[i].numbered.is_some() && !followed.contains(&i);
        if other_text && !settled.tried.contains_key(&i) {
            settled.packed.remove(&i);
            settled.tried.insert(i, (why, text_of(c, draft, i)));
            settled.numbered.insert(c.functions[i].pc);
            retried.insert(i);
            moved = true;
            continue;
        }
        settled.plain.remove(&i);
        moved = true;
        // A helper written into its one caller fails as part of that caller.
        let own_text = headed(draft, i);
        let (why, shown) = match settled.tried.remove(&i) {
            Some(first) => first,
            None => (why, text_of(c, draft, i)),
        };
        if own_text {
            settled.notes.insert(i, noted(&why, &shown));
        }
        let gone = match own_text {
            true => format!("It calls {}, which is kept as code", c.functions[i].name),
            false => why,
        };
        followed.extend(callers(i));
        failed.extend(callers(i).map(|caller| (caller, gone.clone())));
    }
    moved
}

/* The Solidity file with no compiler asked and nothing run beside the bytecode. Every
function is first written in its plain form. What a compiler would refuse in that text
is found by reading it as a compiler does, and a function it would refuse is left as
the code it was, which says the same thing in a form that is always taken. */
#[must_use]
pub fn draft(c: &Contract, name: &str) -> String {
    let mut public = getters(c);
    let mut settled = Settled {
        plain: printable(c),
        ..Settled::default()
    };
    let orphans = c.functions.iter().enumerate();
    settled.plain.extend(
        orphans
            .filter(|(_, f)| f.kind == FnKind::Orphan)
            .map(|(i, _)| i),
    );
    /* A function kept as code gets no header of its own. A header makes the compiler
    decode the arguments its way before the code runs, and where the code decodes them
    another way the two fail differently. Behind the fallback nothing is decoded. */
    let mut shape = Shape {
        own_version: true,
        names: true,
        events: true,
        fallback_only: true,
        ..Shape::default()
    };
    // The text each helper was first given, for one that is left with no caller to read.
    let mut first: Option<BTreeMap<usize, String>> = None;
    let trace = std::env::var_os("EVMDEC_RAISE_TRACE").is_some();
    // Each time round a function is given more room or leaves the plain ones.
    for _ in 0..4 * c.functions.len() + 8 {
        crate::clock::check();
        let read: BTreeSet<usize> = public.iter().map(|(i, _)| *i).collect();
        let all = c.functions.iter().enumerate();
        let written = all.filter(|(i, _)| !read.contains(i));
        let names = written.map(|(_, f)| f.name.as_str());
        let events = c.events.iter().filter_map(|e| e.split('(').next());
        let taken: BTreeSet<&str> = names.chain(events).chain(["_original"]).collect();
        let layout = layout(c, &taken, &public);
        let stands = |i: &usize| {
            let inside = matches!(c.functions[*i].kind, FnKind::Internal | FnKind::Orphan);
            inside || settled.plain.contains(i) || read.contains(i)
        };
        /* No helper is kept as code behind a header here, as the checked file keeps
        them. The machine that runs such a helper lays its stack far up in memory,
        which costs more gas than a block holds. A helper that cannot stay text takes
        its callers with it into the code of the whole contract, which runs as it did. */
        let text = Plain {
            functions: &settled.plain,
            layout: &layout,
            public: &read,
            clean: printable(c).iter().all(stands),
            relaxed: &settled.relaxed,
            drafted: true,
            packed: &settled.packed,
            called: &Called::default(),
            bridged: &BTreeMap::new(),
            paid: &settled.paid,
            notes: &settled.notes,
            numbered: &settled.numbered,
        };
        let draft = compose(c, name, &shape, Some(&text));
        if c.refused == Refused::LeftAsText {
            let faults = sema::faults(&draft.text);
            let only_deep = !faults.is_empty()
                && faults.iter().all(|f| {
                    f.message == "Stack too deep."
                        && draft
                            .spans
                            .iter()
                            .find(|(from, to, _)| *from <= f.span.from && f.span.from < *to)
                            .is_some_and(|(_, _, i)| c.functions[*i].kind == FnKind::Internal)
                });
            let mut ignored = Vec::new();
            if only_deep && eased(&draft, &faults, &mut settled, &mut ignored) {
                continue;
            }
            return draft.text;
        }
        let faults = sema::faults(&draft.text);
        let texts = first.get_or_insert_with(|| {
            let own = |(_, _, i): &(usize, usize, usize)| headed(&draft, *i);
            let shown = draft.spans.iter().filter(|span| own(span));
            shown
                .map(|(_, _, i)| (*i, text_of(c, &draft, *i)))
                .collect()
        });
        let mut failed = unsound(c, &draft, &layout.text, &read, &settled);
        if faults.is_empty() && failed.is_empty() {
            if !draft.text.contains(CODE_GOES_HERE) {
                return with_reading_notes(draft.text);
            }
            // A helper only functions kept as code call is no longer written out. What it
            // was given to read is still shown, as theirs is.
            let written = |i: &usize| draft.spans.iter().any(|(_, _, at)| at == i);
            let inside = |i: &usize| c.functions[*i].kind == FnKind::Internal;
            let lost = texts.iter().filter(|(i, _)| inside(i) && !written(i));
            let lost: Vec<(usize, String)> = lost
                .filter(|(i, _)| !settled.notes.contains_key(*i))
                .map(|(i, text)| (*i, noted(UNCALLED, text)))
                .collect();
            if !lost.is_empty() {
                settled.notes.extend(lost);
                continue;
            }
            let own = version(c).filter(|_| shape.own_version);
            let code = unshadowed(&own_translation(c, own), &declared_names(&draft.text));
            let whole = draft.text.replacen(CODE_GOES_HERE, &code, 1);
            let kept = settled.notes.len();
            let noted = with_code_noted(whole, kept, settled.plain.len() + kept);
            return with_reading_notes(noted);
        }
        let mended = eased(&draft, &faults, &mut settled, &mut failed);
        if trace {
            let said: Vec<&str> = faults.iter().take(4).map(|f| f.message.as_str()).collect();
            let plain = settled.plain.len();
            eprintln!("{} faults, {plain} plain: {said:?}", faults.len());
        }
        // A fault that is in no function is in what they share: first the variables
        // that were declared public, then the events.
        if left(c, &draft, failed, &mut settled) || mended {
            continue;
        }
        if !public.is_empty() {
            public.clear();
        } else if shape.events {
            shape.events = false;
        } else {
            break;
        }
    }
    all_as_code(c, name)
}

fn unwrapped(text: &str) -> &str {
    let inner = uncast(text);
    match inner == text {
        true => text,
        false => unwrapped(inner),
    }
}

/* What a compiler writes for a public variable that holds a struct: a function that
returns every member in order, each in its own type. A member that is a mapping or a
list is left out by the compiler, so a struct with one is not taken for this. */
fn struct_getter<'a>(c: &'a Contract, f: &Function, line: &str) -> Option<&'a str> {
    let listed = line.strip_prefix("return (")?.strip_suffix(");")?;
    let parts: Vec<&str> = abi::split_top(listed).into_iter().map(str::trim).collect();
    let first = unwrapped(parts.first()?);
    let name = &first[..first.find('[')?];
    let v = c.storage.iter().find(|v| v.name == name)?;
    let mut held = name.to_string();
    for p in &f.params {
        held.push_str(&format!("[{}]", p.name));
    }
    let mut members: Vec<_> = v.members.iter().collect();
    members.sort_by_key(|m| m.offset);
    let mut expected: Vec<(String, &str)> = Vec::new();
    for m in members {
        if m.holds_many() {
            return None;
        }
        let mut fields: Vec<_> = m.fields.iter().collect();
        fields.sort_by_key(|f| f.offset);
        expected.extend(fields.iter().map(|f| (f.name.clone(), f.ty.as_str())));
        expected.extend(fields.is_empty().then(|| (m.name.clone(), m.ty.as_str())));
    }
    let read = |part: &str| {
        let mut text = unwrapped(part).to_string();
        for p in &f.params {
            let cast = format!("[{}({})]", p.ty, p.name);
            text = text.replace(&cast, &format!("[{}]", p.name));
        }
        text
    };
    let same =
        parts.len() == expected.len()
            && parts.len() == f.returns.len()
            && parts.len() > 1
            && parts.iter().zip(&expected).zip(&f.returns).all(
                |((part, (member, ty)), returned)| {
                    read(part) == format!("{held}.{member}") && ty == returned
                },
            );
    same.then_some(v.name.as_str())
}

// The variable a function returns and does nothing else, read under the function's own
// arguments in their order.
fn getter<'a>(c: &'a Contract, f: &Function) -> Option<&'a str> {
    // The compiler names the function it writes after the variable, so only a function
    // whose own name gives its selector can be handed over.
    let named = f.signature.is_some() && header(f, &Shape::default(), true).is_some();
    if !named || f.inlined || f.mutability != Mutability::View {
        return None;
    }
    let code = f.code.lines().map(str::trim);
    // A compiler writes these two tests itself, at the top of every function it makes.
    let its_own = |l: &&str| {
        let sized = [
            "require(msg.data.length - 4 >= ",
            "require(msg.data.length >= ",
        ];
        *l == "require(msg.value == 0);" || sized.iter().any(|test| l.starts_with(test))
    };
    let lines: Vec<&str> = code.filter(|l| !l.is_empty() && !its_own(l)).collect();
    let [line] = lines.as_slice() else {
        return None;
    };
    if let Some(held) = struct_getter(c, f, line) {
        return Some(held);
    }
    let shown = one_value(line);
    let value = uncast(shown.strip_prefix("return ")?.strip_suffix(';')?);
    let (name, mut rest) = value.split_at(value.find('[').unwrap_or(value.len()));
    for p in &f.params {
        let (index, after) = rest.strip_prefix('[')?.split_once(']')?;
        if uncast(index) != p.name {
            return None;
        }
        rest = after;
    }
    let plain = c.storage.iter().filter(|v| v.members.is_empty());
    let mut held = plain.flat_map(|v| {
        let fields = v.fields.iter().map(|f| (f.name.as_str(), f.ty.as_str()));
        fields.chain(
            v.fields
                .is_empty()
                .then_some((v.name.as_str(), v.ty.as_str())),
        )
    });
    /* The compiler works the selector out from the types the variable is read under,
    and gives the value back in the variable's own type. A variable kept under another
    type would answer another selector, or give back bytes the function cut off. */
    let asked: Vec<&str> = f.params.iter().map(|p| p.ty.as_str()).collect();
    let (found, ty) = held.find(|(n, _)| rest.is_empty() && *n == name)?;
    let (under, value) = read_under(ty);
    (under == asked && f.returns == [value]).then_some(found)
}

// The types a public variable takes before it gives its value, which are the keys of
// its mappings and a number for each list, and then the type of the value.
fn read_under(ty: &str) -> (Vec<&str>, &str) {
    let mut under = Vec::new();
    let mut rest = ty;
    loop {
        let mapping = rest
            .strip_prefix("mapping(")
            .and_then(|r| r.strip_suffix(')'));
        if let Some((key, value)) = mapping.and_then(|inner| inner.split_once(" => ")) {
            under.push(key);
            rest = value;
        } else if let Some(element) = rest.strip_suffix("[]") {
            under.push("uint256");
            rest = element;
        } else {
            return (under, rest);
        }
    }
}

/* The exact file with every function the printer's own text can stand in for written
out as plain Solidity. A function is written out only while the file still builds and
the function still does what the bytecode does. Whatever fails either test goes back
to the exact translation, and so does everything that calls it. */
#[cfg(feature = "rpc")]
pub fn raised_file(c: &Contract, runs: usize) -> Result<Output, String> {
    let framed = c.functions.iter().any(|f| f.framed.is_some());
    let whole = framed.then(|| in_whole_words(c));
    let c = whole.as_ref().unwrap_or(c);
    let floor = exact_file(c, runs)?;
    /* The exact file may have had to drop the names of the events to be built at all.
    A plain function logs by name, so the events are declared for it where the file
    still builds with them, and left out as before where no function is kept that way. */
    if !floor.shape.events {
        let named = raised_as(c, runs, &floor, true)?;
        if let Some(kept) = named.filter(|out| !out.plain.is_empty()) {
            return Ok(kept);
        }
    }
    Ok(raised_as(c, runs, &floor, false)?.unwrap_or(floor))
}

#[cfg(feature = "rpc")]
fn raised_as(
    c: &Contract,
    runs: usize,
    floor: &Output,
    events: bool,
) -> Result<Option<Output>, String> {
    use crate::check;
    let trace = std::env::var_os("EVMDEC_RAISE_TRACE").is_some();
    let trace_text = std::env::var("EVMDEC_RAISE_TRACE").is_ok_and(|v| v == "2");
    let mut public = getters(c);
    let mut shape = floor.shape.clone();
    shape.events |= events;
    let mut plain = printable(c);
    let callers = |of: usize| {
        let pc = c.functions[of].pc;
        let calling = c
            .functions
            .iter()
            .enumerate()
            .filter(move |(_, f)| f.calls.contains(&pc));
        calling.map(|(i, _)| i)
    };
    let mut depth = runs;
    let relaxed: BTreeMap<usize, Reach> = BTreeMap::new();
    let mut packed: BTreeSet<usize> = BTreeSet::new();
    let mut mends = Mends::new();
    let mut bridges: BTreeMap<usize, Bridge> = BTreeMap::new();
    let mut tried: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for _ in 0..48 {
        crate::clock::check();
        let read: BTreeSet<usize> = public.iter().map(|(i, _)| *i).collect();
        let written = c
            .functions
            .iter()
            .enumerate()
            .filter(|(i, _)| !read.contains(i));
        let names = written.map(|(_, f)| f.name.as_str());
        let events = c.events.iter().filter_map(|e| e.split('(').next());
        let taken: BTreeSet<&str> = names.chain(events).chain(["_original"]).collect();
        let layout = layout(c, &taken, &public);
        let written = Plain {
            functions: &plain,
            layout: &layout,
            public: &read,
            clean: false,
            relaxed: &relaxed,
            drafted: false,
            packed: &packed,
            called: &Called::default(),
            bridged: &bridges,
            paid: &BTreeSet::new(),
            notes: &BTreeMap::new(),
            numbered: &BTreeSet::new(),
        };
        let mut draft = mended(compose(c, NAME, &shape, Some(&written)), &mends);
        if draft.spans.is_empty() && read.is_empty() {
            break;
        }
        let mut failed: Vec<usize> = Vec::new();
        let mut asked = 0;
        let compiled = loop {
            let refusal = match crate::solc::compile_with(&draft.text, false) {
                Err(refusal) if asked < CONVERSIONS => refusal,
                done => break done,
            };
            match converting(&draft, &refusal.errors, &mut mends) {
                Some(better) => draft = better,
                None => break Err(refusal),
            }
            asked += 1;
        };
        match compiled {
            Err(refusal) => {
                let within = |at: &usize| {
                    let span = draft
                        .spans
                        .iter()
                        .find(|(from, to, _)| from <= at && at < to);
                    span.map(|(_, _, i)| *i)
                };
                failed.extend(refusal.places.iter().filter_map(within));
                if trace {
                    let named: Vec<&str> = failed
                        .iter()
                        .map(|i| c.functions[*i].name.as_str())
                        .collect();
                    eprintln!("refused in {named:?}: {}", refusal.message);
                    let shown = draft
                        .spans
                        .iter()
                        .find(|(_, _, i)| failed.first() == Some(i));
                    if let Some((from, to, _)) = shown.filter(|_| trace_text) {
                        eprintln!("{}", &draft.text[*from..*to]);
                    }
                }
                let deep = refusal.message.contains("Stack too deep");
                if failed.first().is_some_and(|i| deep && packed.insert(*i)) {
                    continue;
                }
                /* The compiler gives no place for an error it meets in code it writes
                itself, as for a call with more values than it can reach. The function
                that makes it write that code is found by leaving out half of them at a
                time. A function left out takes its callers with it, so the one found
                may be a callee of the one at fault, and the search then runs again. */
                if failed.is_empty() && refusal.places.is_empty() {
                    let mut suspects: Vec<usize> = draft.spans.iter().map(|(_, _, i)| *i).collect();
                    suspects.sort_unstable();
                    suspects.dedup();
                    while suspects.len() > 1 {
                        let (first, rest) = suspects.split_at(suspects.len() / 2);
                        let (mut without, mut gone) = (plain.clone(), first.to_vec());
                        while let Some(i) = gone.pop() {
                            if without.remove(&i) {
                                gone.extend(callers(i));
                            }
                        }
                        let trial = Plain {
                            functions: &without,
                            layout: &layout,
                            public: &read,
                            clean: false,
                            relaxed: &relaxed,
                            drafted: false,
                            packed: &packed,
                            called: &Called::default(),
                            bridged: &bridges,
                            paid: &BTreeSet::new(),
                            notes: &BTreeMap::new(),
                            numbered: &BTreeSet::new(),
                        };
                        let text = mended(compose(c, NAME, &shape, Some(&trial)), &mends).text;
                        let unplaced = |r: &crate::solc::Refusal| r.places.is_empty();
                        let still =
                            crate::solc::compile_with(&text, false).is_err_and(|r| unplaced(&r));
                        suspects = match still {
                            true => rest.to_vec(),
                            false => first.to_vec(),
                        };
                    }
                    if let Some(found) = suspects.first().filter(|_| trace) {
                        eprintln!(
                            "an error with no place is laid to {}",
                            c.functions[*found].name
                        );
                    }
                    failed.extend(suspects);
                }
                // An error outside every function is in what they all share. The public
                // variables are the part of that which can be taken back.
                if failed.is_empty() && public.is_empty() {
                    break;
                }
                if failed.is_empty() {
                    public.clear();
                    continue;
                }
            }
            Ok(built) => {
                let built = built.into_iter().next().ok_or("nothing was built")?;
                let mut named: Vec<(u32, String)> = built.signatures.clone().into_iter().collect();
                named.sort();
                let spans = draft.spans.iter().map(|(_, _, i)| *i);
                let whole: BTreeSet<u32> = spans
                    .chain(read.iter().copied())
                    .filter_map(|i| selector(&c.functions[i]))
                    .collect();
                let mut entries = check::entries(c, &named);
                for e in &mut entries {
                    e.loose =
                        version(c).is_none() && e.selector.is_some_and(|s| whole.contains(&s));
                }
                let report = check::compare(&c.info.runtime, &built.runtime, &entries, depth);
                let chosen = |text: &Option<String>| {
                    text.as_deref()
                        .and_then(|t| u32::from_str_radix(&t[2..], 16).ok())
                };
                for differing in report.functions.iter().filter(|f| f.differs.is_some()) {
                    let Some(s) = chosen(&differing.selector) else {
                        continue;
                    };
                    let index = c.functions.iter().position(|f| selector(f) == Some(s));
                    if trace {
                        let why = differing.differs.as_deref().unwrap_or("");
                        eprintln!("{} differs: {why}", differing.signature);
                        let calls = index.map(|i| c.functions[i].calls.clone());
                        let called = |i: &usize| {
                            let helper = calls
                                .as_ref()
                                .is_some_and(|v| v.contains(&c.functions[*i].pc));
                            helper || selector(&c.functions[*i]) == Some(s)
                        };
                        let shown = draft.spans.iter().filter(|(_, _, i)| called(i));
                        for (from, to, _) in shown.filter(|_| trace_text) {
                            eprintln!("{}", &draft.text[*from..*to]);
                        }
                    }
                    if index.is_some_and(|i| read.contains(&i)) {
                        public.retain(|(i, _)| Some(*i) != index);
                        failed.push(usize::MAX);
                        continue;
                    }
                    // A selector no function of the original has was made by the compiler
                    // for a public variable.
                    if index.is_none() && !public.is_empty() {
                        public.clear();
                        failed.push(usize::MAX);
                        continue;
                    }
                    let shown = draft.spans.iter().find(|(_, _, i)| Some(*i) == index);
                    if let Some((from, to, _)) = shown.filter(|_| trace) {
                        eprintln!("{}", &draft.text[*from..*to]);
                    }
                    match index.filter(|i| plain.contains(i)) {
                        /* A function that does not do what the code does may be right
                        itself and call a helper whose text is not. Its helpers are kept
                        as code once, and it is tried again before it is given up. */
                        Some(i) => {
                            let texts = helpers(c, &plain, vec![i]);
                            let coded: Vec<(usize, Bridge)> = texts
                                .iter()
                                .filter_map(|h| Some((*h, bridge(c, *h)?)))
                                .collect();
                            match !tried.contains_key(&i) && !coded.is_empty() {
                                true => {
                                    tried.insert(i, coded.iter().map(|(h, _)| *h).collect());
                                    for (h, kept) in coded {
                                        plain.remove(&h);
                                        bridges.insert(h, kept);
                                    }
                                    failed.push(usize::MAX);
                                }
                                // Helpers kept as code for nothing are text again, unless
                                // another function was tried with them.
                                false => {
                                    let lent = tried.insert(i, Vec::new()).unwrap_or_default();
                                    let others: BTreeSet<usize> =
                                        tried.values().flatten().copied().collect();
                                    for h in lent.into_iter().filter(|h| !others.contains(h)) {
                                        bridges.remove(&h);
                                        plain.insert(h);
                                    }
                                    failed.push(i);
                                }
                            }
                        }
                        None if built.signatures.contains_key(&s) => {
                            shape.outside.insert(s);
                            failed.push(usize::MAX);
                        }
                        None => {}
                    }
                }
                // A file that came through the quick comparison is put through a longer
                // one before it is given out.
                if failed.is_empty() && depth == runs {
                    depth = 4 * runs;
                    continue;
                }
                if failed.is_empty() {
                    let externals = draft.spans.iter().map(|(_, _, i)| &c.functions[*i]);
                    let named = externals.filter(|f| f.kind == FnKind::External);
                    let getters = read.iter().map(|i| &c.functions[*i]);
                    let names: Vec<String> = named.chain(getters).map(|f| f.name.clone()).collect();
                    let within = |i: usize| {
                        read.contains(&i) || draft.spans.iter().any(|(_, _, at)| *at == i)
                    };
                    let external = |f: &Function| f.kind == FnKind::External && !f.inlined;
                    let all = c.functions.iter().enumerate();
                    let every = all.filter(|(_, f)| external(f)).all(|(i, _)| within(i));
                    let whole = Plain {
                        functions: &plain,
                        layout: &layout,
                        public: &read,
                        clean: true,
                        relaxed: &relaxed,
                        drafted: false,
                        packed: &packed,
                        called: &Called::default(),
                        bridged: &bridges,
                        paid: &BTreeSet::new(),
                        notes: &BTreeMap::new(),
                        numbered: &BTreeSet::new(),
                    };
                    let clean =
                        every.then(|| mended(compose(c, NAME, &shape, Some(&whole)), &mends));
                    let tried = clean.and_then(|draft| {
                        let built = crate::solc::compile_with(&draft.text, false).ok()?;
                        let built = built.into_iter().next()?;
                        let report =
                            check::compare(&c.info.runtime, &built.runtime, &entries, depth);
                        report.equal().then_some((draft, built, report))
                    });
                    let (draft, built, report) = tried.unwrap_or((draft, built, report));
                    let coded = bridges.keys().map(|i| c.functions[*i].name.clone());
                    let stands =
                        |name: &String| draft.text.contains(&format!("    function {name}("));
                    let kept: Vec<String> = coded.filter(stands).collect();
                    return Ok(Some(Output {
                        source: draft.text,
                        compiler: built.compiler,
                        report,
                        headers: built.signatures.len(),
                        refused: floor.refused.clone(),
                        plain: names,
                        kept,
                        shape,
                    }));
                }
            }
        }
        while let Some(i) = failed.pop() {
            // A helper that cannot stay text stays as its code, and takes no caller with it.
            let kept = (i != usize::MAX && plain.contains(&i) && !bridges.contains_key(&i))
                .then(|| bridge(c, i))
                .flatten();
            if let Some(kept) = kept {
                plain.remove(&i);
                bridges.insert(i, kept);
                if trace {
                    eprintln!("{} is kept as its code", c.functions[i].name);
                }
                continue;
            }
            if i != usize::MAX && plain.remove(&i) {
                if trace {
                    for caller in callers(i).filter(|caller| plain.contains(caller)) {
                        let (fell, with) = (&c.functions[caller].name, &c.functions[i].name);
                        eprintln!("{fell} falls with {with}");
                    }
                }
                failed.extend(callers(i));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_left_as_code_keeps_its_text_above_it() {
        let text = "    function f() external {\n        mem[0] = 1;\n    }\n";
        let why = refusal("Undeclared identifier.", "mem");
        assert_eq!(
            why,
            "A compiler would refuse this text: Undeclared identifier, at `mem`"
        );
        let note = noted(&why, text);
        let lines: Vec<&str> = note.lines().collect();
        assert!(lines[0].ends_with("refuse this text: Undeclared identifier, at `mem`."));
        assert_eq!(lines[1], "    //     function f() external {");
        assert_eq!(lines[3], "    //     }");
        assert!(
            lines.iter().all(|line| line.starts_with("    // ")),
            "{note}"
        );
        assert_eq!(
            sema::faults(&format!("contract C {{\n{note}}}\n")),
            Vec::new()
        );
    }

    #[test]
    fn a_function_that_reads_ether_it_refuses_says_so_itself() {
        let head = "    function f(uint256 a) external view returns (uint256) {\n".to_string();
        let body = "        return msg.value + a;\n".to_string();
        let (paid, text) = taking_value(head.clone(), body.clone(), true);
        assert_eq!(
            paid,
            "    function f(uint256 a) external payable returns (uint256) {\n"
        );
        assert_eq!(text, format!("        require(msg.value == 0);\n{body}"));
        assert_eq!(
            taking_value(head.clone(), body.clone(), false),
            (head, body.clone())
        );
        let takes = "    function g() external payable {\n".to_string();
        assert_eq!(
            taking_value(takes.clone(), body.clone(), true),
            (takes, body)
        );
    }

    #[test]
    fn a_file_that_keeps_code_says_so_at_its_top() {
        let file = "// SPDX-License-Identifier: UNLICENSED\npragma solidity 0.8.26;\n\ncontract \
                    Contract {\n}\n";
        let noted = with_code_noted(file.to_string(), 2, 9);
        assert!(
            noted.contains("\n// 2 of 9 functions are kept as the code"),
            "{noted}"
        );
        assert!(noted.contains("without the optimizer"), "{noted}");
        assert!(noted.ends_with("\ncontract Contract {\n}\n"), "{noted}");
        assert_eq!(sema::faults(&noted), Vec::new());
    }

    #[test]
    fn a_name_of_the_assembly_gives_way_to_one_the_contract_declares() {
        let helper =
            "    function _copy(uint256 to) private pure {\n        assembly {\n            \
                      let last := to\n            mstore(last, 1)\n        }\n    }\n";
        let contract = "contract C {\n    uint256 public last;\n    function last_() external {}\n";
        let declared = declared_names(contract);
        assert!(declared.contains("last") && declared.contains("last_"));
        let written = unshadowed(helper, &declared);
        assert!(written.contains("let last__ := to") && written.contains("mstore(last__, 1)"));
        assert!(written.starts_with("    function _copy(uint256 to) private pure {"));
        let file = format!("pragma solidity 0.8.26;\n{contract}{written}}}\n");
        assert_eq!(sema::faults(&file), Vec::new());
        assert_eq!(unshadowed(helper, &BTreeSet::new()), helper);
    }

    #[test]
    fn a_file_says_at_its_top_what_was_worked_out_and_not_read() {
        let file = "// SPDX-License-Identifier: UNLICENSED\npragma solidity 0.8.26;\n\ncontract \
                    Contract {\n    uint256 stor_3;\n    address public owner;\n    event \
                    Event_01b7c780(bytes32 indexed, uint256) anonymous;\n\n    // selector \
                    0x12345678 (unknown signature, argument types worked out from use)\n    \
                    function func_12345678(uint256 arg0) external returns (uint256) {\n        \
                    return stor_3 + arg0;\n    }\n}\n";
        let noted = with_reading_notes(file.to_string());
        for said in [
            "// - Functions with no known signature (1) go by their selectors",
            "// - A type a function gives back is the one its code cuts the value to",
            "// - A variable named `stor_N` is the one at slot N.",
            "// - Events known only by their first topic (1) go by it",
        ] {
            assert!(noted.contains(said), "{said}: {noted}");
        }
        assert_eq!(sema::faults(&noted), Vec::new());
        let known = "// SPDX-License-Identifier: UNLICENSED\npragma solidity 0.8.26;\n\ncontract \
                     Contract {\n    address public owner;\n}\n";
        assert_eq!(with_reading_notes(known.to_string()), known);
    }

    #[test]
    fn a_slot_worked_out_as_the_code_runs_is_read_and_written_as_the_code_does() {
        let text = "        stor[arg0 + 1] = stor[arg0] - 1;\n        tstor_0 = 1;\n        \
                    require(tstor_0 != prev_tstor_0);\n        v1 = stor[arg0][v2];";
        let want = "        _sstore(arg0 + 1, _sload(arg0) - 1);\n        _tstore(0, 1);\n        \
                    require(_tload(0) != prev_tstor_0);\n        v1 = stor[arg0][v2];";
        assert_eq!(through_slots(text, false, ""), want);
        let whole = "        uint256 prev_stor_0 = stor_0;\n        stor_0x3a = stor_5 + stor_0_1;";
        let read =
            "        uint256 prev_stor_0 = _sload(0);\n        _sstore(0x3a, stor_5 + stor_0_1);";
        assert_eq!(through_slots(whole, false, "    uint256 stor_5;\n"), read);
        let called = "        (ok, ) = stor[v1 + 6].call(\"\");";
        let whole = "        (ok, ) = _sload(v1 + 6).call(\"\");";
        assert_eq!(through_slots(called, true, ""), whole);
    }

    #[test]
    fn a_block_tested_or_written_before_it_is_taken_is_taken_first() {
        let line = |text: &str| format!("        {text}");
        let tested = vec![
            line("if ((ptr2 > type(uint64).max || ptr2 < ptr1)) _panic(0x41);"),
            line("mem[ptr1:+32] = msg.data[4:+32];"),
            line("ptr1 = _free(); _take(ptr1 + 64);"),
            line("return ptr1;"),
        ];
        let want = vec![
            line("ptr1 = _free(); _take(ptr1 + 64);"),
            line("if ((ptr1 + 64 > type(uint64).max || ptr1 + 64 < ptr1)) _panic(0x41);"),
            line("_copy_calldata(ptr1, 4, 32);"),
            line("return ptr1;"),
        ];
        assert_eq!(without_scratch_before_taking(tested), want);
        // An end that is worked out between the first line and the taking is not known
        // as the lines start, so the block stays where the code takes it.
        let late = vec![
            line("mem[ptr1] = 5;"),
            line("v1 = f(ptr1);"),
            line("ptr1 = _free(); _take(ptr1 + v1);"),
        ];
        let kept = unplaced_blocks_refused(without_scratch_before_taking(late.clone()));
        assert_eq!(kept[2], line("ptr1 = mem[64];"));
        assert_eq!(
            raw_write("mem[0x80] = v1;").as_deref(),
            Some("_store(0x80, v1);")
        );
        let zeros = "mem[ptr1:+64] = address(this).code[address(this).code.length:+64];";
        let filled = "_copy_calldata(ptr1, msg.data.length, 64);";
        assert_eq!(raw_write(zeros).as_deref(), Some(filled));
        assert_eq!(
            raw_write("mem[ptr1:+64] = address(this).code[5:+64];"),
            None
        );
    }

    #[test]
    fn a_conversion_the_compiler_asks_for_is_stated() {
        let wanted = "Type uint256 is not implicitly convertible to expected type address.";
        assert_eq!(
            asked(wanted, "_memory(0xc0)").as_deref(),
            Some("address(uint160(_memory(0xc0)))")
        );
        let declared = asked(wanted, "address to = v1 + 1");
        assert_eq!(
            declared.as_deref(),
            Some("address to = address(uint160(v1 + 1))")
        );
        let given = "Invalid type for argument in function call. Invalid implicit conversion \
                     from bool to uint256 requested.";
        assert_eq!(asked(given, "a < b").as_deref(), Some("((a < b) ? 1 : 0)"));
        let shifted = "Built-in binary operator >> cannot be applied to types address and \
                       int_const 160. Arithmetic operations on addresses are not supported.";
        assert_eq!(
            asked(shifted, "to >> 160").as_deref(),
            Some("uint256(uint160(to)) >> 160")
        );
        let member =
            "Member \"code\" not found or not visible after argument-dependent lookup in uint256.";
        assert_eq!(
            asked(member, "v1.code").as_deref(),
            Some("address(uint160(v1)).code")
        );
        let signed = "Built-in binary operator < cannot be applied to types int256 and uint256.";
        assert_eq!(asked(signed, "a < b"), None);
        assert_eq!(asked("Undeclared identifier.", "v1"), None);
    }

    #[test]
    fn a_conversion_is_made_in_its_function_and_kept_for_the_next_draft() {
        let text = "contract C {\n    function f() {\n        a = b;\n    }\n}\n".to_string();
        let (from, to) = (
            text.find("    function").unwrap(),
            text.rfind("}\n").unwrap(),
        );
        let draft = Draft {
            text,
            spans: vec![(from, to, 7)],
        };
        let at = draft.text.find("b;").unwrap();
        let said = "Type uint256 is not implicitly convertible to expected type address.";
        let mut mends = Mends::new();
        let errors = [(at, at + 1, said.to_string())];
        let better = converting(&draft, &errors, &mut mends).unwrap();
        assert!(better.text.contains("        a = address(uint160(b));\n"));
        assert_eq!(
            better.spans,
            vec![(from, to + "address(uint160())".len(), 7)]
        );
        assert_eq!(mended(draft, &mends).text, better.text);
        // Outside every function nothing is changed.
        let outside = [(2, 3, said.to_string())];
        assert!(converting(&better, &outside, &mut mends).is_none());
    }

    #[test]
    fn the_code_a_text_reads_is_kept_from_the_first_place_it_reads() {
        let out = "        _code(0x80, v1 << 5, 3, 32);\n        v2 = _coded(v1, 2);";
        let kept = own_code(out, &[0xaa, 0xbb, 0xcc, 0xdd]);
        assert!(
            kept.contains("bytes private constant _CODE = hex\"ccdd\";"),
            "{kept}"
        );
        assert!(kept.contains("if lt(from, 2) {"));
        assert_eq!(own_code("        v2 = _decoded(v1, 2);", &[1, 2, 3]), "");
    }

    #[test]
    fn a_copy_through_the_copying_contract_is_a_call_to_its_address() {
        let text = "        success_2 = identity.staticcall(_range(0x80, 32));";
        let want = "        (success_2, ) = address(4).staticcall(_range(0x80, 32));";
        assert_eq!(copies_called(text), want);
    }

    #[test]
    fn untested_arithmetic_inside_a_line_is_worked_out_ahead_of_it() {
        let mixed = "        emit Sent(\"a(b)\", unchecked(x - 20), y + 1);";
        let want = "        uint256 u3_0;\n        unchecked { u3_0 = x - 20; }\n        \
                    emit Sent(\"a(b)\", u3_0, y + 1);";
        assert_eq!(unchecked_ahead(mixed, 3).as_deref(), Some(want));
        let tested = "        if (unchecked(a + b) < c) {";
        assert!(unchecked_ahead(tested, 0).is_some_and(|out| out.ends_with("if (u0_0 < c) {")));
        // A part that may never be reached is not worked out before it is known to be.
        assert_eq!(
            unchecked_ahead("        x = a != 0 && unchecked(b / a) > c;", 0),
            None
        );
        assert_eq!(
            unchecked_ahead("        while (i < unchecked(n - 1)) {", 0),
            None
        );
    }

    #[test]
    fn a_header_the_compiler_finds_wrong_says_what_the_function_needs() {
        let text = "contract C {\n    function f() private pure returns (uint256) {\n        \
                    return total;\n    }\n}\n"
            .to_string();
        let body = text.find("        return").unwrap();
        let draft = Draft {
            text,
            spans: vec![(body, body + 22, 0)],
        };
        let reads = "Function declared as pure, but this expression (potentially) reads from the \
                     environment or state and thus requires \"view\".";
        let mut mends = Mends::new();
        let at = draft.text.find("total").unwrap();
        let better = converting(&draft, &[(at, at + 5, reads.to_string())], &mut mends).unwrap();
        assert!(better
            .text
            .contains("function f() private view returns (uint256) {"));
        let writes = "Function cannot be declared as view because this expression (potentially) \
                      modifies the state.";
        let at = better.text.find("total").unwrap();
        let free = converting(&better, &[(at, at + 5, writes.to_string())], &mut mends).unwrap();
        assert!(free
            .text
            .contains("function f() private returns (uint256) {"));
        assert_eq!(mended(draft, &mends).text, free.text);
    }

    #[test]
    fn data_laid_out_for_what_a_function_gives_back_is_named_as_it_starts() {
        let line = |text: &str| format!("        {text}");
        let laid = vec![
            line("_store(ptr2, 32);"),
            line("_store(ptr2 + 32, v1);"),
            line("_return(ptr2, 64);"),
        ];
        let named = scratch_taken_for_its_call(laid, &|_| false);
        assert_eq!(named[0], line("ptr2 = _free();"));
        assert_eq!(named[3], line("_take(ptr2 + (64));"));
        assert_eq!(named[4], line("_return(ptr2, 64);"));
    }

    #[test]
    fn a_test_of_where_a_block_ends_names_the_end_its_taking_states() {
        let line = |text: &str| format!("        {text}");
        let tested = vec![
            line("ptr2 = _free(); _take(ptr2 + 96); _store(ptr2, 36);"),
            line("if ((ptr3 > type(uint64).max || ptr3 < ptr2)) _panic(0x41);"),
        ];
        let stated = ends_stated(tested.clone());
        let want = "if ((ptr2 + 96 > type(uint64).max || ptr2 + 96 < ptr2)) _panic(0x41);";
        assert_eq!(stated[1], line(want));
        let mut taken = tested;
        taken.push(line("ptr3 = _free(); _take(ptr3 + 32);"));
        assert_eq!(ends_stated(taken.clone()), taken);
    }

    #[test]
    fn a_number_one_digit_off_an_address_is_written_as_a_number() {
        let long = "x * 0x29d9dc38563c32e5c2f6dc192ee70ef65f9978af3";
        assert_eq!(
            checksummed(long),
            "x * 0x0029d9dc38563c32e5c2f6dc192ee70ef65f9978af3"
        );
    }

    #[test]
    fn a_call_with_every_test_a_compiler_writes_is_made_by_name() {
        let handed_on =
            "assembly { returndatacopy(0, 0, returndatasize()) revert(0, returndatasize()) }";
        let call = "(success_1, returned_1) = token.staticcall(abi.encodeWithSignature(";
        let failure = format!("        if (!success_1) {{\n            {handed_on}\n        }}");
        let text = format!(
            "        require(token.code.length != 0);\n        {call}\"owner()\"));\n{failure}\n        \
             require(_returndatasize() >= 32);\n        \
             require(_word(returned_1, 0) == address(uint160(_word(returned_1, 0))));\n        \
             return address(uint160(_word(returned_1, 0)));"
        );
        let called = Called::default();
        let taken = BTreeSet::from(["owner"]);
        assert_eq!(
            typed_calls(&text, taken, true, &called),
            "        require(token.code.length != 0);\n        \
             address owner2 = IToken(token).owner();\n        return owner2;"
        );
        assert_eq!(
            interfaces_declared(&called),
            "interface IToken {\n    function owner() external view returns (address);\n}\n\n"
        );
        let untested = format!(
            "        {call}\"owner()\"));\n{failure}\n        return _word(returned_1, 0);"
        );
        let called = Called::default();
        assert_eq!(
            typed_calls(&untested, BTreeSet::new(), true, &called),
            untested
        );
    }

    #[test]
    fn a_copy_that_is_only_handed_on_or_read_back_whole_is_written() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let forwarded = "(success_1, ) = to.delegatecall(msg.data);\n\
             mem[0:+_returndatasize()] = returndata[0:+_returndatasize()];\n\
             if (!success_1) {\n    _revert(0x0, _returndatasize());\n}\n\
             _return(0x0, _returndatasize());";
        let written = copies_kept(lines(forwarded));
        assert_eq!(written[1], "_copy_returned(0, 0, _returndatasize());");
        let read_after = forwarded.replace("_return(0x0", "v1 = _memory(0);\n_return(0x0");
        assert_eq!(copies_kept(lines(&read_after)), lines(&read_after));
        let hashed = "ptr1 = _free();\n\
             mem[ptr1:+msg.data.length] = msg.data[0:+msg.data.length];\n\
             _take(ptr1 + (msg.data.length));\n\
             v1 = keccak256(_range(ptr1, msg.data.length));";
        assert_eq!(copies_kept(lines(hashed)), ["v1 = keccak256(msg.data);"]);
    }

    #[test]
    fn code_two_branches_share_is_written_after_them() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let jumped = "if (a == 0) {\nL1f:\n    b = 1;\n    return;\n} else {\n    \
             if (c) {\n        revert();\n    } else {\n        d = 2;\n        goto L1f;\n    }\n}";
        let after = "if (a != 0) {\n    if (c) {\n        revert();\n    } else {\n        \
             d = 2;\n    }\n}\nb = 1;\nreturn;";
        assert_eq!(shared_tails(lines(jumped)), lines(after));
        let led = jumped.replace("L1f:", "    f = 4;\nL1f:");
        let after = "if (a == 0) {\n    f = 4;\n} else {\n    if (c) {\n        revert();\n    \
             } else {\n        d = 2;\n    }\n}\nb = 1;\nreturn;";
        assert_eq!(shared_tails(lines(&led)), lines(after));
        let deep = "if (a) {\n    if (b) {\n        return;\n    } else {\n        g = 5;\n    L2a:\n        \
             h = 6;\n    }\n} else {\n    d = 2;\n    goto L2a;\n}\ni = 7;";
        let after = "if (a) {\n    if (b) {\n        return;\n    } else {\n        g = 5;\n    }\n} else {\n    \
             d = 2;\n}\nh = 6;\ni = 7;";
        assert_eq!(shared_tails(lines(deep)), lines(after));
        let beside = deep.replace("        return;", "        j = 8;");
        assert_eq!(shared_tails(lines(&beside)), lines(&beside));
        let twice = "if (a) {\nL3b:\n    h = 6;\n} else {\n    if (b) {\n        d = 2;\n        goto L3b;\n    \
             } else {\n        goto L3b;\n    }\n}";
        let after = "if (!a) {\n    if (b) {\n        d = 2;\n    }\n}\nh = 6;";
        assert_eq!(shared_tails(lines(twice)), lines(after));
        let falls = jumped.replace("revert();", "e = 3;");
        assert_eq!(shared_tails(lines(&falls)), lines(&falls));
        assert_eq!(negated("a < b && c"), "!(a < b && c)");
        assert_eq!(negated("!(f(a))"), "f(a)");
        assert_eq!(negated("!(ok)"), "ok");
    }

    #[test]
    fn a_test_of_the_caller_two_functions_open_with_is_a_modifier() {
        let test = "        require(msg.sender == _owner, \"no\");\n";
        let one = format!(
            "    function a() external returns (uint256) {{\n{test}        return 1;\n    }}\n\n"
        );
        let two = format!(
            "    function b() external {{\n        unchecked {{\n    {test}        }}\n    }}\n\n"
        );
        let other = "    function c() external {\n        require(msg.sender == admin);\n    }\n\n";
        let mut out = format!("{one}{two}{other}");
        let mut spans = [(0, one.len(), 0), (one.len(), one.len() + two.len(), 1)];
        let declared = with_modifiers(&mut out, &mut spans);
        assert!(declared
            .starts_with("    modifier onlyOwner() {\n        require(msg.sender == _owner"));
        assert!(out.starts_with(
            "    function a() external onlyOwner returns (uint256) {\n        return 1;"
        ));
        assert!(
            out.contains("    function b() external onlyOwner {\n        unchecked {\n        }\n")
        );
        assert!(out.ends_with(other) && out[spans[1].0..spans[1].1] != two);
    }

    #[test]
    fn the_body_only_one_function_calls_is_written_in_that_function() {
        let function =
            "    function pay(address to, uint256 arg1) external view returns (bool) {\n        \
             bool ret_1_0;\n        ret_1_0 = func_0x1f(to, msg.sender, arg1 + 1);\n        \
             return ret_1_0;\n    }\n\n";
        let helper = "    function func_0x1f(address arg0, address arg1, uint256 arg2) internal onlyOwner returns (bool) {\n        \
             balances[arg0] = arg2;\n        return arg1 == arg0;\n    }\n\n";
        let mut out = format!("{function}{helper}");
        let mut spans = vec![(0, function.len(), 0), (function.len(), out.len(), 1)];
        wrappers_filled(&mut out, &mut spans);
        assert_eq!(
            out,
            "    function pay(address to, uint256 arg1) external onlyOwner returns (bool) {\n        \
             uint256 arg2 = arg1 + 1;\n        balances[to] = arg2;\n        \
             return msg.sender == to;\n    }\n\n"
        );
        assert_eq!(spans.iter().map(|s| s.2).collect::<Vec<_>>(), [0, 1]);
        let twice = format!("{function}{helper}    function f() external {{\n        func_0x1f(a, b, 1);\n    }}\n\n");
        let mut kept = twice.clone();
        wrappers_filled(&mut kept, &mut spans.clone());
        assert_eq!(kept, twice);
    }

    #[test]
    fn a_lock_set_and_set_back_around_two_functions_is_a_modifier() {
        let pay = "    function pay() external returns (bool) {\n        bool v1;\n        \
             require(lock == 1, \"LOCKED\");\n        lock = 0;\n        if (a) {\n            \
             v1 = true;\n            lock = 1;\n            return v1;\n        } else {\n            \
             revert();\n        }\n    }\n\n";
        let skim = "    function skim() external onlyOwner {\n        require(lock == 1, \"LOCKED\");\n        \
             lock = 0;\n        b = 2;\n        lock = 1;\n    }\n\n";
        let open =
            "    function leak() external {\n        require(lock == 1, \"LOCKED\");\n        \
             lock = 0;\n        if (a) {\n            lock = 1;\n        }\n    }\n\n";
        let mut out = format!("{pay}{skim}{open}");
        let ends = [pay.len(), pay.len() + skim.len(), out.len()];
        let mut spans = [
            (0, ends[0], 0),
            (ends[0], ends[1], 1),
            (ends[1], ends[2], 2),
        ];
        let declared = with_locks(&mut out, &mut spans);
        assert_eq!(
            declared,
            "    modifier nonReentrant() {\n        require(lock == 1, \"LOCKED\");\n        \
             lock = 0;\n        _;\n        lock = 1;\n    }\n\n"
        );
        let pay = "    function pay() external nonReentrant returns (bool) {\n        bool v1;\n        \
             if (a) {\n            v1 = true;\n            return v1;\n        } else {\n            \
             revert();\n        }\n    }\n\n";
        let skim =
            "    function skim() external onlyOwner nonReentrant {\n        b = 2;\n    }\n\n";
        assert_eq!(out, format!("{pay}{skim}{open}"));
    }

    #[test]
    fn a_variable_at_a_hashed_place_is_read_and_written_through_two_functions() {
        let hashed = [("implementation", "0x36", "address")];
        let text = "        implementation = to;\n        emit Upgraded(implementation);";
        let through = through_accessors(text, &hashed);
        assert_eq!(
            through,
            "        _set_implementation(to);\n        emit Upgraded(_implementation());"
        );
        let written = accessors(&through, &hashed);
        assert!(
            written.contains("function _implementation() private view returns (address value) {")
        );
        assert!(written
            .contains("value := and(sload(0x36), 0xffffffffffffffffffffffffffffffffffffffff)"));
        assert!(written.contains("function _set_implementation(address value) private {"));
    }

    #[test]
    fn an_array_with_no_length_is_read_and_written_by_its_elements() {
        let text =
            "        coins[i] = balances[coins[i + 1]] + rates[i];\n        return _coins[i];";
        assert_eq!(
            through_items(text, &["coins", "balances"]),
            "        _put(coins, i, _item(balances, _item(coins, i + 1)) + rates[i]);\n        return _coins[i];"
        );
    }

    #[test]
    fn a_length_moved_by_one_around_the_last_element_is_a_push_or_a_pop() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let grown = lines(
            "    uint256 prev = list.length;\n    list.length = prev + 1;\n    \
             if (prev >= list.length) _panic(0x32);\n    list[prev] = who;\n    \
             index[who] = list.length;",
        );
        assert_eq!(
            pushed(grown),
            lines("    list.push(who);\n    index[who] = list.length;")
        );
        // Code built since 0.8 makes the step in a way that wraps, as its own `push` does.
        let wrapping = lines(
            "    uint256 prev = list.length;\n    list.length = unchecked(prev + 1);\n    \
             list[prev] = who;",
        );
        assert_eq!(pushed(wrapping), lines("    list.push(who);"));
        let read_after = lines(
            "    uint256 prev = list.length;\n    list.length = prev + 1;\n    \
             list[prev] = who;\n    at[who] = prev;",
        );
        assert_eq!(
            pushed(read_after),
            lines("    uint256 prev = list.length;\n    list.push(who);\n    at[who] = prev;")
        );
        let shrunk = lines(
            "    if (list.length == 0) _panic(0x31);\n    \
             if (list.length - 1 >= list.length) _panic(0x32);\n    \
             list[list.length - 1] = 0;\n    list.length = list.length - 1;",
        );
        assert_eq!(pushed(shrunk), lines("    list.pop();"));
        // With no test for an empty list, the old code wraps where `pop` would fail.
        let untested = lines("    list[list.length - 1] = 0;\n    list.length = list.length - 1;");
        assert_eq!(pushed(untested.clone()), untested);
    }

    #[test]
    fn a_variable_is_renamed_and_a_call_or_a_member_of_that_name_is_not() {
        let names = [("balanceOf".to_string(), "_balanceOf".to_string())];
        let text = "balanceOf[a] = token.balanceOf(b) + balanceOf (c); require(x, \"balanceOf\");";
        let want = "_balanceOf[a] = token.balanceOf(b) + balanceOf (c); require(x, \"balanceOf\");";
        assert_eq!(renamed(text, &names), want);
    }

    #[test]
    fn an_address_gets_the_case_its_hash_gives() {
        let lower = "x = 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2 + 0xff;";
        let mixed = "x = 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2 + 0xff;";
        assert_eq!(checksummed(lower), mixed);
    }

    #[test]
    fn a_write_to_memory_goes_when_nothing_reads_its_block() {
        let line = |text: &str| format!("        {text}");
        let fed = vec![
            line("ptr1 = memory(\"2\");"),
            line("mem[ptr2 + 64:+32] = mem[ptr1 + 32:+32];"),
        ];
        let mut dead = fed.clone();
        dead.push(line("return \"2\";"));
        assert_eq!(without_dead_stores(dead), vec![line("return \"2\";")]);
        let mut read = fed.clone();
        read.push(line("v1 = mem[ptr2 + 64];"));
        assert_eq!(without_dead_stores(read.clone()), read);
        let mut other = fed.clone();
        other.extend([line("mem[ptr3] = 7;"), line("v1 = mem[ptr3] + mem[arg0];")]);
        assert_eq!(without_dead_stores(other.clone()), other[2..].to_vec());
    }

    #[test]
    fn a_string_put_in_memory_becomes_the_string() {
        let line = |text: &str| format!("        {text}");
        let block = vec![line("ptr1 = memory(\"overflow\");"), line("f(a, ptr1);")];
        assert_eq!(
            held_strings(block)[0],
            line("ptr1 = _pointer(\"overflow\");")
        );
        let words = vec![
            line("mem[ptr2] = 5;"),
            line("mem[ptr2 + 32:+5] = \"short\";"),
            line("f(a, ptr2);"),
        ];
        let want = vec![line("ptr2 = _pointer(\"short\");"), line("f(a, ptr2);")];
        assert_eq!(held_strings(words), want);
        let longer = vec![
            line("mem[ptr3] = 9;"),
            line("mem[ptr3 + 32:+5] = \"short\";"),
        ];
        assert_eq!(held_strings(longer.clone()), longer);
        let taken = vec![
            line("ptr4 = _free(); _take(ptr4 + 64);"),
            line("_store(ptr4, 5);"),
            line("mem[ptr4 + 32:+5] = \"short\";"),
        ];
        assert_eq!(held_strings(taken), [line("ptr4 = _pointer(\"short\");")]);
    }

    #[test]
    fn an_event_known_by_its_topic_is_declared_anonymous() {
        let known = "Transfer(address indexed, address indexed, uint256)";
        assert_eq!(declared(known).as_deref(), Some(known));
        let unknown = "Event_01b7c780(uint256 indexed, uint256); // topic0 0x01b7";
        let want = "Event_01b7c780(bytes32 indexed, uint256 indexed, uint256) anonymous";
        assert_eq!(declared(unknown).as_deref(), Some(want));
    }

    #[test]
    fn data_a_call_gave_back_is_kept_only_where_it_is_read() {
        let text = "(success_1, returned_1) = a.call(x);\n(success_2, returned_2) = b.call(y);\nv = _word(returned_2, 0);";
        let want = "(success_1, ) = a.call(x);\n(success_2, returned_2) = b.call(y);\nv = _word(returned_2, 0);";
        assert_eq!(unused_answers(text), want);
    }

    #[test]
    fn a_cast_comes_off_only_when_it_wraps_the_whole_value() {
        assert_eq!(uncast("address(account)"), "account");
        assert_eq!(uncast("uint8(a) + uint8(b)"), "uint8(a) + uint8(b)");
        assert_eq!(uncast("balanceOf(account)"), "balanceOf(account)");
    }

    #[test]
    fn a_power_of_a_power_is_wrapped_at_every_level() {
        let nested = "_wrapping_exp(_wrapping_exp(a, b), c)";
        assert_eq!(wrapping("(a ** b) ** c"), nested);
        assert_eq!(
            wrapping("a ** b ** c"),
            "_wrapping_exp(a, _wrapping_exp(b, c))"
        );
        let line = "if (unchecked(unchecked(a ** b) ** c) > 0 && x) {";
        assert_eq!(wrapping_calls(line), format!("if ({nested} > 0 && x) {{"));
    }

    #[test]
    fn a_place_summed_on_a_block_lies_in_it_and_one_read_from_it_does_not() {
        for place in ["ptr1 + 64", "arg1 + (ptr1 + 96)"] {
            assert!(summed_on(place, "ptr1"), "{place}");
        }
        for place in ["_memory(ptr1) + 292", "(a + b) * ptr1", "ptr12 + 4"] {
            assert!(!summed_on(place, "ptr1"), "{place}");
        }
    }

    #[test]
    fn a_block_written_after_memory_was_taken_unnamed_is_not_named() {
        let line = |code: &str| format!("        {code}");
        let taken = vec![
            line("_take(v2);"),
            line("mem[ptr1] = a;"),
            line("x = mem[ptr1];"),
        ];
        let named = untaken_blocks_named(taken.clone(), &|_| false);
        assert_eq!(named, taken);
        let free = vec![line("mem[ptr1] = a;"), line("x = mem[ptr1];")];
        let named = untaken_blocks_named(free, &|_| false);
        assert_eq!(named[0], line("ptr1 = _free();"));
    }

    #[test]
    fn a_tuple_is_written_as_the_struct_declared_for_it() {
        let types = [
            "(address,uint256)[]",
            "uint256",
            "(uint256,(address,uint256)[])",
        ];
        let tuples = tuples_in(types.into_iter());
        assert_eq!(
            tuples,
            ["(address,uint256)", "(uint256,(address,uint256)[])"]
        );
        let listed = struct_typed("(address,uint256)[]", &tuples);
        assert_eq!(listed.as_deref(), Some("Tuple1[]"));
        // The struct a text names is declared, and so is one it is made of.
        let declared = tuples_declared(&tuples, "function f(Tuple2 calldata a) external {");
        let both = "    struct Tuple1 { address f0; uint256 f1; }\n    \
                    struct Tuple2 { uint256 f0; Tuple1[] f1; }\n\n";
        assert_eq!(declared, both);
        assert_eq!(
            tuples_declared(&tuples, "function f(uint256 a) external {"),
            ""
        );
    }

    #[test]
    fn an_argument_held_under_a_number_its_type_holds_is_held() {
        let text =
            |test: &str| format!("    function f(uint8 a) external {{\n        {test}\n    }}");
        let a = Param {
            index: 0,
            ty: "uint8".to_string(),
            name: "a".to_string(),
        };
        assert!(held_by_its_range(&text("require(a < 4);"), &a));
        // The code takes 256 and more, which a header would turn away.
        assert!(!held_by_its_range(&text("require(a < 1000);"), &a));
        assert!(!held_by_its_range(&text("require(b < 4);"), &a));
        let late = text("total = b;\n        require(a < 4);");
        assert!(!held_by_its_range(&late, &a));
    }

    #[test]
    fn a_declaration_before_the_tests_of_the_arguments_makes_none_late() {
        let early = "    function f(uint8 a, uint8 b) external {\n        uint256 v1;\n        \
                     require(a == uint8(a));\n        require(b == uint8(b));\n        \
                     v1 = a + b;\n    }";
        assert!(!tests_an_argument_late(early), "{early}");
        let late = "    function f(uint8 a, uint8 b) external {\n        \
                    require(a == uint8(a));\n        total = a;\n        \
                    require(b == uint8(b));\n    }";
        assert!(tests_an_argument_late(late), "{late}");
    }

    #[test]
    fn memory_by_number_stands_only_where_nothing_else_is_laid_in_it() {
        let function = |params: &str, lines: &[&str]| {
            let body: String = lines.iter().map(|l| format!("        {l}\n")).collect();
            format!("    function f({params}) external returns (bytes memory) {{\n{body}    }}\n")
        };
        let helper = |name: &str| name == "func_0x10";
        let plain = [
            "require(a <= 16, \"too many\");",
            "_take(0xc0);",
            "_store(0x80, func_0x10(a));",
            "_return(0x80, 64);",
        ];
        let kept = function("uint256 a", &plain);
        assert!(layout_kept(&kept, &helper), "{kept}");
        let refused: [(&str, &[&str]); 5] = [
            // The compiler copies an argument held in memory to where free memory starts.
            ("bytes memory a", &plain),
            (
                "uint256 a",
                &["_store(0x80, uint256(keccak256(abi.encode(a))));"],
            ),
            ("uint256 a", &["_store(0x80, func_0x20(a));"]),
            ("uint256 a", &["bytes memory kept;", "_store(0x80, a);"]),
            (
                "uint256[] calldata a",
                &["if (_calldata(_calldata(4) + 4) > type(uint64).max) _panic(0x41);"],
            ),
        ];
        for (params, lines) in refused {
            let text = function(params, lines);
            assert!(!layout_kept(&text, &helper), "{text}");
        }
    }

    #[test]
    fn a_copy_as_long_as_the_call_says_is_kept_though_nothing_reads_it() {
        let line = |code: &str| format!("        {code}");
        let filled = vec![
            line("ptr1 = _free(); _take(ptr1 + (a << 5) + 32);"),
            line("_store(ptr1, a);"),
            line("_copy_calldata(ptr1 + 32, msg.data.length, a << 5);"),
            line("return a;"),
        ];
        assert_eq!(without_unread_blocks(filled.clone()), filled);
        let fixed = vec![
            line("ptr1 = _free(); _take(ptr1 + 64);"),
            line("_copy_calldata(ptr1, 4, 64);"),
            line("return a;"),
        ];
        assert_eq!(without_unread_blocks(fixed), vec![line("return a;")]);
    }

    #[test]
    fn a_write_a_hash_a_log_or_a_new_contract_reads_is_kept() {
        let line = |code: &str| format!("        {code}");
        for reader in [
            "x = uint256(_keccak(0x0, 32));",
            "_log1(0x0, 32, t);",
            "made = _create(msg.value, 0x0, 32);",
            "_copy(ptr1, 0x0, 32);",
        ] {
            let lines = vec![line("mem[0x0] = 7;"), line(reader)];
            assert_eq!(without_dead_stores(lines.clone()), lines, "{reader}");
        }
        // The word a byte is taken from is a value, and no place in memory.
        let unread = vec![line("mem[0x0] = 7;"), line("x = _byte(31, 0);")];
        assert_eq!(without_dead_stores(unread), vec![line("x = _byte(31, 0);")]);
    }

    #[test]
    fn an_argument_takes_as_many_words_of_the_head_as_it_has_fixed_parts() {
        let words = [
            ("uint256", 1),
            ("bytes", 1),
            ("uint256[]", 1),
            ("uint256[3]", 3),
            ("uint256[2][3]", 6),
            ("(address,uint256,uint64,bool)", 4),
            ("(uint256,uint256[])", 1),
            ("(uint256,uint256)[2]", 4),
        ];
        for (ty, head) in words {
            assert_eq!(head_words(ty), head, "{ty}");
        }
    }

    #[test]
    fn a_read_that_may_reach_the_selector_is_given_the_one_the_code_saw() {
        for reads in [
            "x = _calldata(_calldata(4));",
            "x = _calldata(arg0);",
            "x = _calldata(unchecked(_calldata(4) + 4));",
            "x = _calldata(3);",
        ] {
            assert!(reads_before_the_arguments(reads), "{reads}");
        }
        for past in [
            "x = _calldata(4) + _calldata(36);",
            "_copy_calldata(a, b, c);",
        ] {
            assert!(!reads_before_the_arguments(past), "{past}");
        }
        let read = read_as_called(&[(0x00a7_029b, 0x1122_3344)]);
        assert!(
            read.contains("if (msg.sig == 0x00a7029b) return 0x11223344;"),
            "{read}"
        );
    }

    #[test]
    fn a_block_first_written_in_a_loop_is_not_named() {
        let looped = vec![
            "        while (v1 < 3) {".to_string(),
            "            mem[ptr1] = v1;".to_string(),
            "            v2 = mem[ptr1];".to_string(),
            "        }".to_string(),
        ];
        let named = untaken_blocks_named(looped.clone(), &|_| false);
        assert_eq!(named, looped);
    }

    #[test]
    fn a_block_behind_one_that_was_only_written_is_not_named() {
        let line = |code: &str| format!("        {code}");
        // Both would be named at the one start of free memory, and be one block.
        let two = vec![
            line("mem[ptr1] = a;"),
            line("mem[ptr2] = b;"),
            line("x = mem[ptr1] + mem[ptr2];"),
        ];
        let named = untaken_blocks_named(two, &|_| false);
        assert!(!named.contains(&line("ptr2 = _free();")), "{named:?}");
        // Behind a block that was taken, free memory starts where this one does.
        let behind = vec![
            line("ptr1 = _free(); _take(ptr1 + 64);"),
            line("_store(ptr1, a);"),
            line("mem[ptr2] = b;"),
            line("x = mem[ptr2];"),
        ];
        let named = untaken_blocks_named(behind, &|_| false);
        assert!(named.contains(&line("ptr2 = _free();")), "{named:?}");
    }

    #[test]
    fn the_selector_of_a_failure_is_read_in_one_call() {
        let line = |code: &str| format!("        {code}");
        let copy = line("mem[0:+4] = returndata[0:+4];");
        let read = vec![copy.clone(), line("v1 = _memory(0x0) >> 224;")];
        assert_eq!(
            failure_selector_read(read),
            vec![line("v1 = _returned_selector();")]
        );
        let tested = vec![copy.clone(), line("if (_memory(0x0) >> 224 == 5) {")];
        assert_eq!(
            failure_selector_read(tested),
            vec![line("if (_returned_selector() == 5) {")]
        );
        // Something worked out before the read could use the word the copy wrote.
        let late = vec![copy, line("v1 = a[b] + (_memory(0x0) >> 224);")];
        assert_eq!(failure_selector_read(late.clone()), late);
    }

    #[test]
    fn a_sum_under_a_shift_is_wrapped_inside_the_sum_around_it() {
        let line = "while (i < unchecked(base + (unchecked(n + 31) >> 5))) {";
        let wrapped = "while (i < _wrapping_add(base, _wrapping_add(n, 31) >> 5)) {";
        assert_eq!(wrapping_calls(line), wrapped);
    }

    #[test]
    fn a_statement_is_unchecked_only_when_all_its_sums_are() {
        let all = unchecked_statement("    x = unchecked(a + b);");
        assert_eq!(all, "    unchecked { x = (a + b); }");
        let declared = unchecked_statement("    uint256 t1 = unchecked(a - 1);");
        assert_eq!(declared, "    uint256 t1;\n    unchecked { t1 = (a - 1); }");
        let mixed = "    x = unchecked(a + b) + c;";
        assert_eq!(unchecked_statement(mixed), mixed);
        let placed = unchecked_statement("    _store(ptr1 + 32, unchecked(a + b));");
        assert_eq!(placed, "    unchecked { _store(ptr1 + 32, (a + b)); }");
        let tested = "    _store(ptr1 + 32, unchecked(a + b) + c);";
        assert_eq!(unchecked_statement(tested), tested);
    }

    #[test]
    fn data_laid_out_for_a_call_before_its_block_is_taken_is_left_out() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let scratch = "mem[ptr2 + 4] = a;\nok = t.call(abi.encode(a));\nptr2 = _free(); _take(ptr2 + 64);\n_store(ptr2, b);\nf(ptr2);";
        let want = "ok = t.call(abi.encode(a));\nptr2 = _free(); _take(ptr2 + 64);\n_store(ptr2, b);\nf(ptr2);";
        assert_eq!(
            without_scratch_before_taking(lines(scratch)).join("\n"),
            want
        );
        let outside = "if (c) {\n    ptr2 = _free(); _take(ptr2 + 64);\n}\nf(ptr2);";
        let kept = unplaced_blocks_refused(without_scratch_before_taking(lines(outside)));
        let kept = kept.join("\n");
        assert!(kept.contains("ptr2 = mem[64];"), "{kept}");
        let each = "if (c) {\n    ptr2 = _free(); _take(ptr2 + 64);\n    f(ptr2);\n} else {\n    ptr2 = _free(); _take(ptr2 + 64);\n    g(ptr2);\n}";
        assert_eq!(without_scratch_before_taking(lines(each)).join("\n"), each);
    }

    #[test]
    fn data_laid_out_for_a_call_is_taken_as_the_call_is_made() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let laid = "_store(ptr1, a);\n_copy(ptr1 + 36, b + 32, _memory(b));\n(ok, ) = t.call(_range(ptr1, _memory(b) + 36));";
        let want = "ptr1 = _free();\n_store(ptr1, a);\n_copy(ptr1 + 36, b + 32, _memory(b));\n_take(ptr1 + (_memory(b) + 36));\n(ok, ) = t.call(_range(ptr1, _memory(b) + 36));";
        let taken = scratch_taken_for_its_call(lines(laid), &|_| false);
        assert_eq!(taken.join("\n"), want);
        let busy = laid.replace(
            "_copy(ptr1 + 36",
            "x = keccak256(abi.encode(a));\n_copy(ptr1 + 36",
        );
        let kept = scratch_taken_for_its_call(lines(&busy), &|_| false);
        assert_eq!(kept.join("\n"), busy);
    }

    #[test]
    fn the_values_a_long_function_declares_move_into_one_struct() {
        let body = "        uint256 v1;\n        bool ok;\n        uint256 ptr1;\n        \
                    assembly { ptr1 := a }\n        v1 = f(ptr1);\n        \
                    uint256 t1 = v1 + 1;\n        ok = t1 > v1;\n";
        let (kept, text) = locals_in_memory("g", body).unwrap();
        let fields = "        uint256 v1;\n        bool ok;\n        uint256 t1;\n";
        assert_eq!(kept, format!("    struct Locals_g {{\n{fields}    }}\n\n"));
        let want = "        Locals_g memory m;\n        uint256 ptr1;\n        \
                    assembly { ptr1 := a }\n        m.v1 = f(ptr1);\n        \
                    m.t1 = m.v1 + 1;\n        m.ok = m.t1 > m.v1;\n";
        assert_eq!(text, want);
        assert!(locals_in_memory("g", "        return a;\n").is_none());
    }

    #[test]
    fn an_argument_the_body_takes_from_memory_is_declared_in_memory() {
        let head = "function f(address a, bytes calldata arg1) external";
        let body = "        assembly { ptr1 := arg1 }\n        g(a, ptr1);\n";
        let want = "function f(address a, bytes memory arg1) external";
        assert_eq!(held_in_memory(head, body), want);
        assert_eq!(held_in_memory(head, "        g(a, 128);\n"), head);
    }

    #[test]
    fn an_address_returned_as_an_array_is_handed_back_as_one() {
        let returns = ["uint256[]".to_string()];
        let declared = "        uint256 ptr1;\n";
        let text = returned_as_declared(&returns, declared, "        return ptr1;");
        assert_eq!(text, "        return _words(ptr1);");
    }

    #[test]
    fn a_value_is_declared_in_the_block_that_gives_it() {
        let body =
            "        if (a) {\n            x = 1;\n            f(x);\n        }\n        y = 2;";
        let declared = "        uint256 x;\n        uint256 y;\n";
        let want = "        uint256 y;\n        if (a) {\n            uint256 x;\n            x = 1;\n            f(x);\n        }\n        y = 2;";
        assert_eq!(placed(body, declared), want);
        let read_after = "        if (a) {\n            x = 1;\n        }\n        f(x);";
        let top = format!("        uint256 x;\n{read_after}");
        assert_eq!(placed(read_after, "        uint256 x;\n"), top);
    }

    #[test]
    fn an_answer_copied_to_memory_is_read_as_the_data_the_call_gave() {
        let text = "(success_1, returned_1) = t.call(x);
if (_returndatasize() == 0) {
    v1 = 96;
} else {
    mem[ptr3] = _returndatasize();
    mem[ptr3 + 32:+_returndatasize()] = returndata[0:+_returndatasize()];
    v1 = ptr3;
}
require(_memory(v1) >= 32);
v2 = _memory(v1 + 32) != 0;";
        let lines: Vec<String> = text.lines().map(str::to_string).collect();
        let want = "(success_1, returned_1) = t.call(x);
require(returned_1.length >= 32);
v2 = _word(returned_1, 0) != 0;";
        assert_eq!(answers_kept(lines.clone()).join("\n"), want);
        let taken = text
            .replace(
                "    mem[ptr3] = _returndatasize();",
                "    ptr3 = _free(); _take(ptr3 + 64);\n    _store(ptr3, _returndatasize());",
            )
            .replace(
                "    mem[ptr3 + 32:+_returndatasize()] = returndata[0:+_returndatasize()];",
                "    _copy_returned(ptr3 + 32, 0x0, _returndatasize());",
            );
        let lines_taken: Vec<String> = taken.lines().map(str::to_string).collect();
        assert_eq!(answers_kept(lines_taken).join("\n"), want);
        let mut handed = lines.clone();
        handed.push("f(v1);".to_string());
        let kept = answers_kept(handed).join("\n");
        assert!(kept.contains("\nv1 = _place(returned_1);\n"), "{kept}");
        assert!(kept.ends_with("f(v1);"), "{kept}");
    }

    #[test]
    fn a_write_to_memory_just_before_a_failure_is_left_out() {
        let text = "mem[ptr1] = a;\nx = 1;\nmem[ptr1 + 4] = 32;\nmem[ptr1 + 68:+2] = \"no\";\nrevert(\"no\");";
        let lines: Vec<String> = text.lines().map(str::to_string).collect();
        let want = "mem[ptr1] = a;\nx = 1;\nrevert(\"no\");";
        assert_eq!(without_writes_before_failure(lines).join("\n"), want);
    }

    #[test]
    fn a_block_taken_and_written_but_never_read_is_left_out() {
        let text = "ptr1 = _free(); _take(ptr1 + 96);\n_store(ptr1, 3);\n_store(ptr1 + 32, a);\nptr2 = _free(); _take(ptr2 + 32);\n_store(ptr2, b);\nf(ptr2);";
        let lines: Vec<String> = text.lines().map(str::to_string).collect();
        let want = "ptr2 = _free(); _take(ptr2 + 32);\n_store(ptr2, b);\nf(ptr2);";
        assert_eq!(without_unread_blocks(lines).join("\n"), want);
    }

    #[test]
    fn a_decoder_test_is_told_from_a_test_the_author_wrote() {
        assert!(decoder_test("require(_calldata(4) <= type(uint64).max);"));
        assert!(decoder_test(
            "require(!(_calldata(36) + 36 + v1 > msg.data.length));"
        ));
        assert!(!decoder_test("require(v1 <= type(uint64).max);"));
        let fits = "require(_calldata(4) + 4 + (_calldata(_calldata(4) + 4) << 5) + 32 <= msg.data.length);";
        assert!(decoder_test(fits));
        assert!(decoder_test("require(msg.data.length >= 36);"));
        assert!(!decoder_test("require(_calldata(_calldata(4) + 4) <= 8);"));
        assert!(!decoder_test("require(amount <= msg.data.length);"));
    }

    #[test]
    fn a_named_error_is_declared_and_an_unnamed_one_is_not() {
        let text = "revert Unauthorized();\n_fail(abi.encodeWithSelector(bytes4(0x12345678)));";
        assert_eq!(errors_declared(text), "", "a name the printer never gave");
        crate::sigs::failure_printed("Unauthorized()");
        assert_eq!(errors_declared(text), "    error Unauthorized();\n\n");
    }

    #[test]
    fn brackets_come_off_one_returned_value_only() {
        assert_eq!(one_value("    return (a[b(c)]);"), "    return a[b(c)];");
        assert_eq!(one_value("    return (a, b);"), "    return (a, b);");
        assert_eq!(one_value("    return (a) + (b);"), "    return (a) + (b);");
    }

    #[test]
    fn by_slot_checks_only_inside_square_brackets() {
        let layout = "    uint256[] stor_5;\n";
        let c = crate::decompile::decompile(&[0x00], &crate::decompile::Options::default());
        let ok = "    function f(uint256 a) external {\n        stor_5[prev] = a;\n        uint256 x = a << 5;\n    }";
        assert_eq!(kept_another_way(&c, layout, ok), None);
        let scaled = "    function f(uint256 i) external view returns (uint256) {\n        return stor_5[i * 2 + 1];\n    }";
        assert_eq!(kept_another_way(&c, layout, scaled), Some(BY_SLOT));
    }

    #[test]
    fn pop_folds_three_line_solc_0815_assert_06_and_indexed_lists() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let solc0815 = lines(
            "    if (stor_0.length == 0) _panic(0x31);\n    \
             stor_0[stor_0.length - 1] = 0;\n    \
             stor_0.length = stor_0.length - 1;",
        );
        assert_eq!(pushed(solc0815), lines("    stor_0.pop();"));
        let solc06 = lines(
            "    assert(stor_0.length != 0);\n    \
             stor_0[stor_0.length - 1] = 0;\n    \
             stor_0.length = stor_0.length - 1;",
        );
        assert_eq!(pushed(solc06), lines("    stor_0.pop();"));
        let mapped_push = lines(
            "    uint256 prev = perUser[msg.sender].length;\n    \
             perUser[msg.sender].length = unchecked(prev + 1);\n    \
             perUser[msg.sender][prev] = val;",
        );
        assert_eq!(
            pushed(mapped_push),
            lines("    perUser[msg.sender].push(val);")
        );
        let mapped_pop = lines(
            "    if (perUser[msg.sender].length == 0) _panic(0x31);\n    \
             perUser[msg.sender][perUser[msg.sender].length - 1] = 0;\n    \
             perUser[msg.sender].length = perUser[msg.sender].length - 1;",
        );
        assert_eq!(pushed(mapped_pop), lines("    perUser[msg.sender].pop();"));
    }

    #[test]
    fn non_ptr_slice_writes_before_return_lower_through_raw_write() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let ir_ret = "        mem[0x0] = 32;\n        mem[0x20] = ret_1_0;\n        \
                      mem[0x40:+ret_1_0] = mem[0xa0:+ret_1_0];\n        \
                      _store(unchecked(ret_1_0 + 64), 0);\n        \
                      _return(0x0, unchecked(ret_1_0 + 64));";
        let got = copies_kept(lines(ir_ret));
        assert_eq!(got[0], "        _store(0x0, 32);");
        assert_eq!(got[1], "        _store(0x20, ret_1_0);");
        assert_eq!(got[2], "        _copy(0x40, 0xa0, ret_1_0);");
    }

    #[test]
    fn untaken_block_lifts_over_sibling_branches_and_loop_scratch_is_taken() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let branched = "        if (a == 0) {\n            mem[ptr1:+arg1] = msg.data[arg0:+arg1];\n            \
                        return uint256(_keccak(ptr1, arg1)) == 0;\n        } else {\n            \
                        mem[ptr1] = 1;\n            return uint256(_keccak(ptr1, 32)) == 1;\n        }";
        let lifted = untaken_blocks_named(lines(branched), &|_| false);
        assert_eq!(lifted[0], "        ptr1 = _free();");
        assert!(lifted
            .iter()
            .any(|l| l.contains("_copy_calldata(ptr1, arg0, arg1);")));
        assert!(lifted.iter().any(|l| l.contains("_store(ptr1, 1);")));

        let loop_scratch = "        ptr1 = _free(); _take(ptr1 + 64);\n        \
                            while (i < n) {\n            \
                            ret_1_0 = f(ptr3);\n            \
                            (ok, ) = t.delegatecall(_range(ptr3, ret_1_0 - ptr3));\n            \
                            if (x == 0) {\n                v = 96;\n            } else {\n                \
                            ptr3 = _free(); _take(ptr3 + 64);\n                _store(ptr3, 1);\n            \
                            }\n        }";
        let taken = scratch_taken_for_its_call(lines(loop_scratch), &|name| name == "f");
        assert!(
            taken.iter().any(|l| l.trim() == "ptr3 = _free();"),
            "{taken:?}"
        );
        assert!(
            taken
                .iter()
                .any(|l| l.trim() == "_take(ptr3 + (ret_1_0 - ptr3));"),
            "{taken:?}"
        );
        assert!(unplaced(&taken, "ptr3").is_empty(), "{taken:?}");
    }

    #[test]
    fn raw_string_bit_twiddling_and_vyper_maps_lower_to_sload_and_sstore() {
        let mut c = crate::decompile::decompile(&[0x00], &crate::decompile::Options::default());
        c.storage.push(crate::decompile::StorageVar {
            slot: "0x6".to_string(),
            name: "stor_6".to_string(),
            ty: "string".to_string(),
            reads: 1,
            writes: 1,
            fixed_array: false,
            fields: Vec::new(),
            members: Vec::new(),
        });
        c.storage.push(crate::decompile::StorageVar {
            slot: "0x2".to_string(),
            name: "stor_2".to_string(),
            ty: "mapping(address => uint256)".to_string(),
            reads: 1,
            writes: 1,
            fixed_array: false,
            fields: Vec::new(),
            members: Vec::new(),
        });
        let f = c.functions[0].clone();
        let renamed_vars = vec![
            ("stor_6".to_string(), "name".to_string()),
            ("stor_2".to_string(), "balances".to_string()),
        ];
        let raw_str =
            "        if (name & 63 == 62) {\n            name[0] = name & 0xff00;\n            \
                       name = 65;\n        }\n        uint256 prev = name;\n        return name;";
        let lowered = through_raw_strings(&c, &f, &renamed_vars, raw_str);
        assert!(lowered.contains("if (_sload(6) & 63 == 62)"), "{lowered}");
        assert!(lowered.contains("_sstore(0x"), "{lowered}");
        assert!(lowered.contains("_sstore(6, 65);"), "{lowered}");
        assert!(lowered.contains("uint256 prev = _sload(6);"), "{lowered}");
        assert!(lowered.ends_with("return name;"), "{lowered}");

        let vyper = "        balances[msg.sender] = balances[msg.sender] + msg.value;";
        let vlower = through_vyper_maps(&c, &f, &renamed_vars, vyper);
        let slot = "uint256(keccak256(abi.encode(uint256(2), msg.sender)))";
        assert_eq!(
            vlower,
            format!("        _sstore({slot}, _sload({slot}) + msg.value);")
        );
    }

    #[test]
    fn stack_too_deep_in_draft_queues_packed_retry_without_immediate_failure() {
        let text = "contract C {\n    function f(uint256 a) external {\n        uint256 x = a;\n    }\n}\n".to_string();
        let from = text.find("    function").unwrap();
        let to = text.rfind("    }\n").unwrap() + 6;
        let draft = Draft {
            text: text.clone(),
            spans: vec![(from, to, 0)],
        };
        let a_at = text.find("a)").unwrap();
        let x_at = text.find("x =").unwrap();
        let faults = vec![
            sema::Fault {
                span: syntax::Span {
                    from: a_at,
                    to: a_at + 1,
                },
                message: "Stack too deep.".to_string(),
                needs: None,
            },
            sema::Fault {
                span: syntax::Span {
                    from: x_at,
                    to: x_at + 1,
                },
                message: "Stack too deep.".to_string(),
                needs: None,
            },
        ];
        let mut settled = Settled::default();
        let mut failed = Vec::new();
        assert!(eased(&draft, &faults, &mut settled, &mut failed));
        assert!(settled.packed.contains(&0));
        assert!(
            failed.is_empty(),
            "same-round duplicates must not fail: {failed:?}"
        );
        assert!(!eased(&draft, &faults, &mut settled, &mut failed));
        assert!(!failed.is_empty());
    }
}
