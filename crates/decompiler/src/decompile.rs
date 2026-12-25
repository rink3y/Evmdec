use crate::cfg::{self, Program, Recovered};
use crate::compiler;
use crate::emit::{self, MappingLayout, Names, SlotSpace};
use crate::expr::{self, ExprId, Node};
use crate::function::{self, FnKind, Mutability, Param};
use crate::interp::{Host, Machine, Outcome};
use crate::lift::{self, Lifted, Lifter, Stmt, Term};
use crate::metadata::{self, BytecodeInfo, CodeKind};
use crate::naming;
use crate::opcode as op;
pub use crate::opcode::Dialect;
use crate::sigs;
use crate::ssa::{self, Shape, ShapeStep, Step};
use crate::types::{self, Decoder, Ty, TypeEnv};
use crate::u256::U256;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub embedded: bool,
    pub no_sigs: bool,
    pub refused: Refused,
    pub dialect: Dialect,
}

/* What becomes of a function whose text a compiler would refuse. Left as text, every
function reads as Solidity and the file may not build. Kept as code, the file always
builds, and such a function is the bytecode translated instruction by instruction. */
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Refused {
    KeptAsCode,
    #[default]
    LeftAsText,
}

#[derive(Clone, Debug, Serialize)]
pub struct Function {
    pub kind: FnKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub selector: Option<String>,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    pub mutability: Mutability,
    pub params: Vec<Param>,
    pub returns: Vec<String>,
    pub pc: usize,
    pub code: String,
    // The text with memory as raw memory, for a file that is built, and the highest
    // fixed place it reaches. Only code with a fixed layout of memory has one.
    #[serde(skip)]
    pub framed: Option<(String, u64)>,
    /* A second text, for a function whose plain text leaves memory unnamed: every place
    in memory is the number the code has for it. Only a function called from outside
    whose code starts with free memory at the first block has one. */
    #[serde(skip)]
    pub numbered: Option<String>,
    // Where in `params` each named argument narrower than a word stands that the code
    // never cuts to its type. A header would turn away a call the code may take.
    #[serde(skip)]
    pub unheld: Vec<usize>,
    pub nodes: usize,
    pub effects: function::Effects,
    #[serde(skip)]
    pub lifted: Option<Lifted>,
    pub calls: Vec<usize>,
    pub n_args: usize,
    pub n_rets: usize,
    #[serde(default)]
    pub inlined: bool,
    #[serde(skip)]
    pub bool_vars: Vec<u32>,
    #[serde(skip)]
    pub locals: Vec<(String, String)>,
    #[serde(skip_serializing_if = "is_zero_usize")]
    pub part: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub origin: Option<String>,
}

fn is_zero_usize(n: &usize) -> bool {
    *n == 0
}

#[derive(Clone, Debug, Serialize)]
pub struct StorageVar {
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub fixed_array: bool,
    pub slot: String,
    pub name: String,
    pub ty: String,
    pub reads: usize,
    pub writes: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<StorageField>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub members: Vec<StructMember>,
}

#[derive(Clone, Debug, Serialize)]
pub struct StructMember {
    pub offset: u64,
    pub name: String,
    pub ty: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<StorageField>,
}

impl StorageVar {
    #[must_use]
    pub fn struct_name(&self) -> String {
        match self.name.strip_prefix("stor_") {
            Some(suffix) => format!("Struct_{suffix}"),
            None => {
                let mut cs = self.name.chars();
                let first = cs.next().map(|c| c.to_ascii_uppercase()).unwrap_or('S');
                format!("{first}{}Entry", cs.as_str())
            }
        }
    }

    #[must_use]
    pub fn declared_type(&self) -> String {
        if self.members.is_empty() {
            return self.ty.clone();
        }
        let name = self.struct_name();
        match self.ty.rfind(" => ") {
            Some(i) => {
                let rest = &self.ty[i + 4..];
                let end = rest.find([')', '[']).unwrap_or(rest.len());
                format!("{}{}{}", &self.ty[..i + 4], name, &rest[end..])
            }
            None => {
                let end = self.ty.find('[').unwrap_or(self.ty.len());
                format!("{}{}", name, &self.ty[end..])
            }
        }
    }
}

impl StructMember {
    #[must_use]
    pub fn holds_many(&self) -> bool {
        self.ty.starts_with("mapping(") || self.ty.ends_with("[]") || self.ty == "bytes"
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct StorageField {
    pub offset: u32,
    pub bits: u32,
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Stats {
    pub code_bytes: usize,
    pub instructions: usize,
    pub blocks: usize,
    pub code_blocks: usize,
    pub covered_blocks: usize,
    pub unresolved_jumps: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unresolved_jump_pcs: Vec<String>,
    pub budget_exhausted: bool,
    pub external_functions: usize,
    pub internal_functions: usize,
    pub orphans: usize,
    pub lift_reprocess: usize,
    pub time_ms: u128,
}

#[derive(Clone, Debug, Serialize)]
pub struct Contract {
    pub info: BytecodeInfo,
    pub kind: CodeKind,
    pub language: String,
    pub compiler: compiler::Profile,
    #[serde(skip)]
    pub types: TypeEnv,
    pub functions: Vec<Function>,
    pub storage: Vec<StorageVar>,
    pub events: Vec<String>,
    pub errors: Vec<String>,
    pub strings: Vec<String>,
    pub selectors_called: Vec<String>,
    pub stats: Stats,
    pub source: String,
    // The file without the contracts that follow it, kept so that it is written once.
    #[serde(skip)]
    pub own_text: String,
    #[serde(skip)]
    pub refused: Refused,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub embedded: Vec<Contract>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub region: Option<(usize, usize)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub constructor: Option<Box<Contract>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub delegatecall_slots: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub delegatecall_targets: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub library_targets: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub call_targets: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub call_target_slots: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub clone_targets: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub written_targets: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stored_targets: Vec<(String, String)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub linked: Vec<Contract>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub link: Option<Link>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unfollowed: Vec<Unfollowed>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub address: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub chain: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proxy: Option<ProxyRef>,
    #[serde(skip)]
    pub string_loaders: HashMap<usize, U256>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<Part>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub composite: Option<Composite>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diamond_lookup: Option<DiamondLookup>,
    // The graph the functions were read from, kept for the check that walks it beside
    // a run of the code.
    #[serde(skip)]
    pub graph: Option<std::rc::Rc<(Program, Recovered)>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct DiamondLookup {
    pub slot: String,
    pub offset: u64,
}

fn selector_lookup(key: ExprId, layout: MappingLayout) -> Option<DiamondLookup> {
    let path = ssa::slot_path(key, layout)?;
    let (k, offset) = match &path.steps[..] {
        [Step::Key(k)] => (*k, 0),
        [Step::Key(k), Step::Offset(n)] => (*k, *n),
        _ => return None,
    };
    reads_selector(k).then(|| DiamondLookup {
        slot: path.root.to_hex_padded(32),
        offset,
    })
}

// A key is a small expression. A larger one is not a selector lookup.
const SELECTOR_SEARCH_LIMIT: usize = 2_000;

fn reads_selector(e: ExprId) -> bool {
    let mut stack = vec![e];
    let mut seen = HashSet::new();
    while let Some(x) = stack.pop() {
        if !seen.insert(x) || seen.len() > SELECTOR_SEARCH_LIMIT {
            continue;
        }
        if let Node::CallDataLoad(off) = expr::node(x) {
            if expr::as_const(off).is_some_and(|c| c.is_zero()) {
                return true;
            }
        }
        stack.extend(expr::children(x));
    }
    false
}

#[derive(Clone, Debug, Serialize)]
pub struct Part {
    pub role: PartRole,
    pub address: String,
    pub selectors: Vec<String>,
    #[serde(skip)]
    pub runtime: Vec<u8>,
    pub compiler: String,
    pub storage: Vec<StorageVar>,
    pub source: String,
    pub stats: Stats,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PartRole {
    Shell,
    Implementation,
    Facet,
}

#[derive(Clone, Debug, Serialize)]
pub struct Composite {
    pub kind: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub admin: Option<String>,
    pub collisions: Vec<StorageCollision>,
    pub shadowed: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StorageCollision {
    pub slot: String,
    pub first: (usize, String),
    pub second: (usize, String),
}

impl Contract {
    #[must_use]
    // The selectors and topics no name was found for: of the functions, of what the code
    // calls and fails with, and of what it logs.
    pub fn unnamed(&self) -> (Vec<u32>, Vec<[u8; 32]>) {
        let selector = |text: &str| u32::from_str_radix(text.get(2..10)?, 16).ok();
        let own = self.functions.iter().filter(|f| f.signature.is_none());
        let own = own.filter_map(|f| selector(f.selector.as_deref()?));
        let lone = |text: &&String| text.len() == 10 || text.contains("(unknown custom error)");
        let outside = self
            .selectors_called
            .iter()
            .chain(&self.errors)
            .filter(lone);
        let topic = |event: &String| -> Option<[u8; 32]> {
            let (_, hash) = event.split_once("// topic0 ")?;
            crate::hex::decode(hash.trim()).ok()?.try_into().ok()
        };
        let logged = self.events.iter().filter_map(topic).collect();
        (
            own.chain(outside.filter_map(|t| selector(t))).collect(),
            logged,
        )
    }
}

// EVM code is under 2^15 bytes, so the pc ranges of parts never overlap.
pub const PART_STRIDE: usize = 1 << 24;

impl Contract {
    pub fn rebase(&mut self, base: usize) {
        if base == 0 {
            return;
        }
        for f in &mut self.functions {
            f.pc += base;
            for pc in &mut f.calls {
                *pc += base;
            }
            for pc in &mut f.effects.internal_callees {
                *pc += base;
            }
            if let Some(l) = &mut f.lifted {
                for nd in &mut l.nodes {
                    nd.pc += base;
                    for st in &mut nd.stmts {
                        if let Stmt::Internal { callee, .. } = st {
                            *callee += base;
                        }
                    }
                }
            }
        }
        self.string_loaders = self
            .string_loaders
            .drain()
            .map(|(pc, slot)| (pc + base, slot))
            .collect();
        self.types.rebase(base);
    }
}

#[derive(Debug)]
pub struct PartInput {
    pub role: PartRole,
    pub address: String,
    pub selectors: Vec<String>,
    pub contract: Contract,
}

pub fn compose(
    mut shell: Contract,
    kind: &str,
    admin: Option<String>,
    parts: Vec<PartInput>,
) -> Contract {
    let mut all_parts = vec![Part {
        role: PartRole::Shell,
        address: shell.address.clone().unwrap_or_default(),
        selectors: Vec::new(),
        runtime: shell.info.runtime.clone(),
        compiler: shell.language.clone(),
        storage: shell.storage.clone(),
        source: shell.source.clone(),
        stats: shell.stats.clone(),
    }];
    let shell_selectors: Vec<String> = shell
        .functions
        .iter()
        .filter_map(|f| f.selector.clone())
        .collect();
    let mut declared: HashMap<String, usize> =
        shell.storage.iter().map(|v| (v.slot.clone(), 0)).collect();
    let mut shadowed = Vec::new();
    let mut collisions = Vec::new();
    for PartInput {
        role,
        address,
        selectors,
        contract: mut part,
    } in parts
    {
        let index = all_parts.len();
        let base = index * PART_STRIDE;
        part.rebase(base);
        all_parts.push(Part {
            role,
            address: address.clone(),
            selectors: selectors.clone(),
            runtime: std::mem::take(&mut part.info.runtime),
            compiler: part.language.clone(),
            storage: part.storage.clone(),
            source: std::mem::take(&mut part.source),
            stats: part.stats.clone(),
        });
        for mut f in part.functions {
            let routed = match (&f.selector, selectors.is_empty()) {
                (Some(sel), false) => selectors.iter().any(|s| s.eq_ignore_ascii_case(sel)),
                _ => true,
            };
            if f.kind == FnKind::External && !routed {
                continue;
            }
            if let Some(sel) = &f.selector {
                if shell_selectors.iter().any(|s| s.eq_ignore_ascii_case(sel)) {
                    shadowed.push(sel.clone());
                    continue;
                }
            }
            f.part = index;
            f.origin = Some(address.clone());
            shell.functions.push(f);
        }
        for var in part.storage {
            match shell.storage.iter().position(|v| v.slot == var.slot) {
                None => {
                    declared.insert(var.slot.clone(), index);
                    shell.storage.push(var);
                }
                Some(i) => {
                    let mine = &mut shell.storage[i];
                    if !compatible(&type_family(&mine.ty), &type_family(&var.ty)) {
                        let first = declared.get(&var.slot).copied().unwrap_or(0);
                        collisions.push(StorageCollision {
                            slot: var.slot.clone(),
                            first: (first, mine.ty.clone()),
                            second: (index, var.ty.clone()),
                        });
                    }
                    mine.reads += var.reads;
                    mine.writes += var.writes;
                }
            }
        }
        for v in part.events {
            if !shell.events.contains(&v) {
                shell.events.push(v);
            }
        }
        for v in part.errors {
            if !shell.errors.contains(&v) {
                shell.errors.push(v);
            }
        }
        for v in part.strings {
            if !shell.strings.contains(&v) {
                shell.strings.push(v);
            }
        }
        for v in part.selectors_called {
            if !shell.selectors_called.contains(&v) {
                shell.selectors_called.push(v);
            }
        }
        shell.embedded.extend(part.embedded);
        for v in part.call_targets {
            if !shell.call_targets.contains(&v) && !v.eq_ignore_ascii_case(&address) {
                shell.call_targets.push(v);
            }
        }
        for v in part.library_targets {
            if !shell.library_targets.contains(&v) && !v.eq_ignore_ascii_case(&address) {
                shell.library_targets.push(v);
            }
        }
        for v in part.clone_targets {
            if !shell.clone_targets.contains(&v) {
                shell.clone_targets.push(v);
            }
        }
        for v in part.written_targets {
            if !shell.written_targets.contains(&v) {
                shell.written_targets.push(v);
            }
        }
        for v in part.call_target_slots {
            if !shell.call_target_slots.contains(&v) {
                shell.call_target_slots.push(v);
            }
        }
        shell.string_loaders.extend(part.string_loaders);
        shell.types.absorb(part.types);
        let s = &mut shell.stats;
        s.code_bytes += part.stats.code_bytes;
        s.instructions += part.stats.instructions;
        s.blocks += part.stats.blocks;
        s.code_blocks += part.stats.code_blocks;
        s.covered_blocks += part.stats.covered_blocks;
        s.unresolved_jumps += part.stats.unresolved_jumps;
        s.unresolved_jump_pcs.extend(part.stats.unresolved_jump_pcs);
        s.budget_exhausted |= part.stats.budget_exhausted;
        s.external_functions += part.stats.external_functions;
        s.internal_functions += part.stats.internal_functions;
        s.orphans += part.stats.orphans;
    }
    shadowed.sort();
    shadowed.dedup();
    shell.parts = all_parts;
    shell.composite = Some(Composite {
        kind: kind.to_string(),
        admin,
        collisions,
        shadowed,
    });
    shell.source = render(&shell, "Contract");
    shell
}

fn compatible(a: &str, b: &str) -> bool {
    if a == "*" || b == "*" || a == b {
        return true;
    }
    let inner = |t: &str| {
        t.strip_prefix("mapping(")
            .and_then(|r| r.strip_suffix(')'))
            .and_then(|r| r.split_once(" => "))
            .map(|(k, v)| (k.to_string(), v.to_string()))
    };
    match (inner(a), inner(b)) {
        (Some((ka, va)), Some((kb, vb))) => compatible(&ka, &kb) && compatible(&va, &vb),
        (None, None) => match (a.strip_suffix("[]"), b.strip_suffix("[]")) {
            (Some(ea), Some(eb)) => compatible(ea, eb),
            _ => false,
        },
        _ => false,
    }
}

fn type_family(ty: &str) -> String {
    let ty = ty.trim();
    if let Some(inner) = ty
        .strip_prefix("mapping(")
        .and_then(|r| r.strip_suffix(')'))
    {
        if let Some((k, v)) = inner.split_once(" => ") {
            return format!("mapping({} => {})", type_family(k), type_family(v));
        }
    }
    if let Some(base) = ty.strip_suffix("[]") {
        return format!("{}[]", type_family(base));
    }
    match ty {
        "" | "unknown" | "uint256" | "int256" | "bytes32" => "*".into(),
        "address" | "bool" | "string" | "bytes" => ty.into(),
        t if t.starts_with("uint") || t.starts_with("int") => "uint".into(),
        t if t.starts_with("bytes") => "bytes".into(),
        t => t.into(),
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct ProxyRef {
    pub kind: String,
    pub implementation: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub admin: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract: Option<Box<Contract>>,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Link {
    pub from: String,
    pub how: String,
    pub depth: usize,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Unfollowed {
    pub target: String,
    pub from: String,
    pub reason: String,
}

pub fn decompile(code: &[u8], opts: &Options) -> Contract {
    let t0 = std::time::Instant::now();
    let code: &[u8] = if code.is_empty() { &[op::STOP] } else { code };
    let opts = &Options {
        dialect: op::read_as(opts.dialect, code),
        ..opts.clone()
    };
    let info = metadata::analyze(code);
    let mut c = decompile_runtime(&info.runtime, &info, opts);
    if info.kind == CodeKind::Creation && !info.constructor.is_empty() {
        let cinfo = BytecodeInfo {
            kind: CodeKind::Runtime,
            runtime: info.constructor.clone(),
            constructor: vec![],
            runtime_offset: 0,
            runtime_len: info.constructor.len(),
            constructor_args_len: 0,
            metadata: None,
            constructor_metadata: None,
        };
        let mut ctor = decompile_runtime(&info.constructor, &cinfo, opts);
        for f in ctor.functions.iter_mut() {
            if f.kind == FnKind::Fallback {
                f.kind = FnKind::Constructor;
                f.name = "constructor".into();
            }
        }
        ctor.source = render(&ctor, "Constructor");
        c.constructor = Some(Box::new(ctor));
    }
    c.stats.time_ms = t0.elapsed().as_millis();
    let own = std::mem::take(&mut c.own_text);
    c.source = followed(&c, own);
    c
}

pub fn decompile_runtime(code: &[u8], info: &BytecodeInfo, opts: &Options) -> Contract {
    let t0 = std::time::Instant::now();
    let timing = std::env::var("EVMDEC_TIMING").is_ok();
    if timing {
        eprintln!("[timing] start runtime of {} bytes", code.len());
    }
    let mut prog = Program::new(code.to_vec());
    let mut code_end = info
        .metadata
        .as_ref()
        .map(|m| m.offset)
        .unwrap_or(code.len());
    let mut rec = cfg::recover(&prog, code_end);
    let embedded_ranges = embedded_regions(&prog, &rec);
    let in_embedded = |pc: usize| {
        embedded_ranges
            .iter()
            .any(|(o, l)| pc >= *o && pc < *o + *l)
    };
    let prune_embedded = |rec: &mut Recovered| {
        if !embedded_ranges.is_empty() {
            let keep: HashSet<usize> = prog
                .blocks
                .iter()
                .filter(|b| !in_embedded(b.start))
                .map(|b| b.id)
                .collect();
            rec.orphans.retain(|b, _| keep.contains(b));
            let mut un: Vec<usize> = std::iter::once(&rec.main)
                .chain(rec.functions.values())
                .chain(rec.orphans.values())
                .flat_map(|u| {
                    u.nodes
                        .iter()
                        .filter(|n| n.unresolved)
                        .map(|n| prog.blocks[n.block].end)
                })
                .filter(|pc| !in_embedded(*pc))
                .collect();
            un.sort_unstable();
            un.dedup();
            rec.unresolved_jumps = un;
        }
    };
    prune_embedded(&mut rec);
    let mut table_entries: Vec<(u32, usize)> = Vec::new();
    let mut refuse_value: HashSet<u32> = HashSet::new();
    let mut dropped_jump_targets = false;
    if !rec.unresolved_jumps.is_empty() {
        let oracle = Lifter {
            prog: &prog,
            root: false,
            summaries: HashMap::new(),
            footprints: HashMap::new(),
            pointer_keepers: HashSet::new(),
            memory_readers: HashSet::new(),
            free_pointer: true,
            oracle: true,
            copy_loops: Default::default(),
        };
        let open: Vec<&cfg::Block> = prog
            .blocks
            .iter()
            .filter(|b| {
                matches!(b.terminator, op::JUMP | op::JUMPI)
                    && rec.unresolved_jumps.contains(&b.end)
                    && !in_embedded(b.start)
                    && b.end <= code_end
            })
            .collect();
        let mut computed = table_jumps(&prog, &open, &mut table_entries, &mut refuse_value);
        for b in open {
            if computed.contains_key(&b.id) {
                continue;
            }
            let unit = cfg::Unit::of_block(b.id);
            let l = oracle.lift(&unit, None);
            let target = match &l.nodes[0].term {
                Term::Unresolved(t) => *t,
                Term::CondJump { target, .. } => *target,
                _ => continue,
            };
            if expr::has_truncated(target) {
                dropped_jump_targets = true;
                continue;
            }
            let pcs = lift::jump_candidates(target, &prog.jumpdests, code_end);
            if let Some(cands) = select_jump_candidates(&pcs, &prog.block_at_pc) {
                computed.insert(b.id, cands);
            } else if !pcs.is_empty() {
                dropped_jump_targets = true;
            }
        }
        if !computed.is_empty() {
            prog.computed_jumps = computed;
            rec = cfg::recover(&prog, code_end);
            prune_embedded(&mut rec);
        }
    }
    if info.metadata.is_none() && !dropped_jump_targets {
        let reached: BTreeSet<usize> = std::iter::once(&rec.main)
            .chain(rec.functions.values())
            .flat_map(|u| u.nodes.iter().map(|n| n.block))
            .collect();
        if let Some(last) = reached.iter().max() {
            let last_end = prog.blocks[*last].end;
            let referenced: HashSet<usize> = std::iter::once(&rec.main)
                .chain(rec.functions.values())
                .flat_map(|u| u.nodes.iter())
                .flat_map(|n| {
                    prog.block_insns(&prog.blocks[n.block])
                        .iter()
                        .filter_map(|i| i.imm.and_then(|v| v.as_usize()))
                })
                .filter(|pc| *pc >= last_end && prog.jumpdests.contains(pc))
                .collect();
            if referenced.is_empty() && last_end < code.len() {
                code_end = last_end;
                rec = cfg::recover(&prog, code_end);
            }
        }
    }
    let profile = compiler::profile(code, info.metadata.as_ref());
    // Tron's compiler is solc with Tron's instructions added, under solc's own numbers.
    let language = match op::tron() {
        true => format!("{profile} for Tron"),
        false => profile.to_string(),
    };
    let layout = profile.layout;

    let tick = |label: &str, t: &mut std::time::Instant| {
        if timing {
            eprintln!("[timing] {}: {:?}", label, t.elapsed());
            *t = std::time::Instant::now();
        }
    };
    let mut tt = std::time::Instant::now();
    tick("recover", &mut tt);
    let mut int_lifter = Lifter {
        prog: &prog,
        root: false,
        summaries: HashMap::new(),
        footprints: HashMap::new(),
        pointer_keepers: HashSet::new(),
        memory_readers: HashSet::new(),
        free_pointer: profile.kind == compiler::Kind::Solc,
        oracle: false,
        copy_loops: Default::default(),
    };
    let mut internals: BTreeMap<usize, Lifted> = BTreeMap::new();
    let mut by_block: Vec<(usize, Lifted)> = Vec::new();
    for _round in 0..8 {
        by_block.clear();
        for (b, unit) in &rec.functions {
            let l = int_lifter.lift_summarizing(unit, None);
            by_block.push((*b, l));
        }
        let mut sums = HashMap::new();
        for (b, l) in &by_block {
            if let Some(sm) = lift::summarize(l) {
                sums.insert(*b, sm);
            }
        }
        let footprints: HashMap<usize, lift::MemoryWrites> = by_block
            .iter()
            .filter(|_| profile.kind != compiler::Kind::Solc)
            .map(|(b, l)| (*b, l.mem_writes.clone()))
            .collect();
        /* Solidity writes through pointers only at and above the free pointer's start,
        so a helper that never stores to the pointer's own word leaves it as it was. */
        let pointer_keepers: HashSet<usize> = by_block
            .iter()
            .filter(|_| profile.kind == compiler::Kind::Solc)
            .filter(|(_, l)| l.mem_writes.leaves_free_pointer())
            .map(|(b, _)| *b)
            .collect();
        let memory_readers: HashSet<usize> = by_block
            .iter()
            .filter(|(_, l)| l.reads_through_pointers())
            .map(|(b, _)| prog.blocks[*b].start)
            .collect();
        let same = sums.len() == int_lifter.summaries.len()
            && sums.keys().all(|k| int_lifter.summaries.contains_key(k))
            && footprints == int_lifter.footprints
            && pointer_keepers == int_lifter.pointer_keepers
            && memory_readers == int_lifter.memory_readers;
        int_lifter.summaries = sums;
        int_lifter.footprints = footprints;
        int_lifter.pointer_keepers = pointer_keepers;
        int_lifter.memory_readers = memory_readers;
        if same {
            break;
        }
    }
    for (b, l) in by_block {
        internals.insert(prog.blocks[b].start, l);
    }
    tick("lift internals", &mut tt);
    let loaders: HashMap<usize, U256> = internals
        .iter()
        .filter_map(|(pc, l)| crate::idiom::storage_string_loader(l).map(|k| (*pc, k)))
        .collect();
    let lifter = Lifter {
        prog: &prog,
        root: true,
        summaries: int_lifter.summaries.clone(),
        footprints: int_lifter.footprints.clone(),
        pointer_keepers: int_lifter.pointer_keepers.clone(),
        memory_readers: int_lifter.memory_readers.clone(),
        free_pointer: profile.kind == compiler::Kind::Solc,
        oracle: false,
        copy_loops: Default::default(),
    };
    let mut main = lifter.lift_summarizing(&rec.main, None);
    let dispatch = function::discover(&main, &table_entries);
    let contract_nonpayable = function::dispatcher_nonpayable(&main, &dispatch.dispatcher);
    tick("lift main", &mut tt);
    let mut orphans: BTreeMap<usize, Lifted> = BTreeMap::new();
    /* A helper that never returns leaves the address it was to return to unused. The code
    there is reached by no jump, and what follows it is printed where it is reached. */
    let reached = rec
        .orphans
        .iter()
        .filter(|(b, _)| !rec.dead_returns.contains(b));
    for (b, unit) in reached {
        crate::clock::check();
        let t1 = std::time::Instant::now();
        orphans.insert(prog.blocks[*b].start, int_lifter.lift(unit, None));
        if timing && t1.elapsed().as_millis() > 200 {
            eprintln!(
                "[timing] slow orphan {:#x}: nodes={} {:?}",
                prog.blocks[*b].start,
                unit.nodes.len(),
                t1.elapsed()
            );
        }
    }
    tick("lift orphans", &mut tt);
    let frames = ssa::frames(internals.iter().chain(&orphans).map(|(pc, l)| (*pc, l)));
    for (pc, l) in internals.iter_mut().chain(orphans.iter_mut()) {
        ssa::align(l, &frames, frames.get(pc));
    }
    ssa::align(&mut main, &frames, None);
    let mut functions: Vec<Function> = Vec::new();
    let reprocess =
        main.reprocess_count + internals.values().map(|l| l.reprocess_count).sum::<usize>();

    let mut int_effects: HashMap<usize, function::Effects> = HashMap::new();
    for (pc, l) in &internals {
        int_effects.insert(*pc, function::effects(l));
    }
    let transitive = |e: &function::Effects,
                      int_effects: &HashMap<usize, function::Effects>|
     -> function::Effects {
        let mut acc = e.clone();
        let mut seen: HashSet<usize> = HashSet::new();
        let mut stack: Vec<usize> = acc.internal_callees.clone();
        while let Some(c) = stack.pop() {
            if !seen.insert(c) {
                continue;
            }
            if let Some(ce) = int_effects.get(&c) {
                acc.writes_storage |= ce.writes_storage;
                acc.reads_storage |= ce.reads_storage;
                acc.logs |= ce.logs;
                acc.calls |= ce.calls;
                acc.static_calls |= ce.static_calls;
                acc.creates |= ce.creates;
                acc.selfdestruct |= ce.selfdestruct;
                acc.delegatecall |= ce.delegatecall;
                acc.reads_env |= ce.reads_env;
                stack.extend(ce.internal_callees.iter().copied());
            }
        }
        acc
    };

    let internal_copies: HashMap<usize, Lifted> =
        internals.iter().map(|(pc, l)| (*pc, l.clone())).collect();
    let resolve = |pc: usize| internal_copies.get(&pc);
    let make = |kind: FnKind,
                selector: Option<u32>,
                l: Lifted,
                pc: usize,
                name_hint: Option<String>,
                n_args: usize,
                n_rets: usize|
     -> Function {
        let eff = function::effects(&l);
        let calls = eff.internal_callees.clone();
        let eff = transitive(&eff, &int_effects);
        let mut params = if matches!(kind, FnKind::External) {
            let exprs = function::exprs_with_callees_tagged(&l, &resolve, 2);
            function::infer_params_from(&exprs)
        } else {
            vec![]
        };
        let mut returns = if matches!(kind, FnKind::External) {
            function::infer_returns(&l)
        } else {
            function::infer_internal_returns(&l, n_rets)
        };
        let signature = if opts.no_sigs {
            None
        } else {
            selector.and_then(|sel| sigs::function(sel).map(|s| s.into_owned()))
        };
        let name = match (&signature, name_hint, selector) {
            (Some(s), _, _) => sigs::name_of(s).to_string(),
            (None, Some(h), _) => h,
            (None, None, Some(sel)) => format!("func_{:08x}", sel),
            (None, None, None) => format!("func_{:#x}", pc),
        };
        if let Some(sig) = &signature {
            let tys = sigs::params_of(sig);
            // A fixed list takes a word of the call data for each of its elements, and
            // a struct of fixed parts one for each part.
            if tys.iter().map(|ty| head_size(ty) as usize).sum::<usize>() >= params.len() {
                params = tys
                    .iter()
                    .enumerate()
                    .map(|(i, t)| Param {
                        index: i as u32,
                        ty: t.clone(),
                        name: format!("arg{}", i),
                    })
                    .collect();
            }
        }
        let refused = selector.is_some_and(|s| refuse_value.contains(&s));
        let nonpayable = contract_nonpayable || refused || function::is_nonpayable(&l);
        let state_changing =
            eff.writes_storage || eff.logs || eff.calls || eff.creates || eff.selfdestruct;
        let mutability = if state_changing || kind == FnKind::Fallback || kind == FnKind::Receive {
            if nonpayable {
                Mutability::NonPayable
            } else {
                Mutability::Payable
            }
        } else if !nonpayable && kind == FnKind::External {
            Mutability::Payable
        } else if eff.reads_storage || eff.reads_env || eff.static_calls {
            Mutability::View
        } else {
            Mutability::Pure
        };
        if kind == FnKind::Receive {
            returns.clear();
        }
        if l.nodes.iter().any(|nd| matches!(&nd.term, Term::ReturnDyn { ptr, .. } if crate::idiom::is_string_pointer(&l, *ptr, &loaders).is_some())) {
            returns = vec!["string".into()];
        }
        Function {
            kind,
            selector: selector.map(|s| format!("{:#010x}", s)),
            name,
            signature,
            mutability,
            params,
            returns,
            pc,
            code: String::new(),
            framed: None,
            numbered: None,
            unheld: Vec::new(),
            nodes: l.nodes.len(),
            effects: eff,
            lifted: Some(l),
            calls,
            n_args,
            n_rets,
            inlined: false,
            bool_vars: Vec::new(),
            locals: Vec::new(),
            part: 0,
            origin: None,
        }
    };

    let unit_node_of = |lifted_node: usize| -> Option<usize> {
        main.node_map
            .iter()
            .find(|(_, v)| **v == lifted_node)
            .map(|(k, _)| *k)
    };
    let relift = |entry: usize| -> Lifted {
        if let Some(un) = unit_node_of(entry) {
            if let Some(state) = Lifter::entry_state_of(&main, un) {
                let (sub, _) = rec.main.slice(un);
                let mut l = lifter.lift_from_summarizing(&sub, state);
                ssa::align(&mut l, &frames, None);
                return l;
            }
        }
        function::slice(&main, entry)
    };
    for d in &dispatch.functions {
        let mut sl = relift(d.entry);
        crate::idiom::fold(&mut sl);
        let pc = main.nodes[d.entry].pc;
        functions.push(make(FnKind::External, Some(d.selector), sl, pc, None, 0, 0));
    }
    if let Some(r) = dispatch.receive {
        let mut sl = relift(r);
        crate::idiom::fold(&mut sl);
        functions.push(make(
            FnKind::Receive,
            None,
            sl,
            main.nodes[r].pc,
            Some("receive".into()),
            0,
            0,
        ));
    }
    if let Some(f) = dispatch.fallback {
        let mut sl = relift(f);
        crate::idiom::fold(&mut sl);
        functions.push(make(
            FnKind::Fallback,
            None,
            sl,
            main.nodes[f].pc,
            Some("fallback".into()),
            0,
            0,
        ));
    }
    if dispatch.functions.is_empty() && dispatch.fallback.is_none() && dispatch.receive.is_none() {
        functions.push(make(
            FnKind::Fallback,
            None,
            main.clone(),
            0,
            Some("fallback".into()),
            0,
            0,
        ));
    }
    let n_rets = |l: &Lifted| ssa::returns(l).iter().map(|v| v.len()).max().unwrap_or(0);
    for (pc, mut l) in internals {
        crate::idiom::fold(&mut l);
        let (n_args, n_rets) = (ssa::arity(&l), n_rets(&l));
        functions.push(make(
            FnKind::Internal,
            None,
            l,
            pc,
            Some(format!("func_{:#x}", pc)),
            n_args,
            n_rets,
        ));
    }
    for (pc, l) in orphans {
        let (n_args, n_rets) = (ssa::arity(&l), n_rets(&l));
        functions.push(make(
            FnKind::Orphan,
            None,
            l,
            pc,
            Some(format!("orphan_{:#x}", pc)),
            n_args,
            n_rets,
        ));
    }

    {
        let mut referenced: HashSet<usize> = HashSet::new();
        for f in &functions {
            if let Some(l) = &f.lifted {
                for nd in &l.nodes {
                    for st in &nd.stmts {
                        if let Stmt::Internal {
                            callee, results, ..
                        } = st
                        {
                            if !(loaders.contains_key(callee) && !results.is_empty()) {
                                referenced.insert(*callee);
                            }
                        }
                    }
                }
            }
        }
        let mut continuation: HashSet<usize> = HashSet::new();
        for f in &functions {
            if f.kind != FnKind::Internal || !referenced.contains(&f.pc) {
                continue;
            }
            let callers: Vec<&Function> = functions
                .iter()
                .filter(|g| g.pc != f.pc && g.calls.contains(&f.pc))
                .collect();
            if !callers.is_empty()
                && callers.iter().all(|g| {
                    g.lifted
                        .as_ref()
                        .is_some_and(|l| l.nodes.iter().any(|nd| nd.pc == f.pc))
                })
            {
                continuation.insert(f.pc);
            }
        }
        for f in functions.iter_mut() {
            if f.kind == FnKind::Internal
                && (!referenced.contains(&f.pc) || continuation.contains(&f.pc))
            {
                f.inlined = true;
            }
        }
    }

    let solc08 = profile.kind == compiler::Kind::Solc && profile.checked_arithmetic;
    let env = {
        let units: Vec<(usize, &Lifted)> = functions
            .iter()
            .filter_map(|f| f.lifted.as_ref().map(|l| (f.pc, l)))
            .collect();
        let declared: Vec<types::Declared> = functions
            .iter()
            .filter(|f| f.kind == FnKind::External)
            .filter_map(|f| f.signature.as_ref().map(|sig| (f.pc, sig)))
            .flat_map(|(pc, sig)| {
                types::declared_words(&sigs::params_of(sig))
                    .into_iter()
                    .map(move |(word, ty)| (pc, word, ty))
            })
            .collect();
        let named: HashSet<usize> = functions
            .iter()
            .filter(|f| f.signature.is_some())
            .map(|f| f.pc)
            .collect();
        let decoder = match solc08 {
            true => Decoder::Validating,
            false => Decoder::Cutting,
        };
        types::solve(&units, layout, &declared, &named, decoder)
    };
    refine_types(&mut functions, &env);
    for f in functions.iter_mut().filter(|f| f.signature.is_some()) {
        let unheld = |(at, p): &(usize, &Param)| {
            let held = env.param_validated(f.pc, head_word(&f.params, *at));
            whole_type(&p.ty).is_some() && !held
        };
        let narrow = f.params.iter().enumerate().filter(unheld);
        let narrow = narrow.filter(|_| f.kind == FnKind::External);
        f.unheld = narrow.map(|(at, _)| at).collect();
    }
    tick("types", &mut tt);

    let string_slots: HashSet<U256> = loaders.values().copied().collect();
    let Inventories {
        mut storage,
        event_marks,
        events,
        errors,
        mut strings,
        selectors: selectors_called,
    } = inventories(&functions, layout, &string_slots);
    let (parts, signed_parts) = parts_read(&functions, layout);
    let array_info = array_access_info(&functions);
    refine_storage_types(&mut storage, &env, &parts, &array_info.shifted);
    struct_members(
        &mut storage,
        &env,
        &hashed_slots(&functions, layout),
        &parts,
        &signed_parts,
        &array_info.strides,
    );
    name_storage_from_getters(&functions, &mut storage, layout);
    naming::name_storage(&functions, &mut storage, layout, !opts.no_sigs);
    naming::name_helpers(&mut functions, &storage, layout, !opts.no_sigs);
    naming::name_params(&mut functions, &storage, layout);
    for var in storage.iter_mut().filter(|v| !v.members.is_empty()) {
        var.ty = var.declared_type();
    }
    for st in scan_strings(code, code_end, &embedded_ranges) {
        if !strings.iter().any(|x| x.contains(&st)) {
            strings.push(st);
        }
    }
    strings.sort();
    strings.dedup();
    strings.retain(|s| {
        s.len() >= 5 && s.chars().filter(|c| c.is_ascii_alphabetic()).count() * 2 >= s.len()
    });
    let snap = strings.clone();
    strings.retain(|s| {
        !snap
            .iter()
            .any(|o| o.len() > s.len() && o.contains(s.as_str()))
    });

    tick("discover+inventories", &mut tt);
    let pure_callees: HashSet<usize> = functions
        .iter()
        .filter(|f| {
            f.kind == FnKind::Internal
                && matches!(f.mutability, Mutability::View | Mutability::Pure)
        })
        .map(|f| f.pc)
        .collect();
    let mut callees = Callees::of(&functions, profile.kind);
    callees.code = std::sync::Arc::new(code.to_vec());
    let array_resizers: HashSet<usize> = functions
        .iter()
        .filter(|f| f.kind == FnKind::Internal && f.lifted.as_ref().is_some_and(is_array_resizer))
        .map(|f| f.pc)
        .collect();
    let printed: Vec<Lifted> = functions
        .iter()
        .map(|f| {
            let l = f.lifted.as_ref().expect("functions are lifted");
            crate::structure::reroll_peeled_loops(l)
        })
        .collect();
    let mut offsets = {
        let units = functions.iter().zip(&printed).filter(|_| solc08);
        let units: Vec<(usize, &Lifted)> = units.map(|(f, l)| (f.pc, l)).collect();
        emit::offsets(&units).into_iter()
    };
    let mut ready: Vec<(Names, Lifted)> = Vec::new();
    for (f, l) in functions.iter().zip(printed) {
        let mut names = make_names(f, &storage, layout, &loaders, &callees);
        let (l, hashes) = crate::structure::name_hashes(&l);
        names.hide_checked = solc08;
        names.checked = solc08.then(|| emit::checked_ops(&l));
        names.offsets = offsets.next().unwrap_or_default();
        names.rebind(&hashes);
        names.pure_callees = pure_callees.clone();
        names.event_marks = Some(event_marks.clone());
        names.array_resizers = array_resizers.clone();
        crate::clock::check();
        let tested = crate::structure::name_tested(&l, &names);
        names.leave_untold(tested.untold);
        names.rebind(&tested.bindings);
        let tested = tested.lifted;
        let (bound, bindings) = crate::structure::bind_shared(&tested, &names);
        names.rebind(&bindings);
        emit::note_block_lengths(&bound, &mut names);
        emit::note_address_vars(&bound, &mut names);
        ready.push((names, bound));
    }
    let units = functions.iter().zip(&ready);
    let units: Vec<(usize, &Lifted, &Names)> = units.map(|(f, (n, l))| (f.pc, l, n)).collect();
    let found = crate::boxes::find(&units);
    // A function that hands a word over in place of its address has agreed that with
    // its helpers, and its text cannot be written another way on its own.
    let boxed = |found: &crate::boxes::Found| !found.scalars.is_empty() || !found.shown.is_empty();
    let boxed: Vec<bool> = found.iter().map(boxed).collect();
    for ((names, _), found) in ready.iter_mut().zip(found) {
        names.unbox(found);
    }
    for ((f, (names, l)), boxed) in functions.iter_mut().zip(ready).zip(boxed) {
        crate::clock::check();
        let t1 = std::time::Instant::now();
        let raw = (layout == MappingLayout::Vyper).then(|| {
            let mut raw = names.clone();
            raw.memory = emit::Memory::Framed;
            raw
        });
        let first_block = U256::from_u64(emit::FIRST_BLOCK);
        let starts_fresh = l.entry_free_pointer().and_then(expr::as_const) == Some(first_block);
        let outward = f.kind == FnKind::External && layout != MappingLayout::Vyper;
        let clear = starts_fresh && l.enters_on_clear_memory();
        // Printing leaves its marks on the names, so the second set is taken first.
        let by_number = (outward && clear && !boxed).then(|| {
            let mut by_number = names.clone();
            by_number.blocks = None;
            by_number.memory = emit::Memory::Numbered;
            by_number
        });
        let body = crate::structure::fmt_structured(&l, &names, "        ");
        let unnamed = body.contains("mem[") || body.contains("ptr");
        /* Code that copies an argument into memory holds it to its type as a decoder
        into memory does. A header that leaves the argument in the call data holds it
        another way, and one that copies it lays the copy where the numbers point. */
        let copies = body.contains("assembly { ptr");
        f.numbered = by_number
            .filter(|_| unnamed && !copies)
            .map(|by_number| crate::structure::fmt_structured(&l, &by_number, "        "));
        f.framed = raw.map(|raw| {
            let text = crate::structure::fmt_structured(&l, &raw, "        ");
            (text, raw.reach.get())
        });
        if timing && t1.elapsed().as_millis() > 200 {
            eprintln!(
                "[timing] slow render {} nodes={} {:?}",
                f.name,
                l.nodes.len(),
                t1.elapsed()
            );
        }
        f.code = body;
        f.locals = names.merged();
    }
    /* A helper is left out when every call to it was folded into its callers. Whether
    that happened is only known from the text, so one a printed body still calls is
    shown after all. */
    loop {
        let shown: Vec<&str> = functions
            .iter()
            .filter(|f| !f.inlined)
            .map(|f| f.code.as_str())
            .collect();
        let called: Vec<usize> = functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.inlined && shown.iter().any(|code| calls_by_name(code, &f.name)))
            .map(|(i, _)| i)
            .collect();
        if called.is_empty() {
            break;
        }
        for i in called {
            functions[i].inlined = false;
        }
    }
    tick("render", &mut tt);

    let covered: BTreeSet<usize> = std::iter::once(&rec.main)
        .chain(rec.functions.values())
        .chain(rec.orphans.values())
        .flat_map(|u| u.nodes.iter().map(|n| n.block))
        .collect();
    let code_blocks = prog
        .blocks
        .iter()
        .filter(|b| b.start < code_end && !in_embedded(b.start) && prog.is_potential_code(b.id))
        .count();
    let stats = Stats {
        code_bytes: code.len(),
        instructions: prog.insns.len(),
        blocks: prog.blocks.len(),
        code_blocks,
        covered_blocks: covered
            .iter()
            .filter(|b| {
                prog.blocks[**b].start < code_end
                    && !in_embedded(prog.blocks[**b].start)
                    && prog.is_potential_code(**b)
            })
            .count(),
        unresolved_jumps: rec.unresolved_jumps.len(),
        unresolved_jump_pcs: rec
            .unresolved_jumps
            .iter()
            .map(|pc| format!("{:#x}", pc))
            .collect(),
        budget_exhausted: rec.budget_exhausted,
        external_functions: functions
            .iter()
            .filter(|f| f.kind == FnKind::External)
            .count(),
        internal_functions: functions
            .iter()
            .filter(|f| f.kind == FnKind::Internal)
            .count(),
        orphans: functions
            .iter()
            .filter(|f| f.kind == FnKind::Orphan)
            .count(),
        lift_reprocess: reprocess,
        time_ms: t0.elapsed().as_millis(),
    };

    let mut embedded = Vec::new();
    if opts.embedded {
        for region in embedded_ranges.iter().copied() {
            let sub = &code[region.0..region.0 + region.1];
            let sub_info = metadata::analyze(sub);
            if sub_info.kind == CodeKind::Creation || sub_info.metadata.is_some() {
                let mut sc = decompile(
                    sub,
                    &Options {
                        embedded: false,
                        ..opts.clone()
                    },
                );
                sc.source = render(&sc, &format!("Embedded_{:#x}", region.0));
                sc.region = Some(region);
                embedded.push(sc);
            }
        }
    }

    let mut dc_slots: Vec<String> = Vec::new();
    let mut dc_targets: Vec<String> = Vec::new();
    let mut library_targets: Vec<String> = Vec::new();
    let mut call_targets: Vec<String> = Vec::new();
    let mut call_target_slots: Vec<String> = Vec::new();
    let mut written_targets: Vec<String> = Vec::new();
    let mut clone_targets: Vec<String> = Vec::new();
    let mut diamond_lookup: Option<DiamondLookup> = None;
    for f in &functions {
        let Some(l) = &f.lifted else { continue };
        for nd in &l.nodes {
            for st in &nd.stmts {
                if let Stmt::Create {
                    init: Some(words),
                    len,
                    ..
                } = st
                {
                    if let Some(target) = clone_target(words, *len) {
                        if !clone_targets.contains(&target) {
                            clone_targets.push(target);
                        }
                    }
                }
                if let Stmt::Call {
                    kind, addr, in_len, ..
                } = st
                {
                    let forwards = matches!(expr::node(*in_len), Node::Env(op::CALLDATASIZE, _));
                    let a = match expr::node(*addr) {
                        Node::Op(op::AND, v) => v[0],
                        _ => *addr,
                    };
                    match expr::node(a) {
                        Node::SLoad(k, false, _)
                            if matches!(*kind, op::CALL | op::STATICCALL | op::CALLCODE) =>
                        {
                            if let Some(c) = expr::as_const(k) {
                                let h = c.to_hex_padded(32);
                                if *kind != op::STATICCALL && !written_targets.contains(&h) {
                                    written_targets.push(h.clone());
                                }
                                if !call_target_slots.contains(&h) {
                                    call_target_slots.push(h);
                                }
                            }
                        }
                        Node::SLoad(k, false, _) if *kind == op::DELEGATECALL => {
                            if let Some(c) = expr::as_const(k) {
                                let h = c.to_hex_padded(32);
                                if !dc_slots.contains(&h) {
                                    dc_slots.push(h);
                                }
                            } else if diamond_lookup.is_none() {
                                diamond_lookup = selector_lookup(k, layout);
                            }
                        }
                        Node::Const(c) if *kind == op::DELEGATECALL => {
                            let h = (c & expr::mask_bits(160)).to_hex_padded(20);
                            let list = match forwards {
                                true => &mut dc_targets,
                                false => &mut library_targets,
                            };
                            if !list.contains(&h) {
                                list.push(h);
                            }
                        }
                        Node::Const(c)
                            if matches!(*kind, op::CALL | op::STATICCALL | op::CALLCODE) =>
                        {
                            let low = c & expr::mask_bits(160);
                            if !low.is_zero() && !crate::interp::built_in(low) {
                                let h = low.to_hex_padded(20);
                                if *kind != op::STATICCALL && !written_targets.contains(&h) {
                                    written_targets.push(h.clone());
                                }
                                if !call_targets.contains(&h) {
                                    call_targets.push(h);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    let mut c = Contract {
        info: info.clone(),
        kind: info.kind,
        language,
        compiler: profile,
        types: env,
        functions,
        storage,
        events,
        errors,
        strings,
        selectors_called,
        stats,
        source: String::new(),
        own_text: String::new(),
        refused: opts.refused,
        embedded,
        region: None,
        constructor: None,
        delegatecall_slots: dc_slots,
        delegatecall_targets: dc_targets,
        library_targets,
        call_targets,
        call_target_slots,
        clone_targets,
        written_targets,
        stored_targets: Vec::new(),
        linked: Vec::new(),
        link: None,
        unfollowed: Vec::new(),
        address: None,
        chain: None,
        proxy: None,
        string_loaders: loaders,
        parts: Vec::new(),
        composite: None,
        diamond_lookup,
        graph: Some(std::rc::Rc::new((prog, rec))),
    };
    c.own_text = crate::solidity::draft(&c, "Contract");
    c.source = followed(&c, c.own_text.clone());
    c
}

pub(crate) fn clone_target(init: &[ExprId], len: ExprId) -> Option<String> {
    const HEAD: [u8; 20] = [
        0x3d, 0x60, 0x2d, 0x80, 0x60, 0x0a, 0x3d, 0x39, 0x81, 0xf3, 0x36, 0x3d, 0x3d, 0x37, 0x3d,
        0x3d, 0x3d, 0x36, 0x3d, 0x73,
    ];
    let len = expr::as_const(len)?.as_usize()?;
    let mut bytes = Vec::with_capacity(32 * init.len());
    for (i, w) in init.iter().enumerate().take(3) {
        let word = expr::as_const(*w)?;
        let short = i == init.len() - 1 && len % 32 != 0;
        let word = match short {
            true => word << (8 * (32 - len % 32)) as u32,
            false => word,
        };
        bytes.extend_from_slice(&word.to_be_bytes());
    }
    let at = bytes.windows(HEAD.len()).position(|w| w == HEAD)? + HEAD.len();
    let address = bytes.get(at..at + 20)?;
    Some(U256::from_be_bytes(address).to_hex_padded(20))
}

// A block is read once however many nodes run it, with one running stack.
// Working the stack out again before every copy was quadratic in a block full of them.
const TRACE_STEPS: usize = 4_096;
const TRACE_CALLDATA: usize = 4 + 0x2000;

fn table_jump(prog: &Program, open: &[&cfg::Block], host: &Host) -> Option<(usize, usize)> {
    let mut m = Machine::new(&prog.code, host);
    let mut copied: Vec<(usize, usize)> = Vec::new();
    for _ in 0..TRACE_STEPS {
        let pc = m.pc;
        if *prog.code.get(pc)? == op::CODECOPY {
            let from = |depth: usize| m.stack.iter().rev().nth(depth).and_then(U256::as_usize);
            copied.push((from(1)?, from(2)?));
        }
        let to = match m.step() {
            Ok(None) => continue,
            Ok(Some(Outcome::Jump(to))) => to,
            Ok(Some(Outcome::JumpI(to, cond))) if !cond.is_zero() => to,
            Ok(Some(Outcome::JumpI(..))) => {
                m.pc = pc + 1;
                continue;
            }
            _ => return None,
        };
        let to = to.as_usize().filter(|to| prog.jumpdests.contains(to))?;
        let read = |&(src, len): &(usize, usize)| {
            let bytes = prog
                .code
                .get(src..src.saturating_add(len).min(prog.code.len()));
            let found = |w: &[u8]| usize::from(w[0]) << 8 | usize::from(w[1]) == to;
            bytes.is_some_and(|bytes| bytes.windows(2).any(found))
        };
        match open.iter().find(|b| b.start <= pc && pc < b.end) {
            // A jump whose target was pushed is a call or a return. A trace follows one path
            // of it and would stand for all of them.
            Some(b) if copied.iter().any(read) => return Some((b.id, to)),
            _ => m.pc = to,
        }
    }
    None
}

fn table_jumps(
    prog: &Program,
    open: &[&cfg::Block],
    entries: &mut Vec<(u32, usize)>,
    refuse_value: &mut HashSet<u32>,
) -> HashMap<usize, Vec<usize>> {
    let pushed = prog.insns.iter().filter_map(|i| i.imm);
    let mut selectors: BTreeSet<u32> = pushed
        .filter(|v| v.bits() <= 32)
        .map(|v| v.low_u64() as u32)
        .collect();
    let words = prog.code.windows(4);
    selectors.extend(words.map(|w| u32::from_be_bytes([w[0], w[1], w[2], w[3]])));
    let mut host = Host::controlled(U256::ONE, U256::ONE, vec![0; TRACE_CALLDATA], U256::ZERO);
    let mut jumps: HashMap<usize, Vec<(u32, usize)>> = HashMap::new();
    let mut paid = host.clone();
    paid.callvalue = U256::ONE;
    for &selector in &selectors {
        host.calldata[..4].copy_from_slice(&selector.to_be_bytes());
        paid.calldata[..4].copy_from_slice(&selector.to_be_bytes());
        if let Some((block, to)) = table_jump(prog, open, &host) {
            jumps.entry(block).or_default().push((selector, to));
            // A function the table sends nowhere once a wei comes with the call refuses value.
            if table_jump(prog, open, &paid) != Some((block, to)) {
                refuse_value.insert(selector);
            }
        }
    }
    let mut targets = HashMap::new();
    for (block, taken) in jumps {
        // A jump that only some selectors reach was taken after the selector matched the
        // table. Its target is that selector's function.
        if taken.len() < selectors.len() {
            entries.extend(&taken);
        }
        let blocks = taken.iter().filter_map(|(_, to)| prog.target_block(*to));
        let blocks: BTreeSet<usize> = blocks.collect();
        targets.insert(block, blocks.into_iter().collect());
    }
    targets
}

// Cap computed jump expansion so pathological contracts stay bounded; returning None
// leaves the block in `rec.unresolved_jumps` instead of silently truncating targets.
const MAX_JUMP_CANDIDATES: usize = 512;

fn select_jump_candidates(
    pcs: &[usize],
    block_at_pc: &BTreeMap<usize, usize>,
) -> Option<Vec<usize>> {
    if pcs.is_empty() || pcs.len() > MAX_JUMP_CANDIDATES {
        return None;
    }
    let cands: Vec<usize> = pcs
        .iter()
        .filter_map(|pc| block_at_pc.get(pc).copied())
        .collect();
    (cands.len() == pcs.len()).then_some(cands)
}

fn embedded_regions(prog: &Program, rec: &Recovered) -> Vec<(usize, usize)> {
    let mut out: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut read: HashSet<usize> = HashSet::new();
    for u in std::iter::once(&rec.main).chain(rec.functions.values()) {
        for n in &u.nodes {
            if !read.insert(n.block) {
                continue;
            }
            let b = &prog.blocks[n.block];
            let mut st: Vec<Option<U256>> = Vec::new();
            for (i, ins) in prog.block_insns(b).iter().enumerate() {
                if let (op::CODECOPY, true, [.., len, off, _]) = (ins.opcode, i >= 3, &st[..]) {
                    let region = off
                        .and_then(|v| v.as_usize())
                        .zip(len.and_then(|v| v.as_usize()));
                    if let Some((off, len)) = region {
                        let inside = off
                            .checked_add(len)
                            .is_some_and(|end| end <= prog.code.len());
                        if len >= 64 && inside && off >= b.end {
                            out.insert((off, len));
                        }
                    }
                }
                metadata::constant_step(&mut st, ins);
            }
        }
    }
    out.into_iter().collect()
}

fn element_types(functions: &[Function]) -> HashMap<U256, String> {
    // Writes decide when there are any.
    // A read mask may be ABI packing. A write mask never is.
    #[derive(Default)]
    struct Accesses {
        write_widths: BTreeSet<u32>,
        flags: Vec<U256>,
        other_write: bool,
        read_widths: BTreeSet<u32>,
        packed: bool,
    }
    let mut seen: HashMap<U256, Accesses> = HashMap::new();
    let width_of = |mask: U256| -> Option<u32> {
        let cleared = !mask;
        cleared.is_low_mask().then(|| cleared.bits())
    };
    for f in functions {
        let Some(l) = &f.lifted else { continue };
        for nd in &l.nodes {
            for s in &nd.stmts {
                let Stmt::SStore {
                    key,
                    val,
                    transient: false,
                    ..
                } = s
                else {
                    continue;
                };
                let Some(root) = emit::element_root(*key) else {
                    continue;
                };
                if ssa::field_writes(*key, *val)
                    .iter()
                    .any(|w| w.bit_offset > 0)
                {
                    seen.entry(root).or_default().packed = true;
                }
                let keeps = |e: ExprId| -> Option<u32> {
                    let Node::Op(op::AND, w) = expr::node(e) else {
                        return None;
                    };
                    for (a, b) in [(w[0], w[1]), (w[1], w[0])] {
                        if let (Node::SLoad(k, false, _), Some(m)) =
                            (expr::node(a), expr::as_const(b))
                        {
                            if k == *key {
                                return width_of(m);
                            }
                        }
                    }
                    None
                };
                let (bits, value) = match expr::node(*val) {
                    Node::Op(op::OR, v) => match (keeps(v[1]), keeps(v[0])) {
                        (Some(b), _) => (b, Some(v[0])),
                        (_, Some(b)) => (b, Some(v[1])),
                        _ => continue,
                    },
                    _ => match keeps(*val) {
                        Some(b) => (b, None),
                        None => continue,
                    },
                };
                let e = seen.entry(root).or_default();
                e.write_widths.insert(bits);
                match value.map(expr::as_const) {
                    None => e.flags.push(U256::ZERO),
                    Some(Some(c)) if c.is_zero() || c == U256::ONE => e.flags.push(c),
                    Some(_) => e.other_write = true,
                }
            }
            for root in lift::roots(nd) {
                let mut stack = vec![root.expr];
                let mut visited = HashSet::new();
                let mut cut: HashSet<ExprId> = HashSet::new();
                while let Some(x) = stack.pop() {
                    if !visited.insert(x) || visited.len() > 20_000 {
                        continue;
                    }
                    cut.extend(selector_cut(&root, x));
                    if x == root.expr && root.payload {
                        stack.extend(read_parts(x));
                        continue;
                    }
                    if cut.contains(&x) {
                        stack.extend(read_parts(x));
                        continue;
                    }
                    let above = ssa::field_read(x).filter(|f| f.bit_offset > 0);
                    if let Some(root) = above.and_then(|f| emit::element_root(f.key)) {
                        seen.entry(root).or_default().packed = true;
                    }
                    if let Node::Op(op::AND, v) = expr::node(x) {
                        for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                            if let (Node::SLoad(k, false, _), Some(m)) =
                                (expr::node(a), expr::as_const(b))
                            {
                                if m.is_low_mask() {
                                    if let Some(root) = emit::element_root(k) {
                                        seen.entry(root).or_default().read_widths.insert(m.bits());
                                    }
                                }
                            }
                        }
                    }
                    stack.extend(read_parts(x));
                }
            }
        }
    }
    seen.into_iter()
        .filter_map(|(root, a)| {
            let widths = if a.write_widths.is_empty() {
                a.read_widths
            } else {
                a.write_widths
            };
            if a.packed {
                return Some((root, "uint256".to_string()));
            }
            let w = *widths.iter().next()?;
            if widths.len() != 1 {
                return None;
            }
            let ty = if w == 8 && !a.other_write && a.flags.contains(&U256::ONE) {
                "bool".to_string()
            } else if w == 160 {
                "address".to_string()
            } else if w < 256 && w % 8 == 0 {
                format!("uint{}", w)
            } else {
                return None;
            };
            Some((root, ty))
        })
        .collect()
}

fn element_type(ty: &str) -> Option<String> {
    let t = if let Some(elem) = ty.strip_suffix("[]") {
        elem
    } else if ty.starts_with("mapping(") {
        ty.rsplit("=> ").next()?.trim_end_matches(')')
    } else {
        return None;
    };
    (t == "bool" || t == "address" || (t.starts_with("uint") && t != "uint256"))
        .then(|| t.to_string())
}

fn is_array_resizer(l: &Lifted) -> bool {
    let k = l.ret_slot.map(|k| k as usize).unwrap_or(l.n_args);
    let is_arg = |e: ExprId| matches!(expr::node(e), Node::Arg(i) if (i as usize) < k);
    let mut stores_arg_to_arg = false;
    let mut clears = false;
    for nd in &l.nodes {
        for s in &nd.stmts {
            match s {
                Stmt::SStore { key, val, .. } if is_arg(*key) && is_arg(*val) => {
                    stores_arg_to_arg = true;
                }
                Stmt::SStore { key, val, .. }
                    if expr::as_const(*val) == Some(U256::ZERO) && !expr::is_const(*key) =>
                {
                    clears = true;
                }
                Stmt::Internal { .. } => clears = true,
                Stmt::Call { .. } | Stmt::Log { .. } | Stmt::Create { .. } => return false,
                _ => {}
            }
        }
    }
    k == 2 && stores_arg_to_arg && clears
}

fn name_storage_from_getters(
    functions: &[Function],
    storage: &mut [StorageVar],
    layout: MappingLayout,
) {
    let mut taken: HashSet<String> = storage.iter().map(|s| s.name.clone()).collect();
    for f in functions {
        let (FnKind::External, Some(sig), Some(l)) = (f.kind, &f.signature, &f.lifted) else {
            continue;
        };
        let raw = sigs::name_of(sig);
        let name = match raw.strip_prefix("get") {
            Some(rest) if rest.chars().next().is_some_and(|c| c.is_ascii_uppercase()) => {
                let mut cs = rest.chars();
                let first = cs
                    .next()
                    .map(|c| c.to_ascii_lowercase())
                    .unwrap_or_default();
                format!("{first}{}", cs.as_str())
            }
            _ => raw.to_string(),
        };
        if name.is_empty()
            || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            || taken.contains(&name)
        {
            continue;
        }
        let effectful = l.nodes.iter().any(|nd| {
            nd.stmts.iter().any(|s| {
                matches!(
                    s,
                    Stmt::SStore { .. }
                        | Stmt::Log { .. }
                        | Stmt::Create { .. }
                        | Stmt::Internal { .. }
                ) || matches!(s, Stmt::Call { kind, .. } if *kind != op::STATICCALL)
            }) || matches!(nd.term, Term::SelfDestruct(_))
        });
        if effectful {
            continue;
        }
        let mut returned: Vec<ExprId> = Vec::new();
        for nd in &l.nodes {
            if let Term::Return { data: Some(w), .. } = &nd.term {
                if w.len() != 1 {
                    returned.clear();
                    break;
                }
                if !returned.contains(&w[0]) {
                    returned.push(w[0]);
                }
            }
        }
        let [word] = returned.as_slice() else {
            continue;
        };
        let mut word = *word;
        let mut tested = false;
        if let Node::Op(op::ISZERO, v) = expr::node(word) {
            if let Node::Op(op::ISZERO, w) = expr::node(v[0]) {
                word = w[0];
                tested = true;
            }
        }
        let returned = word;
        let word = match expr::node(word) {
            Node::Op(op::AND, v) if expr::as_const(v[1]).is_some_and(|m| m.is_low_mask()) => v[0],
            Node::Op(op::AND, v) if expr::as_const(v[0]).is_some_and(|m| m.is_low_mask()) => v[1],
            _ => word,
        };
        let read = ssa::field_read(returned)
            .map(|f| (f.key, Some((f.bit_offset / 8, f.bits))))
            .or_else(|| match expr::node(word) {
                Node::SLoad(key, false, _) => Some((key, None)),
                _ => None,
            });
        let member_of = read.and_then(|(key, part)| {
            let path = ssa::slot_path(key, layout)?;
            let var = storage.iter().position(|s| {
                !s.members.is_empty() && U256::from_hex_str(&s.slot) == Some(path.root)
            })?;
            let depth = element_depth(&storage[var].ty);
            let (offset, nested) = match path.steps.get(depth..)?.split_first() {
                Some((Step::Offset(o), nested)) => (*o, nested),
                _ => (0, &path.steps[depth..]),
            };
            Some((var, offset, part, !nested.is_empty()))
        });
        if let Some((var, offset, part, nested)) = member_of {
            let Some(member) = storage[var].members.iter_mut().find(|m| m.offset == offset) else {
                continue;
            };
            if member.holds_many() != nested {
                continue;
            }
            let field = part.and_then(|(byte, bits)| {
                member
                    .fields
                    .iter()
                    .position(|f| f.offset == byte && f.bits == bits)
            });
            let ty = match field {
                Some(i) => member.fields[i].ty.clone(),
                None => member.ty.clone(),
            };
            let target = match field {
                Some(i) => &mut member.fields[i].name,
                None if member.fields.is_empty() => &mut member.name,
                None => continue,
            };
            let predicate = tested && ty != "bool" && ty != "uint8";
            if target.starts_with("field") && !predicate {
                *target = name.clone();
                taken.insert(name);
            }
            continue;
        }
        let field = emit::packed_read(word);
        let root: Option<U256> = match (field, expr::node(word)) {
            (Some((k, _, _)), _) => Some(k),
            (None, Node::SLoad(key, false, _)) => match expr::node(key) {
                Node::Const(k) => emit::array_element(k).map(|(s, _)| s).or(Some(k)),
                _ => emit::element_root(key).or_else(|| {
                    ssa::slot_path(key, layout)
                        .filter(|p| {
                            p.steps
                                .iter()
                                .all(|s| matches!(s, ssa::Step::Key(_) | ssa::Step::Index(_)))
                        })
                        .map(|p| p.root)
                }),
            },
            _ => None,
        };
        let Some(root) = root else { continue };
        let Some(var) = storage.iter_mut().find(|s| {
            U256::from_hex_str(&s.slot).or_else(|| U256::from_dec_str(&s.slot)) == Some(root)
        }) else {
            continue;
        };
        match field {
            Some((_, off, bits)) => {
                let prefix = format!("{}_", var.name);
                let Some(fld) = var
                    .fields
                    .iter_mut()
                    .find(|x| x.offset == off && x.bits == bits)
                else {
                    continue;
                };
                if !fld.name.starts_with(&prefix) {
                    continue;
                }
                fld.name = name.clone();
            }
            None => {
                let shallow = match expr::node(word) {
                    Node::SLoad(key, false, _) => ssa::slot_path(key, layout)
                        .is_some_and(|p| p.steps.len() < element_depth(&var.ty)),
                    _ => false,
                };
                if !var.name.starts_with("stor_") || !var.fields.is_empty() || shallow {
                    continue;
                }
                var.name = name.clone();
            }
        }
        taken.insert(name);
    }
}

fn element_depth(ty: &str) -> usize {
    ty.matches("mapping(").count() + ty.matches("[]").count()
}

#[derive(Clone, Debug, Default)]
pub struct Callees {
    pub returns: HashMap<usize, Vec<String>>,
    pub params: std::sync::Arc<HashMap<usize, Vec<String>>>,
    pub names: HashMap<usize, String>,
    pub free_pointer: bool,
    pub reads: std::sync::Arc<HashMap<usize, lift::MemoryReads>>,
    pub code: std::sync::Arc<Vec<u8>>,
}

fn callee_reads(
    functions: &[Function],
    checked_indices: bool,
) -> HashMap<usize, lift::MemoryReads> {
    let internal: Vec<(usize, &Lifted)> = functions
        .iter()
        .filter(|f| f.kind == FnKind::Internal)
        .filter_map(|f| f.lifted.as_ref().map(|l| (f.pc, l)))
        .collect();
    let mut reads: HashMap<usize, lift::MemoryReads> = internal
        .iter()
        .map(|(pc, _)| (*pc, lift::MemoryReads::default()))
        .collect();
    loop {
        let mut changed = false;
        for (pc, l) in &internal {
            let now = l.entry_reads(checked_indices, &|callee| reads.get(&callee));
            if reads.get(pc) != Some(&now) {
                reads.insert(*pc, now);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    reads
}

impl Callees {
    #[must_use]
    pub fn of(functions: &[Function], compiler: compiler::Kind) -> Callees {
        let internal = || functions.iter().filter(|f| f.kind == FnKind::Internal);
        let declared = |f: &Function| -> Vec<String> {
            let ty = |i: usize| f.params.get(i).map_or("uint256", |p| p.ty.as_str());
            (0..f.n_args).map(|i| ty(i).to_string()).collect()
        };
        let params: HashMap<usize, Vec<String>> = internal().map(|f| (f.pc, declared(f))).collect();
        Callees {
            returns: internal().map(|f| (f.pc, f.returns.clone())).collect(),
            params: std::sync::Arc::new(params),
            names: functions
                .iter()
                .filter(|f| matches!(f.kind, FnKind::Internal | FnKind::Orphan))
                .map(|f| (f.pc, f.name.clone()))
                .collect(),
            free_pointer: compiler == compiler::Kind::Solc,
            reads: std::sync::Arc::new(callee_reads(functions, compiler == compiler::Kind::Vyper)),
            code: std::sync::Arc::default(),
        }
    }
}

fn call_starts(l: &Lifted) -> Vec<ExprId> {
    let stmts = l.nodes.iter().flat_map(|nd| nd.stmts.iter());
    let start = |s: &Stmt| match s {
        Stmt::Call { in_off, .. } => Some(*in_off),
        _ => None,
    };
    stmts.filter_map(start).collect()
}

pub fn make_names(
    f: &Function,
    storage: &[StorageVar],
    layout: MappingLayout,
    loaders: &HashMap<usize, U256>,
    callees: &Callees,
) -> Names {
    let mut n = Names {
        layout,
        callee_names: callees.names.clone(),
        callee_params: callees.params.clone(),
        callee_reads: Some(callees.reads.clone()),
        code: callees.code.clone(),
        call_starts: f.lifted.iter().flat_map(call_starts).collect(),
        blocks: f
            .lifted
            .as_ref()
            .filter(|_| callees.free_pointer)
            .map(emit::number_blocks),
        in_helper: matches!(f.kind, FnKind::Internal | FnKind::Orphan),
        ..Default::default()
    };
    if f.kind != FnKind::Internal {
        /* A fixed list of words lies in the call data one word after another, so each
        argument after it lies that much further on, and each word of it is an element. */
        let mut past = 0;
        for p in &f.params {
            let fixed = p.ty.strip_suffix(']').and_then(|ty| ty.rsplit_once('['));
            let fixed = fixed.and_then(|(element, count)| {
                let whole = !element.contains(['[', '(']) && element != "bytes";
                Some((element, count.parse::<u32>().ok().filter(|_| whole)?))
            });
            match fixed {
                Some((element, count)) => {
                    for j in 0..count {
                        n.params
                            .insert(p.index + past + j, format!("{}[{j}]", p.name));
                        n.param_types
                            .insert(p.index + past + j, element.to_string());
                    }
                    past += count.saturating_sub(1);
                }
                /* A struct of fixed parts lies in the head part by part. The text
                reads each from the call data as the code does, so none has a name,
                and what follows lies that much further on. */
                None if head_size(&p.ty) > 1 => past += head_size(&p.ty) - 1,
                None => {
                    n.params.insert(p.index + past, p.name.clone());
                    n.param_types.insert(p.index + past, p.ty.clone());
                }
            }
        }
    }
    // A parameter declared narrower than a word packs to fewer bytes than the word it is.
    let narrow = |ty: &str| match ty {
        "address" | "bool" => true,
        "uint256" | "int256" | "bytes32" => false,
        _ => {
            let width = |prefix: &str| ty.strip_prefix(prefix).and_then(|w| w.parse::<u32>().ok());
            width("uint").or(width("int")).or(width("bytes")).is_some()
        }
    };
    n.narrow.extend(
        f.params
            .iter()
            .filter(|p| narrow(&p.ty))
            .map(|p| p.name.clone()),
    );
    n.bool_returns = f.returns.iter().map(|t| t == "bool").collect();
    n.return_types = f.returns.clone();
    n.bools.extend(f.bool_vars.iter().map(|v| expr::var(*v)));
    if let Some(l) = &f.lifted {
        let mut seqs: Vec<u32> = l
            .nodes
            .iter()
            .flat_map(|nd| nd.stmts.iter())
            .filter_map(|st| match st {
                Stmt::Call { seq, .. } | Stmt::Create { seq, .. } | Stmt::Internal { seq, .. } => {
                    Some(*seq)
                }
                _ => None,
            })
            .collect();
        seqs.sort_unstable();
        seqs.dedup();
        let mut m = n.seqs.borrow_mut();
        for (i, sq) in seqs.iter().enumerate() {
            m.insert(*sq, i as u32 + 1);
        }
    }
    if let Some(l) = &f.lifted {
        let k = ssa::arity(l);
        for i in 0..k {
            let index = k - 1 - i;
            let own = f.params.get(index).filter(|_| f.kind == FnKind::Internal);
            let name = match own {
                Some(p) => p.name.clone(),
                None => format!("arg{index}"),
            };
            n.args.insert(i as u32, name);
            if let Some(p) = own {
                n.arg_types.insert(i as u32, p.ty.clone());
            }
        }
    }
    for s in storage {
        if let Some(slot) = U256::from_hex_str(&s.slot).or_else(|| U256::from_dec_str(&s.slot)) {
            n.storage.insert(slot, s.name.clone());
            if s.fields.is_empty() && s.members.is_empty() {
                n.storage_types.insert(slot, s.ty.clone());
            }
            if s.ty.ends_with("[]") && s.fixed_array {
                n.array_bases.insert(slot);
            }
            if s.ty.ends_with("[]") && !s.fixed_array {
                n.dyn_arrays.insert(slot);
            }
            if let Some(t) = element_type(&s.ty) {
                n.elem_types.insert(slot, t);
            }
            for fld in &s.fields {
                n.fields
                    .insert((slot, fld.offset, fld.bits), fld.name.clone());
                n.field_types
                    .insert((slot, fld.offset, fld.bits), fld.ty.clone());
                if fld.ty == "bool" {
                    n.bool_fields.insert((slot, fld.offset, fld.bits));
                }
            }
            if !s.members.is_empty() {
                n.struct_depth.insert(slot, element_depth(&s.ty));
            }
            for member in &s.members {
                n.members.insert((slot, member.offset), member.name.clone());
                let narrow = emit::element_width(&member.ty).filter(|bits| *bits < 256);
                for bits in narrow.into_iter().chain((member.ty == "bool").then_some(1)) {
                    n.member_fields
                        .insert((slot, member.offset, 0, bits), member.name.clone());
                }
                for fld in &member.fields {
                    n.member_fields.insert(
                        (slot, member.offset, fld.offset, fld.bits),
                        fld.name.clone(),
                    );
                }
            }
        }
    }
    if let Some(l) = &f.lifted {
        for nd in &l.nodes {
            for st in &nd.stmts {
                if let Stmt::Internal {
                    callee, results, ..
                } = st
                {
                    if let (Some(k), [r]) = (loaders.get(callee), results.as_slice()) {
                        let name = n
                            .storage
                            .get(k)
                            .cloned()
                            .unwrap_or_else(|| format!("stor_{}", k.to_decimal()));
                        n.aliases.insert(*r, name);
                    }
                    if let Some(tys) = callees.returns.get(callee) {
                        for (r, ty) in results.iter().zip(tys) {
                            if ty == "bool" && !expr::is_const(*r) {
                                n.bools.insert(*r);
                            }
                        }
                    }
                }
            }
        }
    }
    n
}

fn refine_types(functions: &mut [Function], env: &TypeEnv) {
    for f in functions.iter_mut() {
        let Some(l) = &f.lifted else { continue };
        match f.kind {
            FnKind::External => {
                if f.signature.is_none() {
                    refine_params(f.pc, &mut f.params, env);
                    whole_words(f.pc, &mut f.params, env);
                }
                refine_returns(&mut f.returns, l, f.pc, env);
            }
            FnKind::Internal => {
                f.params = internal_params(l, f.pc, f.n_args, env);
                refine_results(&mut f.returns, f.pc, env);
                whole_results(&mut f.returns, l);
            }
            _ => {}
        }
        f.bool_vars = bool_vars(f.pc, l, env);
    }
    widen_whole_arguments(functions);
}

fn whole_type(ty: &str) -> Option<&'static str> {
    match Ty::declared(ty)? {
        Ty::Uint(256) | Ty::Int(256) | Ty::Bytes(32) => None,
        Ty::Uint(_) | Ty::Address | Ty::Bool => Some("uint256"),
        Ty::Int(_) => Some("int256"),
        Ty::Bytes(_) => Some("bytes32"),
        _ => None,
    }
}

fn takes_cut(step: ExprId, operand: ExprId, t: Ty) -> bool {
    let low = match t {
        Ty::Uint(bits) | Ty::Int(bits) => bits,
        Ty::Address => 160,
        Ty::Bool => 1,
        _ => 0,
    };
    let number = |e: ExprId| {
        expr::as_const(e)
            .filter(U256::fits_u64)
            .map(|c| c.low_u64())
    };
    match (expr::node(step), t) {
        (Node::Op(op::ISZERO, _), Ty::Bool) => true,
        // An account is asked for by the low twenty bytes of the word that names it.
        (Node::Op(op::BALANCE | op::EXTCODESIZE | op::EXTCODEHASH, v), Ty::Address) => {
            v[0] == operand
        }
        (Node::Op(op::AND, v), Ty::Bytes(bytes)) => {
            let masks = v.iter().filter_map(|m| expr::as_const(*m));
            masks
                .filter_map(types::high_mask_bytes)
                .any(|kept| kept <= bytes)
        }
        (Node::Op(op::AND, v), _) => {
            let masks = v.iter().filter_map(|m| expr::as_const(*m));
            masks.filter(U256::is_low_mask).any(|m| m.bits() <= low)
        }
        (Node::Op(op::SIGNEXTEND, v), _) if v[1] == operand => {
            number(v[0]).is_some_and(|k| 8 * (k + 1) <= u64::from(low))
        }
        (Node::Op(op::SHL, v), _) if v[1] == operand => {
            number(v[0]).is_some_and(|by| by + u64::from(low) >= 256)
        }
        _ => false,
    }
}

/* The values a statement uses of an argument as a whole word. A call goes to the low
twenty bytes of the word it is given, so the account called is no such use, and an
argument handed on to a helper that declares the same type is taken as that helper
takes it. */
fn used_whole(
    s: &Stmt,
    argument: ExprId,
    t: Ty,
    same_type: impl Fn(usize, usize) -> bool,
) -> Vec<ExprId> {
    let mut values = lift::stmt_exprs(s);
    let mut leave_out = |value: ExprId| {
        if let Some(at) = values.iter().position(|v| *v == value) {
            values.remove(at);
        }
    };
    match s {
        Stmt::Call { addr, .. } if t == Ty::Address => leave_out(*addr),
        Stmt::Internal { callee, args, .. } => {
            let handed_on = args.iter().enumerate();
            let handed_on = handed_on.filter(|(j, v)| **v == argument && same_type(*callee, *j));
            for (_, value) in handed_on {
                leave_out(*value);
            }
        }
        _ => {}
    }
    values
}

// A helper may take an argument cut to its type at every use, and then the type loses
// nothing whatever its callers hand in.
fn taken_whole(
    l: &Lifted,
    argument: ExprId,
    t: Ty,
    same_type: impl Fn(usize, usize) -> bool,
) -> bool {
    let mut pending: Vec<ExprId> = Vec::new();
    for nd in &l.nodes {
        let stated = nd.stmts.iter();
        pending.extend(stated.flat_map(|s| used_whole(s, argument, t, &same_type)));
        pending.extend(lift::term_exprs(&nd.term));
    }
    pending.extend(l.edge_assigns.values().flatten().map(|(_, v)| *v));
    if pending.contains(&argument) {
        return true;
    }
    let mut seen = HashSet::new();
    while let Some(x) = pending.pop() {
        if !seen.insert(x) {
            continue;
        }
        let parts = read_parts(x);
        if parts.contains(&argument) && !takes_cut(x, argument, t) {
            return true;
        }
        pending.extend(parts);
    }
    false
}

struct CallOf {
    caller: usize,
    args: Vec<ExprId>,
}

struct Widened {
    function: usize,
    param: usize,
    ty: &'static str,
}

/* A value handed to a helper fits the helper's type where the caller holds it under
that type itself, as one of its own arguments, or where the code cut it to the type. */
fn fits_at_call(from: &Function, value: ExprId, ty: &str, t: Ty) -> bool {
    let own = |index: Option<usize>| {
        let declared = index.and_then(|i| from.params.get(i));
        declared.is_some_and(|p| p.ty == ty)
    };
    let arity = from.lifted.as_ref().map_or(0, ssa::arity);
    match expr::node(value) {
        Node::Arg(i) if from.kind == FnKind::Internal => own(arity.checked_sub(1 + i as usize)),
        Node::CallDataLoad(at) if from.kind == FnKind::External => {
            own(emit::calldata_word_index(at).map(|i| i as usize))
        }
        _ => types::is_cut_to(value, t),
    }
}

fn calls_of_helpers(functions: &[Function]) -> HashMap<usize, Vec<CallOf>> {
    let mut calls: HashMap<usize, Vec<CallOf>> = HashMap::new();
    for (caller, f) in functions.iter().enumerate() {
        let nodes = f.lifted.iter().flat_map(|l| l.nodes.iter());
        for s in nodes.flat_map(|nd| nd.stmts.iter()) {
            if let Stmt::Internal { callee, args, .. } = s {
                // The values are copied out: the types of `functions` are changed
                // while these are still read.
                let args = args.clone();
                calls
                    .entry(*callee)
                    .or_default()
                    .push(CallOf { caller, args });
            }
        }
    }
    calls
}

fn arguments_to_widen(functions: &[Function], calls: &HashMap<usize, Vec<CallOf>>) -> Vec<Widened> {
    let mut widened = Vec::new();
    for (function, f) in functions.iter().enumerate() {
        let Some(l) = f.lifted.as_ref().filter(|_| f.kind == FnKind::Internal) else {
            continue;
        };
        let arity = ssa::arity(l);
        for (param, p) in f.params.iter().enumerate() {
            let (Some(ty), Some(t)) = (whole_type(&p.ty), Ty::declared(&p.ty)) else {
                continue;
            };
            let Some(depth) = arity.checked_sub(1 + param) else {
                continue;
            };
            let argument = expr::intern(Node::Arg(depth as u32));
            let made = calls.get(&f.pc).map_or(&[][..], Vec::as_slice);
            let fitting = |call: &CallOf| {
                let handed = call.args.get(param);
                handed.is_some_and(|v| fits_at_call(&functions[call.caller], *v, &p.ty, t))
            };
            let safe = !made.is_empty() && made.iter().all(fitting);
            let same_type = |callee: usize, place: usize| {
                let helper = functions.iter().find(|h| h.pc == callee);
                let declared = helper.and_then(|h| h.params.get(place));
                declared.is_some_and(|d| d.ty == p.ty)
            };
            if !safe && taken_whole(l, argument, t, same_type) {
                widened.push(Widened {
                    function,
                    param,
                    ty,
                });
            }
        }
    }
    widened
}

/* A helper's argument is declared narrower than a word only where that loses nothing:
the helper takes nothing of it but the cut value, or every call hands in a value that
fits. Declared narrow otherwise, the text would cut at the call what the code hands on
whole. One helper hands its argument on to the next, so this is done until no type
changes. */
fn widen_whole_arguments(functions: &mut [Function]) {
    let calls = calls_of_helpers(functions);
    loop {
        let widened = arguments_to_widen(functions, &calls);
        if widened.is_empty() {
            return;
        }
        for Widened {
            function,
            param,
            ty,
        } in widened
        {
            functions[function].params[param].ty = ty.to_string();
        }
    }
}

// The word of the call's head an argument starts at: one before it may take several.
fn head_word(params: &[Param], at: usize) -> u32 {
    let further = params[..at].iter().map(|p| head_size(&p.ty) - 1);
    params[at].index + further.sum::<u32>()
}

fn refine_params(pc: usize, params: &mut [Param], env: &TypeEnv) {
    for at in 0..params.len() {
        let word = head_word(params, at);
        let p = &mut params[at];
        if p.ty == "address" || p.ty.starts_with("uint") {
            if let Some(t) = env.param_type(pc, word) {
                p.ty = t;
            }
        } else if p.ty == "bool" && env.param_is_numeric(pc, word) {
            p.ty = env
                .param_type(pc, word)
                .unwrap_or_else(|| "uint256".to_string());
        }
    }
}

// An argument the code cuts to a type but does not hold to it is the word it is cut from.
fn whole_words(pc: usize, params: &mut [Param], env: &TypeEnv) {
    for at in 0..params.len() {
        if env.param_proven(pc, head_word(params, at)) {
            continue;
        }
        let p = &mut params[at];
        let width = |prefix: &str| {
            p.ty.strip_prefix(prefix)
                .is_some_and(|n| n.parse::<u32>().is_ok())
        };
        if p.ty == "address" || p.ty == "bool" || width("uint") {
            p.ty = "uint256".to_string();
        } else if width("int") {
            p.ty = "int256".to_string();
        } else if width("bytes") {
            p.ty = "bytes32".to_string();
        }
    }
}

fn refine_returns(returns: &mut [String], l: &Lifted, pc: usize, env: &TypeEnv) {
    let rets: Vec<&[ExprId]> = l
        .nodes
        .iter()
        .filter_map(|nd| match &nd.term {
            Term::Return { data: Some(w), .. } => Some(w.as_slice()),
            _ => None,
        })
        .collect();
    if env.vyper() {
        for ty in returns.iter_mut() {
            if ty.starts_with("uint") && ty != "uint256" {
                *ty = "uint256".into();
            }
        }
    }
    if rets.is_empty() || rets.iter().any(|w| w.len() != returns.len()) {
        return;
    }
    let joined = ssa::phi_defs(l);
    for (i, ty) in returns.iter_mut().enumerate() {
        let t = rets
            .iter()
            .fold(Ty::Unknown, |t, w| t.join(env.type_of(w[i], pc)));
        if ty == "address" && t == Ty::Uint(160) {
            *ty = "uint160".into();
        }
        if ty != "uint256" {
            continue;
        }
        let on_every_path =
            |w: &&[ExprId]| cut_on_every_path(w[i], t, &joined, &mut HashSet::new());
        let cut = rets.iter().all(on_every_path);
        if let Some(t) = t.solidity().filter(|_| cut) {
            *ty = t;
        }
    }
}

// A value that is one of several, by the path the code took, is cut where each of them is.
fn cut_on_every_path(
    e: ExprId,
    t: Ty,
    joined: &HashMap<ExprId, Vec<ExprId>>,
    seen: &mut HashSet<ExprId>,
) -> bool {
    match joined.get(&e) {
        // One that comes round a loop to itself adds no value of its own.
        Some(_) if !seen.insert(e) => true,
        Some(values) => values
            .iter()
            .all(|v| cut_on_every_path(*v, t, joined, seen)),
        None => types::is_cut_to(e, t),
    }
}

fn internal_params(l: &Lifted, pc: usize, n_args: usize, env: &TypeEnv) -> Vec<Param> {
    let arity = ssa::arity(l);
    let direct = function::internal_param_types(l, n_args);
    (0..n_args)
        .map(|i| {
            // An address the helper also takes bits above 160 from is a whole word.
            let wide = env.arg_bits(pc, arity, i) > 160;
            let ty = match direct.get(i) {
                Some(t) if t != "uint256" && !(t == "address" && wide) => t.clone(),
                _ => env
                    .arg_type(pc, arity, i)
                    .unwrap_or_else(|| "uint256".to_string()),
            };
            Param {
                index: i as u32,
                ty,
                name: format!("arg{}", i),
            }
        })
        .collect()
}

fn refine_results(returns: &mut [String], pc: usize, env: &TypeEnv) {
    for (i, ty) in returns.iter_mut().enumerate() {
        if ty == "uint256" {
            if let Some(t) = env.result_type(pc, i as u16) {
                *ty = t;
            }
        }
    }
}

/* What a helper hands back is declared narrower than a word only where the helper cut
it on every way out. Its caller takes the word as it comes, and a narrow type would cut
what the code hands back whole. */
fn whole_results(returns: &mut [String], l: &Lifted) {
    let joined = ssa::phi_defs(l);
    let handed: Vec<&Vec<ExprId>> = l
        .nodes
        .iter()
        .filter_map(|nd| match &nd.term {
            Term::InternalReturn(values) => Some(values),
            _ => None,
        })
        .collect();
    for (i, ty) in returns.iter_mut().enumerate() {
        let (Some(whole), Some(t)) = (whole_type(ty), Ty::declared(ty)) else {
            continue;
        };
        let cut = |values: &&Vec<ExprId>| {
            let value = values.get(i);
            value.is_some_and(|v| cut_on_every_path(*v, t, &joined, &mut HashSet::new()))
        };
        if !handed.iter().all(cut) {
            *ty = whole.to_string();
        }
    }
}

fn bool_vars(pc: usize, l: &Lifted, env: &TypeEnv) -> Vec<u32> {
    let mut vars: Vec<u32> = ssa::phi_defs(l)
        .keys()
        .filter_map(|var| match expr::node(*var) {
            Node::Var(v) if env.var_is_bool(pc, v) => Some(v),
            _ => None,
        })
        .collect();
    vars.sort_unstable();
    vars
}

fn refine_storage_types(
    storage: &mut [StorageVar],
    env: &TypeEnv,
    parts: &PartsRead,
    shifted_arrays: &BTreeSet<U256>,
) {
    fn refine(
        ty: &str,
        root: U256,
        steps: &mut Vec<ShapeStep>,
        env: &TypeEnv,
        parts: &PartsRead,
    ) -> String {
        if let Some(inner) = ty
            .strip_prefix("mapping(")
            .and_then(|r| r.strip_suffix(')'))
        {
            let Some((k, v)) = inner.split_once(" => ") else {
                return ty.to_string();
            };
            steps.push(ShapeStep::Key);
            let kt = if k == "uint256" {
                env.key_type(root, steps).unwrap_or_else(|| k.to_string())
            } else {
                k.to_string()
            };
            let vt = refine(v, root, steps, env, parts);
            steps.pop();
            return format!("mapping({} => {})", kt, vt);
        }
        if let Some(elem) = ty.strip_suffix("[]") {
            steps.push(ShapeStep::Index);
            let et = refine(elem, root, steps, env, parts);
            steps.pop();
            return format!("{}[]", et);
        }
        // A word of which a part above the first is read holds more than one value.
        let shape = Shape {
            root,
            steps: steps.clone(),
            space: SlotSpace::Persistent,
        };
        let above = |fields: &BTreeSet<(u32, u32)>| fields.iter().any(|(at, _)| *at > 0);
        let packed = parts.get(&shape).is_some_and(above);
        if packed && Ty::declared(ty).is_some_and(|t| t != Ty::Uint(256)) {
            return "uint256".to_string();
        }
        let found = match ty == "uint256" && !packed {
            true => env.slot_type(root, steps),
            false => None,
        };
        // A slot a function gives back as it lies holds a whole word, whatever a write
        // to it suggests. Declared narrower, the word would be given back cut.
        let whole = [Ty::Uint(256), Ty::Int(256), Ty::Bytes(32)];
        let narrow = |ty: &str| Ty::declared(ty).is_some_and(|t| !whole.contains(&t));
        let named = found.as_deref().unwrap_or(ty);
        if narrow(named) && parts.get(&shape).is_some_and(|read| read.contains(&WHOLE)) {
            return "uint256".to_string();
        }
        if let Some(found) = found {
            return found;
        }
        // A flag or a short number one write suggests, where another stores a word.
        let short = matches!(Ty::declared(ty), Some(Ty::Bool | Ty::Uint(_)));
        if short && ty != "uint256" && env.slot_filled(root, steps) {
            return "uint256".to_string();
        }
        ty.to_string()
    }
    for var in storage.iter_mut() {
        if !var.fields.is_empty() {
            continue;
        }
        let Some(root) = U256::from_hex_str(&var.slot) else {
            continue;
        };
        // Packed narrow arrays indexed by word (e.g. `arr[i >> 5]`) read/write full
        // 32-byte words at the shifted slot index; declaring them narrow (e.g. `uint8[]`)
        // would double-divide the index in Solidity.
        if shifted_arrays.contains(&root) && var.ty.ends_with("[]") && !var.fixed_array {
            var.ty = "uint256[]".to_string();
            continue;
        }
        var.ty = refine(&var.ty, root, &mut Vec::new(), env, parts);
    }
}

fn hashed_slots(functions: &[Function], layout: MappingLayout) -> BTreeSet<Shape> {
    let mut seen: HashSet<ExprId> = HashSet::new();
    let mut found = BTreeSet::new();
    let mut pending: Vec<ExprId> = Vec::new();
    // Track internal helper parameters that are directly hashed (`keccak(arg)`),
    // so callers passing a struct member slot into a string/bytes helper still mark it hashed.
    let mut helper_hashed_params: HashMap<usize, Vec<usize>> = HashMap::new();
    for f in functions {
        let Some(l) = &f.lifted else { continue };
        let arity = (f.kind == FnKind::Internal).then(|| ssa::arity(l));
        let mut fn_seen: HashSet<ExprId> = HashSet::new();
        let mut fn_stack: Vec<ExprId> = Vec::new();
        for nd in &l.nodes {
            for r in lift::roots(nd) {
                pending.push(r.expr);
                if arity.is_some() {
                    fn_stack.push(r.expr);
                }
            }
        }
        for (_, value) in l.edge_assigns.values().flatten() {
            pending.push(*value);
            if arity.is_some() {
                fn_stack.push(*value);
            }
        }
        if let Some(k) = arity {
            while let Some(e) = fn_stack.pop() {
                if !fn_seen.insert(e) {
                    continue;
                }
                if let Node::Keccak(words, 0) = expr::node(e) {
                    if let [head] = words.as_slice() {
                        if let Node::Arg(depth) = expr::node(*head) {
                            if let Some(param_idx) = k.checked_sub(1 + depth as usize) {
                                helper_hashed_params
                                    .entry(f.pc)
                                    .or_default()
                                    .push(param_idx);
                            }
                        }
                    }
                }
                fn_stack.extend(expr::children(e));
            }
        }
    }
    if !helper_hashed_params.is_empty() {
        for f in functions {
            let Some(l) = &f.lifted else { continue };
            for nd in &l.nodes {
                for st in &nd.stmts {
                    if let Stmt::Internal { callee, args, .. } = st {
                        if let Some(idxs) = helper_hashed_params.get(callee) {
                            for &idx in idxs {
                                if let Some(arg) = args.get(idx) {
                                    if let Some(path) = ssa::slot_path(*arg, layout) {
                                        found.insert(path.shape(SlotSpace::Persistent));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        if let Node::Keccak(words, 0) = expr::node(e) {
            if let [head] = words.as_slice() {
                if let Some(path) = ssa::slot_path(*head, layout) {
                    found.insert(path.shape(SlotSpace::Persistent));
                }
            }
        }
        pending.extend(expr::children(e));
    }
    found
}

#[derive(Default)]
struct ArrayAccessInfo {
    strides: BTreeMap<U256, u64>,
    shifted: BTreeSet<U256>,
}

enum ArrayIndex {
    Const(u64),
    Scaled(u64, u64),
    Shifted,
    Plain,
}

fn scaled_term(e: ExprId) -> Option<(u64, u64)> {
    match expr::node(e) {
        Node::Op(op::MUL, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(_, c)| {
            let k = expr::as_const(c)?.as_usize()? as u64;
            (2..=64).contains(&k).then_some((k, 0))
        }),
        Node::Op(op::SHL, v) => {
            let s = expr::as_const(v[0])?.as_usize()? as u32;
            (1..=6).contains(&s).then_some((1u64 << s, 0))
        }
        Node::Op(op::OR, v) => [(v[0], v[1]), (v[1], v[0])].into_iter().find_map(|(a, b)| {
            let Node::Op(op::SHL, w) = expr::node(a) else {
                return None;
            };
            let s = expr::as_const(w[0])?.as_usize()? as u32;
            if !(1..=6).contains(&s) {
                return None;
            }
            let k = 1u64 << s;
            let c = expr::as_const(b)?.as_usize()? as u64;
            (c < k).then_some((k, c))
        }),
        _ => None,
    }
}

fn classify_array_key(key: ExprId) -> Option<(U256, ArrayIndex)> {
    if let Some(c) = expr::as_const(key) {
        return emit::array_element(c).map(|(root, off)| (root, ArrayIndex::Const(off)));
    }
    match expr::node(key) {
        Node::Keccak(words, 0) if words.len() == 1 => {
            let root = expr::as_const(words[0])?;
            Some((root, ArrayIndex::Const(0)))
        }
        Node::Op(op::ADD, _) => {
            fn flatten_add(e: ExprId, out: &mut Vec<ExprId>) {
                match expr::node(e) {
                    Node::Op(op::ADD, v) => {
                        flatten_add(v[0], out);
                        flatten_add(v[1], out);
                    }
                    _ => out.push(e),
                }
            }
            let mut terms = Vec::new();
            flatten_add(key, &mut terms);
            let mut base: Option<(usize, U256, u64)> = None;
            for (idx, &t) in terms.iter().enumerate() {
                let found = match expr::node(t) {
                    Node::Const(c) => emit::hashed_slot(c)
                        .filter(|(_, k)| *k >= 0)
                        .map(|(root, k)| (root, k as u64)),
                    Node::Keccak(w, 0) if w.len() == 1 => {
                        expr::as_const(w[0]).map(|root| (root, 0))
                    }
                    _ => None,
                };
                if let Some((root, off)) = found {
                    if base.is_some() {
                        return None;
                    }
                    base = Some((idx, root, off));
                }
            }
            let (base_idx, root, mut offset) = base?;
            let mut non_const = Vec::new();
            for (idx, &t) in terms.iter().enumerate() {
                if idx == base_idx {
                    continue;
                }
                if let Some(c) = expr::as_const(t) {
                    if c.fits_u64() && c.low_u64() < 1 << 16 {
                        offset = offset.checked_add(c.low_u64())?;
                    } else {
                        return None;
                    }
                } else {
                    non_const.push(t);
                }
            }
            if non_const.is_empty() {
                return Some((root, ArrayIndex::Const(offset)));
            }
            if non_const.len() == 1 {
                let t = non_const[0];
                let shifted = match expr::node(t) {
                    Node::Op(op::SHR, v) => expr::as_const(v[0]).is_some_and(|s| !s.is_zero()),
                    Node::Op(op::DIV, v) => expr::as_const(v[1]).is_some_and(|d| d > U256::ONE),
                    _ => false,
                };
                if shifted {
                    return Some((root, ArrayIndex::Shifted));
                }
                if let Some((k, extra)) = scaled_term(t) {
                    return Some((root, ArrayIndex::Scaled(k, offset + extra)));
                }
                return Some((root, ArrayIndex::Plain));
            }
            let first = scaled_term(non_const[0]);
            if let Some((k, extra0)) = first {
                let mut total_extra = extra0;
                let mut all_same = true;
                for &t in &non_const[1..] {
                    match scaled_term(t) {
                        Some((k2, ex)) if k2 == k => total_extra += ex,
                        _ => {
                            all_same = false;
                            break;
                        }
                    }
                }
                if all_same {
                    return Some((root, ArrayIndex::Scaled(k, offset + total_extra)));
                }
            }
            Some((root, ArrayIndex::Plain))
        }
        _ => None,
    }
}

fn array_access_info(functions: &[Function]) -> ArrayAccessInfo {
    #[derive(Default)]
    struct Acc {
        strides: BTreeSet<u64>,
        scaled_offsets: BTreeSet<u64>,
        const_offsets: BTreeSet<u64>,
        shifted: bool,
    }
    let mut by_root: BTreeMap<U256, Acc> = BTreeMap::new();
    let mut note = |key: ExprId| {
        if let Some((root, kind)) = classify_array_key(key) {
            let acc = by_root.entry(root).or_default();
            match kind {
                ArrayIndex::Const(off) => {
                    acc.const_offsets.insert(off);
                }
                ArrayIndex::Scaled(k, off) => {
                    acc.strides.insert(k);
                    acc.scaled_offsets.insert(off);
                }
                ArrayIndex::Shifted => {
                    acc.shifted = true;
                    acc.strides.insert(1);
                }
                ArrayIndex::Plain => {
                    acc.strides.insert(1);
                }
            }
        }
    };
    for f in functions {
        let Some(l) = &f.lifted else { continue };
        let mut seen = HashSet::new();
        let mut stack = Vec::new();
        for nd in &l.nodes {
            for st in &nd.stmts {
                if let Stmt::SStore {
                    key,
                    transient: false,
                    ..
                } = st
                {
                    note(*key);
                }
            }
            stack.extend(lift::roots(nd).into_iter().map(|r| r.expr));
        }
        stack.extend(l.edge_assigns.values().flatten().map(|(_, v)| *v));
        while let Some(x) = stack.pop() {
            if !seen.insert(x) || seen.len() > 50_000 {
                continue;
            }
            if let Node::SLoad(key, false, _) = expr::node(x) {
                note(key);
            }
            stack.extend(read_parts(x));
        }
    }
    let mut info = ArrayAccessInfo::default();
    for (root, acc) in by_root {
        if acc.shifted {
            info.shifted.insert(root);
        }
        if acc.strides.len() == 1 {
            let k = *acc.strides.iter().next().unwrap();
            let valid_offsets = acc.scaled_offsets.iter().all(|&o| o < k);
            let multi_field = acc.scaled_offsets.iter().any(|&o| o > 0)
                || acc.const_offsets.iter().any(|&o| o % k > 0);
            if k >= 2 && valid_offsets && multi_field {
                info.strides.insert(root, k);
            }
        }
    }
    info
}

fn elementary_bytes(ty: &str) -> Option<u32> {
    match ty {
        "bool" => Some(1),
        "address" => Some(20),
        _ => {
            if let Some(bits) = ty
                .strip_prefix("uint")
                .or_else(|| ty.strip_prefix("int"))
                .and_then(|n| n.parse::<u32>().ok())
            {
                ((8..=256).contains(&bits) && bits.is_multiple_of(8)).then_some(bits / 8)
            } else if let Some(n) = ty.strip_prefix("bytes").and_then(|n| n.parse::<u32>().ok()) {
                (1..=32).contains(&n).then_some(n)
            } else {
                None
            }
        }
    }
}

fn valid_packed_fields(fields: &[StorageField]) -> bool {
    if fields.is_empty() {
        return false;
    }
    let mut sorted: Vec<(u32, u32)> = Vec::with_capacity(fields.len());
    for f in fields {
        let Some(size) = elementary_bytes(&f.ty) else {
            return false;
        };
        if !f.bits.is_multiple_of(8) || f.bits != 8 * size || f.offset + size > 32 {
            return false;
        }
        sorted.push((f.offset, size));
    }
    sorted.sort_by_key(|(off, _)| *off);
    sorted.windows(2).all(|w| w[0].0 + w[0].1 <= w[1].0)
}

fn element_container(ty: &str, depth: usize) -> String {
    if depth == 0 {
        return "uint256".to_string();
    }
    if let Some(inner) = ty.strip_suffix("[]") {
        return format!("{}[]", element_container(inner, depth - 1));
    }
    let entry = ty
        .strip_prefix("mapping(")
        .and_then(|r| r.strip_suffix(')'))
        .and_then(|inner| inner.split_once(" => "));
    match entry {
        Some((key, value)) => {
            format!("mapping({key} => {})", element_container(value, depth - 1))
        }
        None => ty.to_string(),
    }
}

fn nested_type(
    root: U256,
    steps: &mut Vec<ShapeStep>,
    rest: &[ShapeStep],
    env: &TypeEnv,
) -> String {
    let Some((step, deeper)) = rest.split_first() else {
        return env
            .slot_type(root, steps)
            .unwrap_or_else(|| "uint256".to_string());
    };
    steps.push(*step);
    let ty = match step {
        ShapeStep::Key => {
            let key = env
                .key_type(root, steps)
                .unwrap_or_else(|| "uint256".to_string());
            format!(
                "mapping({key} => {})",
                nested_type(root, steps, deeper, env)
            )
        }
        _ => format!("{}[]", nested_type(root, steps, deeper, env)),
    };
    steps.pop();
    ty
}

type Located<'a> = (&'a Shape, Option<(u32, u32)>);

fn struct_members(
    storage: &mut [StorageVar],
    env: &TypeEnv,
    hashed: &BTreeSet<Shape>,
    parts: &PartsRead,
    signed_parts: &SignedParts,
    array_strides: &BTreeMap<U256, u64>,
) {
    #[derive(Default)]
    struct Member {
        fields: BTreeSet<(u32, u32)>,
        nesting: Vec<ShapeStep>,
    }
    let mut shapes: BTreeMap<U256, Vec<Located<'_>>> = BTreeMap::new();
    for loc in env.locations() {
        let (shape, field) = match loc {
            types::Loc::Slot(shape) => (shape, None),
            types::Loc::Field {
                shape,
                bit_offset,
                bits,
            } => (shape, Some((*bit_offset, *bits))),
            _ => continue,
        };
        if shape.space == SlotSpace::Persistent {
            shapes.entry(shape.root).or_default().push((shape, field));
        }
    }
    for (shape, fields) in parts {
        // A word given back as it lies is no part of its slot.
        let read_apart = fields.iter().filter(|field| **field != WHOLE);
        let read = read_apart.map(|field| (shape, Some(*field)));
        shapes.entry(shape.root).or_default().extend(read);
    }
    let is_offset = |s: &ShapeStep| matches!(s, ShapeStep::Offset(_));
    for var in storage.iter_mut() {
        let Some(root) = U256::from_hex_str(&var.slot) else {
            continue;
        };
        // Multi-slot dynamic struct arrays (`T[]` where every element access uses
        // stride `k >= 2`, e.g. `keccak(slot) + i * 2 + off`).
        if var.fields.is_empty()
            && var.ty.ends_with("[]")
            && !var.fixed_array
            && element_depth(&var.ty) == 1
        {
            if let Some(&stride) = array_strides.get(&root) {
                var.ty = "uint256[]".to_string();
                var.members = (0..stride)
                    .map(|offset| StructMember {
                        offset,
                        name: format!("field{offset}"),
                        ty: "uint256".to_string(),
                        fields: Vec::new(),
                    })
                    .collect();
                continue;
            }
        }
        let Some(found) = shapes.get(&root) else {
            continue;
        };
        let depth = found
            .iter()
            .filter_map(|(shape, _)| shape.steps.iter().position(is_offset))
            .min();
        let Some(depth) = depth.filter(|d| (1..=element_depth(&var.ty)).contains(d)) else {
            continue;
        };
        let mut members: BTreeMap<u64, Member> = BTreeMap::new();
        for (shape, field) in found {
            if shape.steps.len() < depth {
                continue;
            }
            let (offset, rest) = match shape.steps[depth..].split_first() {
                Some((ShapeStep::Offset(o), rest)) => (*o, rest),
                _ => (0, &shape.steps[depth..]),
            };
            let nesting = &rest[..rest.iter().position(is_offset).unwrap_or(rest.len())];
            let member = members.entry(offset).or_default();
            if nesting.len() > member.nesting.len() {
                member.nesting = nesting.to_vec();
            }
            if rest.is_empty() {
                member.fields.extend(*field);
            }
        }
        let element: Vec<ShapeStep> = found
            .iter()
            .find(|(shape, _)| shape.steps.len() >= depth)
            .map(|(shape, _)| shape.steps[..depth].to_vec())
            .unwrap_or_default();
        var.ty = element_container(&var.ty, depth);
        var.members = members
            .iter()
            .map(|(offset, member)| {
                let mut steps = element.clone();
                if *offset > 0 {
                    steps.push(ShapeStep::Offset(*offset));
                }
                let name = format!("field{offset}");
                let narrowest: BTreeMap<u32, u32> =
                    member
                        .fields
                        .iter()
                        .fold(BTreeMap::new(), |mut at, (bit_offset, bits)| {
                            let width = at.entry(*bit_offset).or_insert(*bits);
                            *width = (*width).min(*bits);
                            at
                        });
                let fields_seen: Vec<(u32, u32)> = narrowest.into_iter().collect();
                let packed = fields_seen.len() > 1 || fields_seen.iter().any(|(at, _)| *at > 0);
                let head = Shape {
                    root,
                    steps: steps.clone(),
                    space: SlotSpace::Persistent,
                };
                let field_type = |bit_offset: u32, bits: u32| {
                    let is_signed = signed_parts.contains(&(head.clone(), bit_offset, bits));
                    env.info(&types::Loc::Field {
                        shape: head.clone(),
                        bit_offset,
                        bits,
                    })
                    .and_then(|i| i.ty.solidity())
                    .map(|ty| {
                        if is_signed && ty.starts_with("uint") && bits.is_multiple_of(8) {
                            format!("int{bits}")
                        } else {
                            ty
                        }
                    })
                    .unwrap_or_else(|| match bits {
                        b if is_signed && b.is_multiple_of(8) => format!("int{b}"),
                        160 => "address".to_string(),
                        b if b.is_multiple_of(8) => format!("uint{b}"),
                        b => format!("uint{}", b.div_ceil(8) * 8),
                    })
                };
                let whole_scalar = || {
                    env.slot_type(root, &steps)
                        .unwrap_or_else(|| "uint256".to_string())
                };
                let scalar = match (packed, fields_seen.first()) {
                    (true, _) => "packed".to_string(),
                    (false, Some((bit_offset, bits))) => field_type(*bit_offset, *bits),
                    (false, None) => whole_scalar(),
                };
                let has_lsb_flag = fields_seen.iter().any(|&(off, bits)| off == 0 && bits == 1);
                let flagged = packed || scalar == "bool" || has_lsb_flag;
                if hashed.contains(&head) && flagged {
                    return StructMember {
                        offset: *offset,
                        name,
                        ty: "bytes".to_string(),
                        fields: Vec::new(),
                    };
                }
                if !member.nesting.is_empty() || hashed.contains(&head) {
                    let nesting = match member.nesting.is_empty() {
                        true => vec![ShapeStep::Index],
                        false => member.nesting.clone(),
                    };
                    return StructMember {
                        offset: *offset,
                        name,
                        ty: nested_type(root, &mut steps.clone(), &nesting, env),
                        fields: Vec::new(),
                    };
                }
                let byte_aligned = fields_seen.iter().all(|(bit_offset, bits)| {
                    bit_offset.is_multiple_of(8) && bits.is_multiple_of(8)
                });
                let fields: Vec<StorageField> = if packed && byte_aligned {
                    let built: Vec<StorageField> = fields_seen
                        .iter()
                        .map(|(bit_offset, bits)| StorageField {
                            offset: bit_offset / 8,
                            bits: *bits,
                            name: format!("{name}_{}", bit_offset / 8),
                            ty: field_type(*bit_offset, *bits),
                        })
                        .collect();
                    if valid_packed_fields(&built) {
                        built
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                };
                let ty = if !fields.is_empty() {
                    scalar
                } else if packed || !byte_aligned {
                    whole_scalar()
                } else {
                    scalar
                };
                StructMember {
                    offset: *offset,
                    name,
                    ty,
                    fields,
                }
            })
            .collect();
    }
}

// A stored value is kept where it is a constant, which is what tells a flag from a number.
#[derive(Default)]
struct FieldUse {
    stored: Vec<Option<U256>>,
    signed: bool,
    counted: bool,
}

type PackedFields = BTreeMap<U256, BTreeMap<(u32, u32), FieldUse>>;

struct Inventories {
    storage: Vec<StorageVar>,
    event_marks: emit::EventMarks,
    events: Vec<String>,
    errors: Vec<String>,
    strings: Vec<String>,
    selectors: Vec<String>,
}

// What a call to another contract asks for: the selector, with its name where known.
fn called_selector(words: &[ExprId], in_len: ExprId) -> Option<String> {
    let in_len = expr::as_const(in_len).and_then(|l| l.as_usize());
    let sel = emit::leading_selector(*words.first()?, in_len)?;
    let whole_words = in_len.is_none_or(|l| l >= 4 && (l - 4) % 32 == 0);
    whole_words.then(|| match sigs::function(sel) {
        Some(sig) => format!("{:#010x} {}", sel, sig),
        None => format!("{:#010x}", sel),
    })
}

// What a failure says: a text, or an error of the contract's own.
enum Said {
    Text(String),
    Error(String),
}

fn failure_said(words: &[ExprId], len: ExprId) -> Option<Said> {
    let c0 = words.first().and_then(|w| expr::as_const(*w))?;
    if !(c0 & expr::mask_bits(224)).is_zero() {
        return None;
    }
    let sel = (c0 >> 224).low_u64() as u32;
    if sel == emit::SEL_ERROR {
        let len = expr::as_const(len).and_then(|l| l.as_usize());
        return emit::decode_string_payload(words, len).map(Said::Text);
    }
    // A panic is the compiler's, and no error the contract declares.
    (sel != 0x4e48_7b71).then(|| {
        Said::Error(match sigs::error(sel) {
            Some(sig) => sig.to_string(),
            None => format!("{:#010x} (unknown custom error)", sel),
        })
    })
}

/* The type a slot is declared with, of those its uses suggest: a mapping before a list
before an address or a flag before a number. Deeper container nesting (e.g.
`mapping(K => T[])` over `mapping(K => uint256)`) wins within its category.
`element` is what a depth-1 list or mapping there was seen to hold. */
fn slot_type(suggested: BTreeSet<String>, element: Option<&String>) -> String {
    let listed = |t: String| match t == "fixed[]" {
        true => "uint256[]".to_string(),
        false => t,
    };
    let suggested: BTreeSet<String> = suggested.into_iter().map(listed).collect();
    let mut v: Vec<String> = suggested.into_iter().collect();
    v.sort_by_key(|t| {
        let cat = if t.starts_with("mapping") {
            0
        } else if t.contains('[') {
            1
        } else if t == "address" || t == "bool" {
            2
        } else {
            3
        };
        (cat, std::cmp::Reverse(element_depth(t)))
    });
    let picked = v
        .into_iter()
        .next()
        .unwrap_or_else(|| "uint256".to_string());
    if element_depth(&picked) == 1 {
        match element {
            Some(t) if picked.ends_with("[]") => return format!("{}[]", t),
            Some(t) if picked.starts_with("mapping(") => {
                if let Some((head, _)) = picked.rsplit_once("=> ") {
                    return format!("{head}=> {t})");
                }
            }
            _ => {}
        }
    }
    picked
}

/* The values a slot packs, from the parts of it the code reads and writes. None where
the slot is used as one value. `whole` says some write fills the slot as one word. */
fn packed_parts(
    acc: &BTreeMap<(u32, u32), FieldUse>,
    name: &str,
    whole: bool,
) -> Vec<StorageField> {
    let mut fs: Vec<StorageField> = Vec::new();
    let keys: Vec<(u32, u32)> = acc
        .keys()
        .copied()
        .filter(|(off, bits)| *bits < 256 && off * 8 + bits <= 256)
        .collect();
    let packed = keys.iter().any(|(off, _)| *off > 0) || keys.len() > 1;
    if !packed {
        return fs;
    }
    let mut sorted = keys.clone();
    sorted.sort();
    for (off, bits) in sorted {
        // A read that spans parts beginning further up is a read of
        // several values, and one that runs from a part to the top of
        // the word is only the shift before a mask. A read that stops
        // short of a wider part at the same byte is that value cut down.
        let spans = |(at, wide): (u32, u32)| {
            let within = |(o2, b2): &(u32, u32)| *o2 > at && o2 * 8 + b2 <= at * 8 + wide;
            keys.iter().any(within)
        };
        let shift_only = |(at, wide): (u32, u32)| {
            let used = &acc[&(at, wide)];
            let plain = !used.signed && used.stored.is_empty();
            let narrower = |(o2, b2): &(u32, u32)| *o2 == at && *b2 < wide;
            at * 8 + wide == 256 && plain && keys.iter().any(narrower)
        };
        let cut_down = keys.iter().any(|wider| {
            let above = wider.0 == off && wider.1 > bits;
            above && !spans(*wider) && !shift_only(*wider)
        });
        if spans((off, bits)) || shift_only((off, bits)) || cut_down {
            continue;
        }
        // Solidity storage packing is byte-granular; sub-byte bit tests (e.g. `sload & 1`
        // on a dynamic `bytes`/`string` header slot) cannot be declared as packed fields.
        if !bits.is_multiple_of(8) {
            return Vec::new();
        }
        let field = &acc[&(off, bits)];
        let signed = field.signed;
        let flag = |w: &Option<U256>| matches!(w, Some(c) if c.is_zero() || *c == U256::ONE);
        let boolish = bits == 8
            && !field.counted
            && !whole
            && !field.stored.is_empty()
            && field.stored.iter().all(flag);
        let ty = if signed {
            format!("int{}", bits)
        } else if bits == 160 {
            "address".to_string()
        } else if boolish {
            "bool".to_string()
        } else {
            format!("uint{}", bits)
        };
        fs.push(StorageField {
            offset: off,
            bits,
            name: format!("{}_{}", name, off),
            ty,
        });
    }
    if !valid_packed_fields(&fs) {
        return Vec::new();
    }
    fs
}

fn inventories(
    functions: &[Function],
    layout: MappingLayout,
    string_slots: &HashSet<U256>,
) -> Inventories {
    let mut slots: BTreeMap<U256, (usize, usize, BTreeSet<String>)> = BTreeMap::new();
    let mut events: BTreeSet<String> = BTreeSet::new();
    let mut errors: BTreeSet<String> = BTreeSet::new();
    let mut strings: BTreeSet<String> = BTreeSet::new();
    let mut selectors: BTreeSet<String> = BTreeSet::new();
    let mut fields: PackedFields = BTreeMap::new();
    let mut logged: BTreeMap<U256, Vec<emit::Logged>> = BTreeMap::new();
    // A slot some write fills as one word may hold in any part what no write to that
    // part alone shows.
    let mut stored_whole: BTreeSet<U256> = BTreeSet::new();
    let bases = fixed_array_bases(functions);
    for f in functions {
        let Some(l) = &f.lifted else { continue };
        for nd in &l.nodes {
            for s in &nd.stmts {
                match s {
                    Stmt::SStore {
                        key,
                        val,
                        transient: false,
                        ..
                    } => {
                        note_slot(*key, &mut slots, false, Some(*val), layout, &bases);
                        match emit::packed_write(*key, *val) {
                            Some((k, off, bits, value)) => {
                                let field = fields.entry(k).or_default().entry((off, bits));
                                field.or_default().stored.push(expr::as_const(value));
                            }
                            None => stored_whole.extend(expr::as_const(*key)),
                        }
                    }
                    Stmt::Log { topics, data, .. } => {
                        if let Some(t0) = topics.first().and_then(|t| expr::as_const(*t)) {
                            logged.entry(t0).or_default().push(emit::Logged {
                                topics: topics[1..].to_vec(),
                                data: data.clone(),
                            });
                        } else if topics.is_empty() {
                            events.insert("<anonymous log0>".into());
                        }
                    }
                    Stmt::Call {
                        input: Some(words),
                        in_len,
                        ..
                    } => selectors.extend(called_selector(words, *in_len)),
                    _ => {}
                }
            }
            if let Term::Revert {
                data: Some(words),
                len,
                ..
            } = &nd.term
            {
                match failure_said(words, *len) {
                    Some(Said::Text(text)) => strings.extend([text]),
                    Some(Said::Error(error)) => errors.extend([error]),
                    None => {}
                }
            }
            let init_words: HashSet<ExprId> = nd
                .stmts
                .iter()
                .filter_map(|s| match s {
                    Stmt::Create { init: Some(w), .. } => Some(w.iter().copied()),
                    _ => None,
                })
                .flatten()
                .collect();
            for root in lift::roots(nd) {
                collect_sloads(root, &mut slots, layout, &bases);
                if !init_words.contains(&root.expr) {
                    collect_strings(root.expr, &mut strings);
                }
                collect_fields(root, tested(nd), &mut fields);
            }
        }
        // The right side of an `||` is carried on the edge into the join and read
        // nowhere else.
        for (_, value) in l.edge_assigns.values().flatten() {
            let root = lift::Root {
                expr: *value,
                payload: false,
            };
            collect_sloads(root, &mut slots, layout, &bases);
        }
    }
    let event_marks = declared_events(&logged, &mut events);
    let elem_types = element_types(functions);
    let storage: Vec<StorageVar> = slots
        .into_iter()
        .map(|(slot, (reads, writes, tys))| {
            let fixed_array = tys.contains("fixed[]");
            let ty = match string_slots.contains(&slot) {
                true => "string".to_string(),
                false => slot_type(tys, elem_types.get(&slot)),
            };
            let name = match crate::slots::well_known(slot) {
                Some(known) => known.to_string(),
                None if slot.bits() <= 32 => format!("stor_{}", slot.to_decimal()),
                None => format!("stor_{}", slot.to_hex()),
            };
            let parts = fields.get(&slot).filter(|_| !string_slots.contains(&slot));
            let whole = stored_whole.contains(&slot);
            let mut fs = parts.map_or(Vec::new(), |parts| packed_parts(parts, &name, whole));
            fs.extend(unnamed_parts(&fs, &name));
            fs.sort_by_key(|f| f.offset);
            let ty = if fs.is_empty() {
                ty
            } else {
                "packed".to_string()
            };
            StorageVar {
                fixed_array,
                slot: slot.to_hex(),
                name,
                ty,
                reads,
                writes,
                fields: fs,
                members: Vec::new(),
            }
        })
        .collect();
    Inventories {
        storage,
        event_marks,
        events: events.into_iter().collect(),
        errors: errors.into_iter().collect(),
        strings: strings.into_iter().collect(),
        selectors: selectors.into_iter().collect(),
    }
}

/* The bytes of a packed slot that no part names. Code that reads or fills the slot as
one word carries them too, so they are parts like the rest, and a word put together
from the parts is then the whole word. */
fn unnamed_parts(named: &[StorageField], slot: &str) -> Vec<StorageField> {
    let whole_bytes = named.iter().all(|f| f.bits.is_multiple_of(8));
    let apart = named
        .windows(2)
        .all(|w| w[0].offset + w[0].bits / 8 <= w[1].offset);
    if named.is_empty() || !whole_bytes || !apart {
        return Vec::new();
    }
    let ends = named.iter().map(|f| f.offset + f.bits / 8);
    let starts = named.iter().map(|f| f.offset).chain([32]);
    let between = [0].into_iter().chain(ends).zip(starts);
    let part = |(from, to): (u32, u32)| StorageField {
        offset: from,
        bits: 8 * (to - from),
        name: format!("{slot}_{from}"),
        ty: format!("uint{}", 8 * (to - from)),
    };
    between.filter(|(from, to)| from < to).map(part).collect()
}

// An event with no name a file can declare it by is declared by its topics and the words
// of its data, each a word, which is what they are in the log.
fn stood_in(t0: U256, at: &emit::Logged) -> String {
    let mut types = vec!["uint256 indexed".to_string(); at.topics.len()];
    match &at.data {
        Some(words) => types.extend(words.iter().map(|_| "uint256".to_string())),
        None => types.push("bytes".to_string()),
    }
    let name = emit::event_placeholder_name(t0);
    format!(
        "{name}({}); // topic0 {}",
        types.join(", "),
        t0.to_hex_padded(32)
    )
}

fn with_indexed(sig: &str, marks: &[emit::Held]) -> String {
    let name = sigs::name_of(sig);
    let marked = sigs::params_of(sig).into_iter().zip(marks);
    let marked = marked.map(|(ty, held)| match held {
        emit::Held::Topic => format!("{ty} indexed"),
        emit::Held::Data => ty,
    });
    format!("{name}({})", marked.collect::<Vec<_>>().join(", "))
}

/* An event is declared by its name where its signature is known and a choice of indexed
values fits every place the code logs it. Any other is declared once for each shape it
is logged in. */
fn declared_events(
    logged: &BTreeMap<U256, Vec<emit::Logged>>,
    events: &mut BTreeSet<String>,
) -> emit::EventMarks {
    let mut event_marks = emit::EventMarks::new();
    for (t0, places) in logged {
        let known = sigs::event(&t0.to_be_bytes());
        let marks = known.as_ref().and_then(|sig| {
            emit::indexed_places(&sigs::params_of(sig), places).map(|marks| (sig, marks))
        });
        match marks {
            Some((sig, marks)) => {
                events.insert(with_indexed(sig, &marks));
                event_marks.insert(*t0, marks);
            }
            None => events.extend(places.iter().map(|at| stood_in(*t0, at))),
        }
    }
    event_marks
}

fn note_slot(
    key: ExprId,
    slots: &mut BTreeMap<U256, (usize, usize, BTreeSet<String>)>,
    read: bool,
    val: Option<ExprId>,
    layout: MappingLayout,
    bases: &BTreeSet<U256>,
) {
    let (root, ty) = slot_root(key, layout, bases);
    let Some(root) = root else { return };
    let e = slots.entry(root).or_insert((0, 0, BTreeSet::new()));
    if read {
        e.0 += 1;
    } else {
        e.1 += 1;
    }
    if let Some(t) = ty {
        e.2.insert(t);
    } else if let Some(v) = val {
        let t = function::type_of_value(v);
        if t != "uint256" {
            e.2.insert(t);
        }
    }
}

fn fixed_array_bases(functions: &[Function]) -> BTreeSet<U256> {
    let mut seen: BTreeSet<U256> = BTreeSet::new();
    let mut keys: Vec<(ExprId, usize)> = Vec::new();
    let mut bounded: Vec<HashSet<ExprId>> = Vec::new();
    for (fi, f) in functions.iter().enumerate() {
        let Some(l) = &f.lifted else { continue };
        let mut bounds: HashSet<ExprId> = HashSet::new();
        for nd in &l.nodes {
            let mut conds: Vec<ExprId> = nd
                .stmts
                .iter()
                .filter_map(|st| match st {
                    Stmt::Require { cond, .. } => Some(*cond),
                    _ => None,
                })
                .collect();
            if let Term::Branch { cond, .. } = &nd.term {
                conds.push(*cond);
            }
            for mut c in conds {
                while let Node::Op(op::ISZERO, v) = expr::node(c) {
                    c = v[0];
                }
                match expr::node(c) {
                    Node::Op(op::LT, v) if expr::as_const(v[1]).is_some_and(|n| n.bits() <= 16) => {
                        bounds.insert(v[0]);
                    }
                    Node::Op(op::GT, v) if expr::as_const(v[0]).is_some_and(|n| n.bits() <= 16) => {
                        bounds.insert(v[1]);
                    }
                    _ => {}
                }
            }
            for st in &nd.stmts {
                if let Stmt::SStore { key, .. } = st {
                    keys.push((*key, fi));
                }
            }
            for e in lift::node_exprs(nd) {
                let mut stack = vec![e];
                let mut visited = HashSet::new();
                while let Some(x) = stack.pop() {
                    if !visited.insert(x) || visited.len() > 20_000 {
                        continue;
                    }
                    if let Node::SLoad(k, false, _) = expr::node(x) {
                        keys.push((k, fi));
                    }
                    stack.extend(expr::children(x));
                }
            }
        }
        bounded.resize(fi + 1, HashSet::new());
        bounded[fi] = bounds;
    }
    for (k, fi) in keys {
        if let Node::Op(op::ADD, v) = expr::node(k) {
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some(c) = expr::as_const(a) {
                    let plain = emit::is_plain_index(b);
                    let is_bounded = bounded.get(fi).is_some_and(|bs| bs.contains(&b));
                    if plain && is_bounded && c.bits() <= 32 && !c.is_zero() {
                        seen.insert(c);
                    }
                }
            }
        }
    }
    let mut bases: BTreeSet<U256> = BTreeSet::new();
    for c in seen {
        match bases.range(..=c).next_back() {
            Some(b) if c.wrapping_sub(*b).low_u64() < 16 => {}
            _ => {
                bases.insert(c);
            }
        }
    }
    bases
}

fn nested_value(ty: &str, key: &str) -> String {
    if let Some((k, v)) = ty
        .strip_prefix("mapping(")
        .and_then(|r| r.strip_suffix(')'))
        .and_then(|inner| inner.split_once(" => "))
    {
        return format!("mapping({k} => {})", nested_value(v, key));
    }
    match ty.strip_suffix("[]") {
        Some(elem) => format!("{}[]", nested_value(elem, key)),
        None => format!("mapping({key} => uint256)"),
    }
}

fn nested_array(ty: &str) -> String {
    if let Some((k, v)) = ty
        .strip_prefix("mapping(")
        .and_then(|r| r.strip_suffix(')'))
        .and_then(|inner| inner.split_once(" => "))
    {
        return format!("mapping({k} => {})", nested_array(v));
    }
    match ty.strip_suffix("[]") {
        Some(elem) => format!("{}[]", nested_array(elem)),
        None => format!("{ty}[]"),
    }
}

// A key that happens to be zero or one where it is used says nothing about the key type.
fn slot_root(
    key: ExprId,
    layout: MappingLayout,
    bases: &BTreeSet<U256>,
) -> (Option<U256>, Option<String>) {
    if let Some(c) = expr::as_const(key) {
        if let Some((s, _)) = emit::array_element(c) {
            return (Some(s), Some("uint256[]".into()));
        }
        return (Some(c), None);
    }
    match expr::node(key) {
        Node::Keccak(words, 0) if words.len() == 2 => {
            let (k, s) = match layout {
                MappingLayout::Vyper => (words[1], words[0]),
                MappingLayout::Solidity => (words[0], words[1]),
            };
            let (root, inner) = slot_root(s, layout, bases);
            // A key is hashed as a whole word. One worked out by a shift is a number with
            // few bits left, which says nothing of the type the mapping is keyed by.
            let shifted = matches!(expr::node(k), Node::Op(op::SHR | op::DIV | op::BYTE, _));
            let kt = match function::type_of_value(k).as_str() {
                _ if shifted => "uint256".to_string(),
                "bool" => "uint256".to_string(),
                kt => kt.to_string(),
            };
            // The slot hashed with this key is a value of what the inner key reached.
            let ty = match inner {
                Some(t) => nested_value(&t, &kt),
                None => format!("mapping({} => uint256)", kt),
            };
            (root, Some(ty))
        }
        Node::Keccak(words, 0) if words.len() == 1 => {
            let (root, inner) = slot_root(words[0], layout, bases);
            let ty = match inner {
                Some(t) => nested_array(&t),
                None => "uint256[]".into(),
            };
            (root, Some(ty))
        }
        Node::Op(op::ADD, v) => {
            for (a, _) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some((s, _)) = expr::as_const(a).and_then(emit::hashed_slot) {
                    return (Some(s), Some("uint256[]".into()));
                }
            }
            for (a, b) in [(v[0], v[1]), (v[1], v[0])] {
                if let Some(c) = expr::as_const(a) {
                    if emit::is_plain_index(b) {
                        if let Some(base) = bases.range(..=c).next_back() {
                            if c.wrapping_sub(*base).low_u64() < 16 {
                                return (Some(*base), Some("fixed[]".into()));
                            }
                        }
                    }
                }
            }
            let (root, inner) = match (
                slot_root(v[0], layout, bases),
                slot_root(v[1], layout, bases),
            ) {
                ((Some(r), Some(t)), _) => (Some(r), Some(t)),
                (_, (Some(r), Some(t))) => (Some(r), Some(t)),
                _ => (None, None),
            };
            match inner {
                Some(t) if t.starts_with("mapping") || t.ends_with("[]") => (root, Some(t)),
                Some(_) => (root, Some("uint256[]".into())),
                None => (None, None),
            }
        }
        _ => (None, None),
    }
}

/* The four bytes of a selector shift every argument of a call, so a word of its data starts
with the last four bytes of one argument. Those four bytes are a cut the encoding makes,
not a field the code reads. */
/* A hash of values that do not start on a word has words that cut through them. The
values as they were written are what the code read, so those are looked at instead. */
fn read_parts(x: ExprId) -> Vec<ExprId> {
    match (expr::node(x), expr::pieces(x)) {
        (Node::Keccak(..), Some(pieces)) => pieces.into_iter().map(|(e, _)| e).collect(),
        _ => expr::children(x),
    }
}

fn selector_cut(root: &lift::Root, x: ExprId) -> Vec<ExprId> {
    if !root.payload {
        return Vec::new();
    }
    let mut cut = Vec::new();
    match expr::node(x) {
        Node::Op(op::SHL, v) if expr::as_const(v[0]) == Some(U256::from_u64(224)) => {
            cut.push(v[1]);
        }
        /* The rest of the argument stands shifted down by those four bytes. Where the
        argument is itself a shift of a slot the two shifts are one, so any shift that
        is a part of the word is taken for the cut. */
        Node::Op(op::OR, v) if x == root.expr => {
            let shifted = |part: &&ExprId| matches!(expr::node(**part), Node::Op(op::SHR, w) if expr::is_const(w[0]));
            cut.extend(v.iter().filter(shifted));
        }
        _ => {}
    }
    cut
}

/* The types of a function only know the parts of a slot some use gave a type to. A part
that is only handed on is a field as well, and without it the slot would be declared by
its other part alone. */
type PartsRead = BTreeMap<Shape, BTreeSet<(u32, u32)>>;
type SignedParts = BTreeSet<(Shape, u32, u32)>;

// The whole word of a slot, as one of the parts a function reads of it.
const WHOLE: (u32, u32) = (0, 256);

fn parts_read(functions: &[Function], layout: MappingLayout) -> (PartsRead, SignedParts) {
    let mut found = PartsRead::new();
    let mut signed = SignedParts::new();
    let nodes = functions
        .iter()
        .filter_map(|f| f.lifted.as_ref())
        .flat_map(|l| l.nodes.iter());
    // An argument the call was read into is a value of the code, not a word of its data.
    let decoded = |nd: &lift::LNode| -> HashSet<ExprId> {
        let calls = nd.stmts.iter().filter_map(|s| match s {
            Stmt::Call { args, .. } => args.as_ref(),
            _ => None,
        });
        let words = calls.flatten().filter_map(|arg| match arg {
            lift::Arg::Word(e) => Some(*e),
            _ => None,
        });
        words.collect()
    };
    let roots = nodes.flat_map(|nd| {
        let values = decoded(nd);
        lift::roots(nd).into_iter().map(move |root| lift::Root {
            payload: root.payload && !values.contains(&root.expr),
            ..root
        })
    });
    for root in roots {
        let mut seen = HashSet::new();
        let mut cut: HashSet<ExprId> = HashSet::new();
        let mut stack = vec![root.expr];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) || seen.len() > 50_000 {
                continue;
            }
            cut.extend(selector_cut(&root, x));
            stack.extend(read_parts(x));
            if (x == root.expr && root.payload) || cut.contains(&x) {
                continue;
            }
            let whole_bytes = |f: &ssa::FieldRef| f.bits == 1 || f.bits.is_multiple_of(8);
            let Some(field) = ssa::field_read(x).filter(whole_bytes) else {
                continue;
            };
            let path = ssa::slot_path(field.key, layout).filter(|p| !p.steps.is_empty());
            if let Some(path) = path {
                let shape = path.shape(SlotSpace::Persistent);
                if field.signed {
                    signed.insert((shape.clone(), field.bit_offset, field.bits));
                }
                let parts = found.entry(shape).or_default();
                parts.insert((field.bit_offset, field.bits));
            }
        }
    }
    let returned = functions.iter().filter_map(|f| f.lifted.as_ref());
    let returned = returned
        .flat_map(|l| l.nodes.iter())
        .filter_map(|nd| match &nd.term {
            Term::Return {
                data: Some(words), ..
            } => Some(words),
            _ => None,
        });
    for word in returned.flatten() {
        if let Node::SLoad(key, false, _) = expr::node(*word) {
            if let Some(path) = ssa::slot_path(key, layout) {
                found
                    .entry(path.shape(SlotSpace::Persistent))
                    .or_default()
                    .insert(WHOLE);
            }
        }
    }
    (found, signed)
}

// The value a node jumps on, which it reads as yes or no and not as a number.
fn tested(nd: &lift::LNode) -> Option<ExprId> {
    match &nd.term {
        Term::Branch { cond, .. } | Term::CondJump { cond, .. } => Some(*cond),
        _ => None,
    }
}

fn collect_fields(root: lift::Root, tested: Option<ExprId>, fields: &mut PackedFields) {
    let mut seen = HashSet::new();
    let mut cut: HashSet<ExprId> = HashSet::new();
    let mut stack = vec![root.expr];
    // A byte is a flag only where every read of it asks whether it is zero. One read
    // that counts with it makes it a number, whatever was stored.
    let count = |x: ExprId, fields: &mut PackedFields| {
        if let Some((k, off, 8)) = emit::packed_read(x) {
            fields
                .entry(k)
                .or_default()
                .entry((off, 8))
                .or_default()
                .counted = true;
        }
    };
    if tested != Some(root.expr) {
        count(root.expr, fields);
    }
    while let Some(x) = stack.pop() {
        if !seen.insert(x) || seen.len() > 50_000 {
            continue;
        }
        if !matches!(expr::node(x), Node::Op(op::ISZERO, _)) {
            for part in read_parts(x) {
                count(part, fields);
            }
        }
        cut.extend(selector_cut(&root, x));
        if x == root.expr && root.payload {
            stack.extend(read_parts(x));
            continue;
        }
        if let Some((k, off, bits)) = emit::packed_read(x).filter(|_| !cut.contains(&x)) {
            if off > 0 || bits < 256 {
                let entry = fields.entry(k).or_default().entry((off, bits)).or_default();
                entry.signed |= matches!(expr::node(x), Node::Op(op::SIGNEXTEND, _));
            }
        }
        if let Some((k, bits)) = low_part_kept(x).filter(|_| !cut.contains(&x)) {
            fields.entry(k).or_default().entry((0, bits)).or_default();
        }
        stack.extend(read_parts(x));
    }
}

/* A word of storage moved up until only its low bytes are left is a read of those
bytes. Short bytes kept at the low end of a slot are read this way, with no mask, so
the slot has a part there that no mask shows. */
fn low_part_kept(e: ExprId) -> Option<(U256, u32)> {
    let (moved, by) = match expr::node(e) {
        Node::Op(op::SHL, v) => (v[1], expr::as_const(v[0])?.as_usize()?),
        Node::Op(op::MUL, v) => {
            let factor = |x: &ExprId| expr::as_const(*x).filter(U256::is_power_of_two);
            let at = v.iter().position(|x| factor(x).is_some())?;
            (v[1 - at], factor(&v[at])?.trailing_zeros() as usize)
        }
        _ => return None,
    };
    let Node::SLoad(key, false, _) = expr::node(moved) else {
        return None;
    };
    let slot = expr::as_const(key)?;
    (by > 0 && by < 256 && by.is_multiple_of(8)).then(|| (slot, 256 - by as u32))
}

fn collect_sloads(
    root: lift::Root,
    slots: &mut BTreeMap<U256, (usize, usize, BTreeSet<String>)>,
    layout: MappingLayout,
    bases: &BTreeSet<U256>,
) {
    let mut seen = HashSet::new();
    let mut cut: HashSet<ExprId> = HashSet::new();
    let mut stack = vec![root.expr];
    while let Some(x) = stack.pop() {
        if !seen.insert(x) || seen.len() > 50_000 {
            continue;
        }
        cut.extend(selector_cut(&root, x));
        // A piece of a word of call data is cut where the encoding cuts it.
        let piece = x == root.expr && root.payload;
        let n = expr::node(x);
        match &n {
            Node::SLoad(key, false, _) => note_slot(*key, slots, true, None, layout, bases),
            Node::Op(op::AND, v) if !piece && !cut.contains(&x) => {
                if let (Node::SLoad(key, false, _), Some(m)) =
                    (expr::node(v[0]), expr::as_const(v[1]))
                {
                    if m.is_low_mask() {
                        let (root, inner) = slot_root(key, layout, bases);
                        if let Some(root) = root {
                            let bits = m.bits();
                            let t = if bits == 160 {
                                "address".to_string()
                            } else if bits % 8 == 0 {
                                format!("uint{}", bits)
                            } else {
                                "uint256".into()
                            };
                            let full = match inner {
                                Some(i) => i.replace("=> uint256)", &format!("=> {})", t)),
                                None => t,
                            };
                            slots
                                .entry(root)
                                .or_insert((0, 0, BTreeSet::new()))
                                .2
                                .insert(full);
                        }
                    }
                }
            }
            _ => {}
        }
        stack.extend(read_parts(x));
    }
}

fn scan_strings(code: &[u8], code_end: usize, skip: &[(usize, usize)]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let end = code_end.min(code.len());
    let mut pending: Option<(String, usize)> = None;
    let insns = crate::disasm::disassemble(&code[..end]);
    for (idx, insn) in insns.iter().enumerate() {
        if skip.iter().any(|(o, l)| insn.pc >= *o && insn.pc < *o + *l) {
            continue;
        }
        let Some(imm) = insn.imm else { continue };
        let mut size = insn.opcode as usize - 0x5f;
        let mut imm = imm;
        if let (Some(a), Some(b)) = (insns.get(idx + 1), insns.get(idx + 2)) {
            if a.opcode == 0x60 && b.opcode == crate::opcode::SHL {
                if let Some(k) = a.imm.and_then(|k| k.as_usize()) {
                    if k < 256 {
                        imm = imm << k as u32;
                        size = 32;
                    }
                }
            }
        }
        if size < 4 {
            continue;
        }
        let bytes = imm.to_be_bytes();
        let b = &bytes[32 - size..];
        let text_end = b.iter().position(|x| *x == 0).unwrap_or(b.len());
        let run = &b[..text_end];
        let printable = !run.is_empty()
            && run.iter().all(|x| (0x20..0x7f).contains(x))
            && b[text_end..].iter().all(|x| *x == 0);
        if !printable {
            continue;
        }
        let text = String::from_utf8_lossy(run).into_owned();
        let full = size == 32 && text_end == 32;
        match pending.take() {
            Some((mut acc, at)) if idx - at <= 16 => {
                acc.push_str(&text);
                if full {
                    pending = Some((acc, idx));
                } else {
                    out.push(acc);
                }
            }
            other => {
                if let Some((acc, _)) = other {
                    out.push(acc);
                }
                if full {
                    pending = Some((text, idx));
                } else {
                    out.push(text);
                }
            }
        }
    }
    if let Some((acc, _)) = pending {
        out.push(acc);
    }
    out.retain(|s| {
        let letters = s.chars().filter(|c| c.is_ascii_alphabetic()).count();
        s.len() >= 6 && letters * 2 >= s.len()
    });
    let mut out: Vec<String> = out.iter().map(|s| s.trim().to_string()).collect();
    out.sort();
    out.dedup();
    let snap = out.clone();
    out.retain(|s| {
        !snap
            .iter()
            .any(|o| o.len() > s.len() && o.contains(s.as_str()))
    });
    out
}

fn collect_strings(e: ExprId, out: &mut BTreeSet<String>) {
    if let Some(c) = expr::as_const(e) {
        let b = c.to_be_bytes();
        let end = b.iter().position(|x| *x == 0).unwrap_or(32);
        if end >= 4
            && b[..end].iter().all(|x| (0x20..0x7f).contains(x))
            && b[end..].iter().all(|x| *x == 0)
        {
            out.insert(String::from_utf8_lossy(&b[..end]).into_owned());
        }
    }
}

fn mutability_str(m: Mutability) -> &'static str {
    match m {
        Mutability::Pure => " pure",
        Mutability::View => " view",
        Mutability::NonPayable => "",
        Mutability::Payable => " payable",
    }
}

/* The Solidity file of a contract, and after it the contracts that belong with it: the
ones its code deploys, its constructor, and for a proxy shown by itself the code it runs.
Each of those follows as a contract of its own under a line that says what it is. */
pub fn render(c: &Contract, name: &str) -> String {
    followed(c, crate::solidity::draft(c, name))
}

fn followed(c: &Contract, mut out: String) -> String {
    let mut follows = |what: String, source: &str| {
        let own = source.split_once("\n\n").map_or(source, |(_, own)| own);
        out.push_str(&format!("\n// {what}\n{own}"));
    };
    for e in &c.embedded {
        follows("Deployed by the code above.".to_string(), &e.source);
    }
    if let Some(ctor) = &c.constructor {
        follows(
            "The creation code, which runs once.".to_string(),
            &ctor.source,
        );
    }
    let alone = c.proxy.as_ref().filter(|_| c.composite.is_none());
    if let Some((p, ic)) = alone.and_then(|p| Some((p, p.contract.as_ref()?))) {
        let what = format!("{}: the implementation at {}.", p.kind, p.implementation);
        follows(what, &ic.source);
    }
    out
}

fn calls_by_name(code: &str, name: &str) -> bool {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    code.match_indices(name).any(|(at, _)| {
        let before = code[..at].chars().next_back();
        code[at + name.len()..].starts_with('(') && !before.is_some_and(word)
    })
}

// The words an argument takes at the head of a call, which is never none.
fn head_size(ty: &str) -> u32 {
    let words = types::head_words(ty).map_or(1, |words| words.len());
    words.max(1) as u32
}

// A type whose values lie somewhere is written with where: a compiler takes no other.
fn placed(ty: &str, place: &str) -> String {
    // A tuple is a struct to a file, and a struct is always said to lie somewhere.
    let tuple = ty.starts_with('(');
    let lies_somewhere = ty == "bytes" || ty == "string" || ty.ends_with(']') || tuple;
    match lies_somewhere && !ty.contains(' ') {
        true => format!("{ty} {place}"),
        false => ty.to_string(),
    }
}

pub fn fmt_function_header(f: &Function) -> String {
    let mut s = String::new();
    match f.kind {
        FnKind::External => {
            let params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{} {}", placed(&p.ty, "calldata"), p.name))
                .collect();
            // With no signature known, the types of the arguments are what the code
            // was seen to do with each, and the reader is told so where they stand.
            let known = match (f.signature.is_some(), f.params.is_empty()) {
                (true, _) => "",
                (false, true) => " (unknown signature)",
                (false, false) => " (unknown signature, argument types worked out from use)",
            };
            let selector = f.selector.clone().unwrap_or_default();
            s.push_str(&format!("    // selector {selector}{known}\n"));
            s.push_str(&format!(
                "    function {}({}) external{}",
                f.name,
                params.join(", "),
                mutability_str(f.mutability)
            ));
            if !f.returns.is_empty() {
                let given: Vec<String> = f.returns.iter().map(|ty| placed(ty, "memory")).collect();
                s.push_str(&format!(" returns ({})", given.join(", ")));
            }
            s.push_str(" {\n");
        }
        FnKind::Fallback => s.push_str(&format!(
            "    fallback() external{} {{\n",
            if f.mutability == Mutability::Payable {
                " payable"
            } else {
                ""
            }
        )),
        FnKind::Receive => s.push_str("    receive() external payable {\n"),
        FnKind::Constructor => s.push_str("    constructor() {\n"),
        FnKind::Internal => {
            let params: Vec<String> = (0..f.n_args)
                .map(|i| match f.params.get(i) {
                    Some(p) => format!("{} {}", p.ty, p.name),
                    None => format!("uint256 arg{i}"),
                })
                .collect();
            let m = match f.mutability {
                Mutability::View | Mutability::Pure => mutability_str(f.mutability),
                _ => "",
            };
            s.push_str(&format!(
                "    function {}({}) internal{}",
                f.name,
                params.join(", "),
                m
            ));
            if f.n_rets > 0 {
                let tys = if f.returns.len() == f.n_rets {
                    f.returns.clone()
                } else {
                    vec!["uint256".to_string(); f.n_rets]
                };
                s.push_str(&format!(" returns ({})", tys.join(", ")));
            }
            s.push_str(" {\n");
        }
        FnKind::Orphan => {
            let params: Vec<String> = (0..f.n_args).map(|i| format!("uint256 arg{}", i)).collect();
            let returns = match f.n_rets {
                0 => String::new(),
                n => format!(" returns ({})", vec!["uint256"; n].join(", ")),
            };
            s.push_str(&format!(
                "    // unreachable code at {:#x}\n    function {}({}) internal{} {{\n",
                f.pc,
                f.name,
                params.join(", "),
                returns
            ));
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_lifted() -> Lifted {
        let prog = Program::new(vec![op::STOP]);
        let unit = cfg::Unit::of_block(0);
        let lifter = Lifter {
            prog: &prog,
            root: false,
            summaries: HashMap::new(),
            footprints: HashMap::new(),
            pointer_keepers: HashSet::new(),
            memory_readers: HashSet::new(),
            free_pointer: true,
            oracle: false,
            copy_loops: Default::default(),
        };
        lifter.lift(&unit, None)
    }

    fn dummy_function(pc: usize, lifted: Lifted) -> Function {
        Function {
            kind: FnKind::External,
            selector: None,
            name: format!("func_{pc}"),
            signature: None,
            mutability: Mutability::NonPayable,
            params: Vec::new(),
            returns: Vec::new(),
            pc,
            code: String::new(),
            framed: None,
            numbered: None,
            unheld: Vec::new(),
            nodes: lifted.nodes.len(),
            effects: function::Effects::default(),
            lifted: Some(lifted),
            calls: Vec::new(),
            n_args: 0,
            n_rets: 0,
            inlined: false,
            bool_vars: Vec::new(),
            locals: Vec::new(),
            part: 0,
            origin: None,
        }
    }

    #[test]
    fn slot_root_nests_arrays_inside_mappings_and_arrays() {
        let bases = BTreeSet::new();
        let caller = expr::intern(Node::Env(op::CALLER, 0));
        let slot13 = expr::konst_u64(13);
        let map_head = expr::intern(Node::Keccak(vec![caller, slot13], 0));
        let arr_base = expr::intern(Node::Keccak(vec![map_head], 0));
        let idx = expr::intern(Node::Arg(0));

        assert_eq!(
            slot_root(arr_base, MappingLayout::Solidity, &bases),
            (
                Some(U256::from_u64(13)),
                Some("mapping(address => uint256[])".to_string())
            )
        );
        // Both ADD operand orders preserve the nested mapping-of-array type.
        let add_lr = expr::op2(op::ADD, arr_base, idx);
        let add_rl = expr::op2(op::ADD, idx, arr_base);
        assert_eq!(
            slot_root(add_lr, MappingLayout::Solidity, &bases),
            (
                Some(U256::from_u64(13)),
                Some("mapping(address => uint256[])".to_string())
            )
        );
        assert_eq!(
            slot_root(add_rl, MappingLayout::Solidity, &bases),
            (
                Some(U256::from_u64(13)),
                Some("mapping(address => uint256[])".to_string())
            )
        );

        // Nested 2D array `uint256[][]`.
        let outer_arr = expr::intern(Node::Keccak(vec![expr::konst_u64(5)], 0));
        let inner_arr = expr::intern(Node::Keccak(vec![outer_arr], 0));
        assert_eq!(
            slot_root(
                expr::op2(op::ADD, inner_arr, idx),
                MappingLayout::Solidity,
                &bases
            ),
            (Some(U256::from_u64(5)), Some("uint256[][]".to_string()))
        );

        // Bare constant + non-container var must NOT synthesize `uint256[]` (e.g. univ3_pool).
        assert_eq!(
            slot_root(
                expr::op2(op::ADD, idx, expr::konst_u64(1)),
                MappingLayout::Solidity,
                &bases
            ),
            (None, None)
        );
        assert_eq!(
            slot_root(
                expr::op2(op::ADD, expr::konst_u64(2), idx),
                MappingLayout::Solidity,
                &bases
            ),
            (None, None)
        );

        // `slot_type` picks deeper `mapping(address => uint256[])` over `mapping(address => uint256)`
        // and does not strip `[]` when a depth-1 element hint is present.
        let suggested: BTreeSet<String> = [
            "mapping(address => uint256)".to_string(),
            "mapping(address => uint256[])".to_string(),
        ]
        .into_iter()
        .collect();
        assert_eq!(
            slot_type(suggested, Some(&"uint256".to_string())),
            "mapping(address => uint256[])"
        );
    }

    #[test]
    fn slot_root_strictly_respects_mapping_layout() {
        let bases = BTreeSet::new();
        let small_key = expr::konst_u64(1);
        let large_slot = U256::from_hex_str(
            "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc",
        )
        .unwrap();
        let hash = expr::intern(Node::Keccak(vec![small_key, expr::konst(large_slot)], 0));

        // Under Solidity, words[0] is ALWAYS key and words[1] is ALWAYS slot (never swapped).
        assert_eq!(
            slot_root(hash, MappingLayout::Solidity, &bases).0,
            Some(large_slot)
        );
        // Under Vyper, words[0] is slot and words[1] is key.
        assert_eq!(
            slot_root(hash, MappingLayout::Vyper, &bases).0,
            Some(U256::from_u64(1))
        );
    }

    #[test]
    fn packed_parts_and_struct_members_never_emit_sub_byte_fields() {
        // Reproduces `Store::blob` (`stor_7`): `& 1` (1 bit) + `>> 8` (248 bits).
        let mut acc: BTreeMap<(u32, u32), FieldUse> = BTreeMap::new();
        acc.insert((0, 1), FieldUse::default());
        acc.insert((1, 248), FieldUse::default());
        assert!(
            packed_parts(&acc, "stor_7", false).is_empty(),
            "sub-byte 1-bit field must not produce invalid packed StorageFields"
        );

        // Valid packed fields pass `valid_packed_fields`, while `bits: 1` fails.
        assert!(!valid_packed_fields(&[StorageField {
            offset: 0,
            bits: 1,
            name: "field3_0".to_string(),
            ty: "uint8".to_string(),
        }]));
        assert!(valid_packed_fields(&[
            StorageField {
                offset: 0,
                bits: 128,
                name: "field1_0".to_string(),
                ty: "uint128".to_string(),
            },
            StorageField {
                offset: 16,
                bits: 128,
                name: "field1_16".to_string(),
                ty: "uint128".to_string(),
            },
        ]));

        // Reproduces `Wide.note` at struct offset 3: `(0, 1)` + `(8, 248)`.
        let root = U256::from_u64(1);
        let note_shape = Shape {
            root,
            steps: vec![ShapeStep::Key, ShapeStep::Offset(3)],
            space: SlotSpace::Persistent,
        };
        let mut parts = PartsRead::new();
        parts.insert(note_shape.clone(), [(0, 1), (8, 248)].into_iter().collect());
        let env = types::solve(
            &[],
            MappingLayout::Solidity,
            &[],
            &HashSet::new(),
            Decoder::Validating,
        );

        // Case A: hashed -> recognized as `bytes`, empty `fields`.
        let mut storage_hashed = vec![StorageVar {
            fixed_array: false,
            slot: root.to_hex(),
            name: "stor_1".to_string(),
            ty: "mapping(address => uint256)".to_string(),
            reads: 1,
            writes: 1,
            fields: Vec::new(),
            members: Vec::new(),
        }];
        let hashed: BTreeSet<Shape> = [note_shape.clone()].into_iter().collect();
        struct_members(
            &mut storage_hashed,
            &env,
            &hashed,
            &parts,
            &SignedParts::new(),
            &BTreeMap::new(),
        );
        let m_hashed = storage_hashed[0]
            .members
            .iter()
            .find(|m| m.offset == 3)
            .expect("offset 3 member");
        assert_eq!(m_hashed.ty, "bytes");
        assert!(m_hashed.fields.is_empty());

        // Case B: NOT hashed -> falls back to whole `uint256`, NEVER `bits: 1, ty: "uint8"`.
        let mut storage_unhashed = vec![StorageVar {
            fixed_array: false,
            slot: root.to_hex(),
            name: "stor_1".to_string(),
            ty: "mapping(address => uint256)".to_string(),
            reads: 1,
            writes: 1,
            fields: Vec::new(),
            members: Vec::new(),
        }];
        struct_members(
            &mut storage_unhashed,
            &env,
            &BTreeSet::new(),
            &parts,
            &SignedParts::new(),
            &BTreeMap::new(),
        );
        let m_unhashed = storage_unhashed[0]
            .members
            .iter()
            .find(|m| m.offset == 3)
            .expect("offset 3 member");
        assert_eq!(m_unhashed.ty, "uint256");
        assert!(m_unhashed.fields.is_empty());
    }

    #[test]
    fn refine_types_preserves_known_signature_params() {
        // Build a function whose calldata word 0 is masked to 160 bits (so TypeEnv sees uint160).
        let mut lifted = empty_lifted();
        let cd0 = expr::intern(Node::CallDataLoad(expr::konst_u64(4)));
        let masked = expr::op2(op::AND, cd0, expr::konst(expr::mask_bits(160)));
        // Use masked value in an arithmetic addition so TypeEnv infers `uint160`, not `address`.
        let sum = expr::op2(op::ADD, masked, expr::konst_u64(1));
        lifted.nodes[0].stmts.push(Stmt::SStore {
            key: expr::konst_u64(0),
            val: sum,
            transient: false,
            gen: 1,
        });

        let mut known = dummy_function(0x100, lifted.clone());
        known.signature = Some("twice(address)".to_string());
        known.params = vec![Param {
            index: 0,
            ty: "address".to_string(),
            name: "arg0".to_string(),
        }];

        let mut unknown = dummy_function(0x200, lifted);
        unknown.signature = None;
        unknown.params = vec![Param {
            index: 0,
            ty: "address".to_string(),
            name: "arg0".to_string(),
        }];

        let mut functions = vec![known, unknown];
        let units: Vec<(usize, &Lifted)> = functions
            .iter()
            .filter_map(|f| f.lifted.as_ref().map(|l| (f.pc, l)))
            .collect();
        let env = types::solve(
            &units,
            MappingLayout::Solidity,
            &[],
            &HashSet::new(),
            Decoder::Validating,
        );
        refine_types(&mut functions, &env);

        assert_eq!(
            functions[0].params[0].ty, "address",
            "known signature parameter must not be overwritten to uint160"
        );
    }

    #[test]
    fn array_access_info_recovers_struct_strides_and_guards_shifted_arrays() {
        let mut lifted = empty_lifted();
        let idx = expr::intern(Node::Arg(0));
        // Slot 2: 2-slot struct array (`keccak(2) + (i << 1)` and `keccak(2) + (i << 1) + 1`).
        let base2 = expr::intern(Node::Keccak(vec![expr::konst_u64(2)], 0));
        let k2_0 = expr::op2(op::ADD, base2, expr::op2(op::SHL, expr::konst_u64(1), idx));
        let k2_1 = expr::op2(op::ADD, k2_0, expr::konst_u64(1));
        // Slot 5: packed narrow array (`keccak(5) + (i >> 5)`).
        let base5 = expr::intern(Node::Keccak(vec![expr::konst_u64(5)], 0));
        let k5 = expr::op2(op::ADD, base5, expr::op2(op::SHR, expr::konst_u64(5), idx));
        // Slot 4: regular array with both plain `i` and `i * 2` accesses (must NOT become struct).
        let base4 = expr::intern(Node::Keccak(vec![expr::konst_u64(4)], 0));
        let k4_a = expr::op2(op::ADD, base4, idx);
        let k4_b = expr::op2(
            op::ADD,
            expr::op2(op::ADD, base4, expr::op2(op::MUL, idx, expr::konst_u64(2))),
            expr::konst_u64(1),
        );

        for (gen, key) in [(1, k2_0), (2, k2_1), (3, k5), (4, k4_a), (5, k4_b)] {
            lifted.nodes[0].stmts.push(Stmt::SStore {
                key,
                val: expr::konst_u64(gen as u64),
                transient: false,
                gen,
            });
        }
        let f = dummy_function(0x100, lifted);
        let info = array_access_info(&[f]);

        assert_eq!(info.strides.get(&U256::from_u64(2)), Some(&2));
        assert!(!info.strides.contains_key(&U256::from_u64(5)));
        assert!(!info.strides.contains_key(&U256::from_u64(4)));
        assert!(info.shifted.contains(&U256::from_u64(5)));

        let env = types::solve(
            &[],
            MappingLayout::Solidity,
            &[],
            &HashSet::new(),
            Decoder::Validating,
        );
        let mut storage = vec![
            StorageVar {
                fixed_array: false,
                slot: U256::from_u64(2).to_hex(),
                name: "stor_2".to_string(),
                ty: "uint256[]".to_string(),
                reads: 1,
                writes: 2,
                fields: Vec::new(),
                members: Vec::new(),
            },
            StorageVar {
                fixed_array: false,
                slot: U256::from_u64(5).to_hex(),
                name: "stor_5".to_string(),
                ty: "uint8[]".to_string(),
                reads: 1,
                writes: 1,
                fields: Vec::new(),
                members: Vec::new(),
            },
        ];
        refine_storage_types(&mut storage, &env, &PartsRead::new(), &info.shifted);
        assert_eq!(storage[1].ty, "uint256[]");
        struct_members(
            &mut storage,
            &env,
            &BTreeSet::new(),
            &PartsRead::new(),
            &SignedParts::new(),
            &info.strides,
        );
        assert_eq!(storage[0].members.len(), 2);
        assert_eq!(storage[0].members[0].name, "field0");
        assert_eq!(storage[0].members[1].name, "field1");
        assert_eq!(storage[0].declared_type(), "Struct_2[]");
    }

    #[test]
    fn select_jump_candidates_respects_cap_and_completeness() {
        let map: BTreeMap<usize, usize> = (0..600).map(|i| (i * 2, i)).collect();
        assert_eq!(select_jump_candidates(&[], &map), None);

        let exact_cap: Vec<usize> = (0..MAX_JUMP_CANDIDATES).map(|i| i * 2).collect();
        assert_eq!(
            select_jump_candidates(&exact_cap, &map).map(|v| v.len()),
            Some(MAX_JUMP_CANDIDATES)
        );

        let over_cap: Vec<usize> = (0..=MAX_JUMP_CANDIDATES).map(|i| i * 2).collect();
        assert_eq!(
            select_jump_candidates(&over_cap, &map),
            None,
            "exceeding MAX_JUMP_CANDIDATES must leave the jump unresolved"
        );

        // An unmapped candidate PC must not be silently dropped.
        assert_eq!(select_jump_candidates(&[0, 9999], &map), None);
    }

    #[test]
    fn hashed_slots_collects_edge_assigns_and_helper_arg_hashes() {
        let caller = expr::intern(Node::Env(op::CALLER, 0));
        let map_slot = expr::intern(Node::Keccak(vec![caller, expr::konst_u64(1)], 0));
        let field3 = expr::op2(op::ADD, map_slot, expr::konst_u64(3));
        let hashed_field3 = expr::intern(Node::Keccak(vec![field3], 0));

        // 1. Edge assign hash (matches `Store.0.6.12`/`0.8.26` `Wide.note` loop init).
        let mut l_edge = empty_lifted();
        l_edge
            .edge_assigns
            .insert((0, 0), vec![(expr::var(1), hashed_field3)]);
        let f_edge = dummy_function(0x100, l_edge);
        let found = hashed_slots(&[f_edge], MappingLayout::Solidity);
        assert!(found.contains(&Shape {
            root: U256::from_u64(1),
            steps: vec![ShapeStep::Key, ShapeStep::Offset(3)],
            space: SlotSpace::Persistent,
        }));

        // 2. Helper hashing `Node::Arg(0)` called with `keccak(caller, 2) + 4`.
        let map_slot2 = expr::intern(Node::Keccak(vec![caller, expr::konst_u64(2)], 0));
        let field4 = expr::op2(op::ADD, map_slot2, expr::konst_u64(4));
        let mut l_helper = empty_lifted();
        l_helper.n_args = 1;
        let arg_hash = expr::intern(Node::Keccak(vec![expr::intern(Node::Arg(0))], 0));
        l_helper.nodes[0].stmts.push(Stmt::SStore {
            key: arg_hash,
            val: expr::konst_u64(0),
            transient: false,
            gen: 1,
        });
        let mut f_helper = dummy_function(0x300, l_helper);
        f_helper.kind = FnKind::Internal;
        f_helper.n_args = 1;

        let mut l_caller = empty_lifted();
        l_caller.nodes[0].stmts.push(Stmt::Internal {
            callee: 0x300,
            args: vec![field4],
            results: Vec::new(),
            seq: 1,
            gen: Some(0),
        });
        let f_caller = dummy_function(0x200, l_caller);
        let found = hashed_slots(&[f_caller, f_helper], MappingLayout::Solidity);
        assert!(found.contains(&Shape {
            root: U256::from_u64(2),
            steps: vec![ShapeStep::Key, ShapeStep::Offset(4)],
            space: SlotSpace::Persistent,
        }));
    }

    #[test]
    fn name_storage_from_getters_ignores_shallow_length_getter() {
        let key_arg = expr::intern(Node::CallDataLoad(expr::konst_u64(4)));
        let idx_arg = expr::intern(Node::CallDataLoad(expr::konst_u64(36)));
        let map_head = expr::intern(Node::Keccak(vec![key_arg, expr::konst_u64(13)], 0));
        let elem_slot = expr::op2(
            op::ADD,
            expr::intern(Node::Keccak(vec![map_head], 0)),
            idx_arg,
        );

        let mut l_len = empty_lifted();
        l_len.nodes[0].term = Term::Return {
            data: Some(vec![expr::intern(Node::SLoad(map_head, false, 0))]),
            off: expr::konst_u64(0),
            len: expr::konst_u64(32),
        };
        let mut f_len = dummy_function(0x100, l_len);
        f_len.signature = Some("userCount(address)".to_string());

        let mut l_elem = empty_lifted();
        l_elem.nodes[0].term = Term::Return {
            data: Some(vec![expr::intern(Node::SLoad(elem_slot, false, 0))]),
            off: expr::konst_u64(0),
            len: expr::konst_u64(32),
        };
        let mut f_elem = dummy_function(0x200, l_elem);
        f_elem.signature = Some("perUser(address,uint256)".to_string());

        let mut storage = vec![StorageVar {
            fixed_array: false,
            slot: U256::from_u64(13).to_hex(),
            name: "stor_13".to_string(),
            ty: "mapping(address => uint256[])".to_string(),
            reads: 2,
            writes: 0,
            fields: Vec::new(),
            members: Vec::new(),
        }];
        name_storage_from_getters(&[f_len, f_elem], &mut storage, MappingLayout::Solidity);
        assert_eq!(storage[0].name, "perUser");
    }
}
