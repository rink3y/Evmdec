use crate::cfg::{AVal, Edge, Program, Recovered, Unit};
use crate::check;
use crate::decompile::Contract;
use crate::expr::{self, ExprId, Node};
use crate::interp::Machine;
use crate::keccak;
use crate::lift::{Lifted, Stmt, Term};
use crate::opcode as op;
use crate::u256::U256;
use serde::Serialize;
use std::collections::HashMap;
use std::rc::Rc;

/* What the decompiler prints is read off a graph: which block follows which, where one
function calls another, and what the call leaves on the stack. The check of single
blocks says nothing about that graph, and a file that is compiled and compared says
something only for the functions a compiler accepts. This walks the graph beside real
runs of the code. Every step a run takes has to be a step the graph has, and every call
has to leave what the graph says it leaves. No compiler is asked, so code of any
compiler is walked, and code no signature is known for. */
#[derive(Clone, Debug, Default, Serialize)]
pub struct Walk {
    pub runs: usize,
    pub steps: usize,
    pub calls: usize,
    // Values and statements the text is printed from that a run was held against.
    pub values: usize,
    // Runs that reached a place the graph itself marks as not followed.
    pub unsure: usize,
    pub off: Vec<String>,
}

/* What the text of one function is printed from: its nodes, each with the values it
says the stack holds as it starts and the statements it says the block makes. */
struct Read<'a> {
    name: &'a str,
    lifted: &'a Lifted,
    sites: HashMap<usize, [Option<Vec<usize>>; KINDS]>,
}

// The statements a run can be held against as it makes them, by the instruction that
// makes each: a store, a write to memory, a call, a log.
const KINDS: usize = 4;

fn kind_of(o: u8) -> Option<usize> {
    match o {
        op::SSTORE | op::TSTORE => Some(0),
        op::MSTORE | op::MSTORE8 => Some(1),
        op::CALL | op::CALLCODE | op::DELEGATECALL | op::STATICCALL => Some(2),
        // Tron's call with tokens and its instructions that stake are stated as calls.
        op::CALLTOKEN | op::FREEZE | op::UNFREEZE => Some(2),
        op::VOTEWITNESS..=op::UNDELEGATERESOURCE => Some(2),
        op::LOG0..=op::LOG4 => Some(3),
        _ => None,
    }
}

impl<'a> Read<'a> {
    /* A statement is matched to an instruction by its place among those of its kind.
    That holds only where the node keeps one statement for each such instruction of
    its block, so a kind it folded or dropped any of is left out. */
    fn new(name: &'a str, lifted: &'a Lifted, prog: &Program) -> Read<'a> {
        let mut sites = HashMap::new();
        for (i, nd) in lifted.nodes.iter().enumerate() {
            let Some(block) = prog.blocks.get(nd.block) else {
                continue;
            };
            let made = prog.insns[block.first..=block.last].iter();
            let made: Vec<usize> = made
                .filter_map(|insn| kind_of(op::read(insn.opcode)))
                .collect();
            let kept = |kind: usize| {
                let of_kind = |s: &Stmt| match s {
                    Stmt::SStore { .. } => kind == 0,
                    Stmt::MStore { .. } => kind == 1,
                    Stmt::Call { .. } => kind == 2,
                    Stmt::Log { .. } => kind == 3,
                    _ => false,
                };
                let stated = nd.stmts.iter().enumerate().filter(|(_, s)| of_kind(s));
                let stated: Vec<usize> = stated.map(|(j, _)| j).collect();
                let count = made.iter().filter(|k| **k == kind).count();
                (stated.len() == count).then_some(stated)
            };
            sites.insert(i, [kept(0), kept(1), kept(2), kept(3)]);
        }
        Read {
            name,
            lifted,
            sites,
        }
    }
}

type Stored = (HashMap<U256, U256>, HashMap<U256, U256>);

// What is kept once the instruction at hand has run.
enum After {
    Memory(u32),
    Storage(u32),
    Answer(u32, ExprId),
}

/* A run inside one function, as the text of that function reads it. A value that comes
from outside what the text can state, such as what a call gave back, is taken from the
run where it stands alone on the stack. So is a value the function was given: the text
numbers those its own way, and the stack shows which is which. Memory and storage are
kept as they were at each point a read in the text names. */
struct Values<'a> {
    read: &'a Read<'a>,
    /* The node a run is in. One block can stand in several nodes, each for another way
    of reaching it, so a run is followed from the first node along the ways the nodes
    give. Where it takes a way they do not have, it is followed no further. */
    node: Option<usize>,
    started: bool,
    // Whether stores are all that writes memory or storage in the node.
    alone: bool,
    known: HashMap<ExprId, U256>,
    memory: HashMap<u32, Rc<Vec<u8>>>,
    storage: HashMap<u32, Rc<Stored>>,
    answers: HashMap<u32, Rc<Vec<u8>>>,
    passed: [usize; KINDS],
    after: Option<After>,
    // The two ways a test goes and the way the text says this run takes.
    tested: Option<(usize, usize, bool)>,
}

fn word_at(bytes: &[u8], at: U256) -> U256 {
    let mut word = [0u8; 32];
    if let Some(at) = at.as_usize() {
        for (i, byte) in word.iter_mut().enumerate() {
            *byte = bytes.get(at.saturating_add(i)).copied().unwrap_or(0);
        }
    }
    U256::from_be_bytes(&word)
}

impl<'a> Values<'a> {
    fn new(read: &'a Read<'a>) -> Values<'a> {
        Values {
            read,
            node: None,
            started: false,
            alone: false,
            known: HashMap::new(),
            memory: HashMap::new(),
            storage: HashMap::new(),
            answers: HashMap::new(),
            passed: [0; KINDS],
            after: None,
            tested: None,
        }
    }

    // The value the text gives, or nothing where it rests on something not kept.
    fn value(
        &self,
        e: ExprId,
        m: &Machine<'_>,
        memo: &mut HashMap<ExprId, Option<U256>>,
    ) -> Option<U256> {
        if let Some(found) = memo.get(&e) {
            return *found;
        }
        let host = m.host;
        let found = match expr::node(e) {
            Node::Const(c) => Some(c),
            Node::Env(o, _) => match o {
                op::ADDRESS => Some(host.address),
                op::ORIGIN => Some(host.origin),
                op::CALLER => Some(host.caller),
                op::CALLVALUE => Some(host.callvalue),
                op::CALLTOKENVALUE | op::CALLTOKENID => Some(U256::ZERO),
                op::CALLDATASIZE => Some(U256::from(host.calldata.len())),
                op::CODESIZE => Some(U256::from(m.code.len())),
                op::GASPRICE => Some(host.gasprice),
                op::COINBASE => Some(host.coinbase),
                op::TIMESTAMP => Some(host.timestamp),
                op::NUMBER => Some(host.number),
                op::PREVRANDAO => Some(host.prevrandao),
                op::GASLIMIT => Some(host.gaslimit),
                op::CHAINID => Some(host.chainid),
                op::BASEFEE => Some(host.basefee),
                op::BLOBBASEFEE => Some(host.blobbasefee),
                // The gas left, the size of memory or of the last answer: each read of
                // one gives another number, and the text does not say which this is.
                _ => None,
            },
            Node::CallDataLoad(at) => {
                let at = self.value(at, m, memo)?;
                Some(word_at(&host.calldata, at))
            }
            Node::MLoad(at, version) => {
                let held = self.memory.get(&version)?;
                Some(word_at(held, self.value(at, m, memo)?))
            }
            Node::SLoad(key, transient, version) => {
                let held = self.storage.get(&version)?;
                let key = self.value(key, m, memo)?;
                Some(match transient {
                    true => held.1.get(&key).copied().unwrap_or(U256::ZERO),
                    false => held
                        .0
                        .get(&key)
                        .copied()
                        .unwrap_or_else(|| host.storage(key)),
                })
            }
            Node::Keccak(words, tail) => {
                let mut bytes = Vec::new();
                for (i, w) in words.iter().enumerate() {
                    let word = self.value(*w, m, memo)?.to_be_bytes();
                    let last = tail > 0 && i == words.len() - 1;
                    bytes.extend_from_slice(match last {
                        true => &word[32 - tail as usize..],
                        false => &word,
                    });
                }
                Some(U256::from_be_bytes(&keccak::keccak256(&bytes)))
            }
            Node::KeccakMem(at, length, version) => {
                let held = self.memory.get(&version)?;
                let at = self.value(at, m, memo)?.as_usize()?;
                let length = self.value(length, m, memo)?.as_usize()?;
                let bytes: Vec<u8> = (0..length.min(1 << 20))
                    .map(|i| held.get(at.saturating_add(i)).copied().unwrap_or(0))
                    .collect();
                (length <= 1 << 20).then(|| U256::from_be_bytes(&keccak::keccak256(&bytes)))
            }
            Node::ReturnData(call, at) => {
                let answer = self.answers.get(&call)?;
                let at = self.value(at, m, memo)?;
                let whole = at.as_usize().is_some_and(|at| at + 32 <= answer.len());
                whole.then(|| word_at(answer, at))
            }
            Node::CopiedWord(kind, from, version) => {
                let from = self.value(from, m, memo)?;
                match kind {
                    op::CALLDATACOPY => Some(word_at(&host.calldata, from)),
                    op::CODECOPY => Some(word_at(m.code, from)),
                    op::MCOPY => Some(word_at(self.memory.get(&version)?, from)),
                    _ => None,
                }
            }
            Node::CallResult(_)
            | Node::CreateResult(_)
            | Node::Arg(_)
            | Node::Var(_)
            | Node::IntRet(..)
            | Node::Unknown(_) => self.known.get(&e).copied(),
            Node::Op(o, of) => {
                let given: Option<Vec<U256>> = of.iter().map(|x| self.value(*x, m, memo)).collect();
                crate::verify::computed(o, &given?)
            }
        };
        memo.insert(e, found);
        found
    }
}

// Where a run is: in which function's graph, at which of its nodes. A call that is
// being made remembers the stack it was made with.
struct Frame<'a> {
    unit: Option<&'a Unit>,
    node: usize,
    entered: Vec<U256>,
    values: Option<Values<'a>>,
}

struct Walker<'a> {
    prog: &'a Program,
    graph: &'a Recovered,
    // The text of each function, by the block the function starts at.
    reads: &'a HashMap<usize, Read<'a>>,
    frames: Vec<Frame<'a>>,
    // A run is walked until it leaves the graph. What it does after that says nothing.
    lost: bool,
    found: Walk,
}

impl<'a> Walker<'a> {
    fn start(&mut self) {
        self.frames.clear();
        self.lost = false;
        self.found.runs += 1;
    }

    fn off(&mut self, said: String) {
        self.lost = true;
        if self.found.off.len() < 64 && !self.found.off.contains(&said) {
            self.found.off.push(said);
        }
    }

    fn at(&self, block: usize) -> String {
        format!("{:#x}", self.prog.blocks[block].start)
    }

    // The values a call was said to leave, against the ones it left.
    fn returned(&mut self, m: &Machine<'_>, caller: usize, to: usize) {
        let frame = &self.frames[caller];
        let (Some(unit), entered) = (frame.unit, &frame.entered) else {
            return;
        };
        let node = &unit.nodes[frame.node];
        let ways = node
            .succs
            .iter()
            .filter(|(_, e)| *e == Edge::Return)
            .count();
        let Some(call) = node.call.as_ref().filter(|_| ways == 1) else {
            return;
        };
        self.found.calls += 1;
        let left = entered.len() + call.pushed.len();
        let Some(under) = left.checked_sub(usize::from(call.consumed)) else {
            return;
        };
        let here = format!(
            "the call from {} back to {}",
            self.at(node.block),
            self.at(to)
        );
        if m.stack.len() != under {
            let said = format!("{here} leaves {} on the stack, not {under}", m.stack.len());
            return self.off(said);
        }
        let first = m.stack.len() - call.pushed.len();
        for (i, said) in call.pushed.iter().enumerate() {
            let held = m.stack[first + i];
            let expected = match said {
                AVal::Const(c) | AVal::Pc(c) => Some(*c),
                AVal::Slot(k) => entered
                    .len()
                    .checked_sub(1 + usize::from(*k))
                    .map(|at| entered[at]),
                _ => None,
            };
            if expected.is_some_and(|e| e != held) {
                let said = format!(
                    "{here} was said to leave {said:?} as its value {i}, and left {held:?}"
                );
                return self.off(said);
            }
        }
    }

    fn entered(&mut self, m: &Machine<'_>, block: usize) {
        self.found.steps += 1;
        let Some(top) = self.frames.len().checked_sub(1) else {
            let main = &self.graph.main;
            let node = main.entry;
            if main.nodes.get(node).is_none_or(|n| n.block != block) {
                return self.off(format!(
                    "the run starts at {}, not where the graph does",
                    self.at(block)
                ));
            }
            self.frames.push(Frame {
                unit: Some(main),
                node,
                entered: Vec::new(),
                values: None,
            });
            return;
        };
        let Some(unit) = self.frames[top].unit else {
            // Inside a function whose graph is not kept. It is left where the caller
            // goes on.
            let Some(caller) = top.checked_sub(1) else {
                return;
            };
            let Some(outer) = self.frames[caller].unit else {
                return;
            };
            let from = &outer.nodes[self.frames[caller].node];
            let back = from
                .succs
                .iter()
                .find(|(s, e)| *e == Edge::Return && outer.nodes[*s].block == block);
            let room = self.frames[caller].entered.len();
            let fits = from
                .call
                .as_ref()
                .is_some_and(|c| room + c.pushed.len() == m.stack.len() + usize::from(c.consumed));
            if let Some((next, _)) = back.filter(|_| fits) {
                self.frames.pop();
                self.returned(m, caller, block);
                self.frames[caller].node = *next;
            }
            return;
        };
        let node = &unit.nodes[self.frames[top].node];
        if let Some(call) = node.call.as_ref().filter(|c| c.callee == block) {
            self.frames[top].entered = m.stack.clone();
            let callee = self.graph.functions.get(&call.callee);
            let node = callee.map_or(0, |u| u.entry);
            self.frames.push(Frame {
                unit: callee,
                node,
                entered: Vec::new(),
                values: None,
            });
            return;
        }
        let ahead = |(s, e): &&(usize, Edge)| *e != Edge::Return && unit.nodes[*s].block == block;
        if let Some((next, _)) = node.succs.iter().find(ahead) {
            self.frames[top].node = *next;
            return;
        }
        if node.returns_via.is_some() && top > 0 {
            let caller = top - 1;
            let Some(outer) = self.frames[caller].unit else {
                return;
            };
            let from = &outer.nodes[self.frames[caller].node];
            let back = from
                .succs
                .iter()
                .find(|(s, e)| *e == Edge::Return && outer.nodes[*s].block == block);
            let Some((next, _)) = back.copied() else {
                let said = format!(
                    "the function called from {} returns to {}, where its caller does not go on",
                    self.at(from.block),
                    self.at(block)
                );
                return self.off(said);
            };
            self.frames.pop();
            self.returned(m, caller, block);
            self.frames[caller].node = next;
            return;
        }
        if node.unresolved || node.infeasible || node.computed_cut || unit.budget_exhausted {
            self.lost = true;
            self.found.unsure += 1;
            return;
        }
        self.off(format!(
            "{} follows {} in a run and not in the graph",
            self.at(block),
            self.at(node.block)
        ));
    }
}

impl<'a> Walker<'a> {
    // What the instruction that has just run leaves is kept under the name the text
    // reads it by.
    fn ran(&mut self, m: &Machine<'_>) {
        let Some(values) = self.frames.last_mut().and_then(|f| f.values.as_mut()) else {
            return;
        };
        match values.after.take() {
            Some(After::Memory(version)) => {
                values.memory.insert(version, Rc::new(m.memory.clone()));
            }
            Some(After::Storage(version)) => {
                let held = (m.storage.clone(), m.transient.clone());
                values.storage.insert(version, Rc::new(held));
            }
            Some(After::Answer(call, result)) => {
                values.answers.insert(call, Rc::new(m.returndata.clone()));
                if let Some(answered) = m.stack.last() {
                    values.known.insert(result, *answered);
                }
            }
            None => {}
        }
    }

    // A function is read from where a run enters it: a call from another function, or
    // the jump the code makes to it for a selector.
    fn arrived(&mut self, m: &Machine<'_>, block: usize, depth: usize) {
        let reads = self.reads;
        let called = self.frames.len() > depth;
        let outermost = self.frames.len() == 1 && depth == 1;
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        if called || outermost {
            if let Some(read) = reads.get(&block) {
                frame.values = Some(Values::new(read));
            }
        }
        let Some(values) = frame.values.as_mut() else {
            return;
        };
        let lifted = values.read.lifted;
        let stands = |n: &usize| lifted.nodes.get(*n).is_some_and(|nd| nd.block == block);
        let next = match (values.started, values.node) {
            (false, _) => Some(lifted.entry).filter(stands),
            (true, Some(from)) => {
                let mut ways: Vec<usize> = lifted.nodes[from].succs.clone();
                ways.sort_unstable();
                ways.dedup();
                ways.retain(stands);
                match ways.as_slice() {
                    [one] => Some(*one),
                    _ => None,
                }
            }
            (true, None) => None,
        };
        values.started = true;
        let mut memo = HashMap::new();
        let mut given: Vec<ExprId> = Vec::new();
        if let Some(from) = values.node {
            for s in &lifted.nodes[from].stmts {
                let Stmt::Assign { var, value } = s else {
                    continue;
                };
                match values.value(*value, m, &mut memo) {
                    Some(x) => values.known.insert(*var, x),
                    None => values.known.remove(var),
                };
            }
            let way = next.and_then(|to| lifted.edge_assigns.get(&(from, to)));
            let way: Vec<(ExprId, Option<U256>)> = way
                .into_iter()
                .flatten()
                .map(|(var, value)| (*var, values.value(*value, m, &mut memo)))
                .collect();
            for (var, x) in way {
                match x {
                    Some(x) => {
                        values.known.insert(var, x);
                        given.push(var);
                    }
                    None => {
                        values.known.remove(&var);
                    }
                }
            }
        }
        let tested = values.tested.take();
        values.node = next;
        values.passed = [0; KINDS];
        values.after = None;
        let Some(n) = next else {
            return;
        };
        let nd = &lifted.nodes[n];
        let here = format!("in {} at {:#x}", values.read.name, m.pc);
        let mut wrong: Option<String> = None;
        if let Some((yes, no, said)) = tested.filter(|(yes, no, _)| n == *yes || n == *no) {
            self.found.values += 1;
            let taken = if said { yes } else { no };
            if n != taken {
                wrong = Some(format!(
                    "{here}: the test before goes the other way than the text says"
                ));
            }
        }
        /* What a statement of this node gave the last time the run was here is not what
        it gives this time. It is kept again as the statement is made, and only where
        nothing else in the node writes under the same name. */
        for s in &nd.stmts {
            match s {
                Stmt::Assign { var, .. } => {
                    values.known.remove(var);
                }
                Stmt::MStore { gen, .. } | Stmt::Copy { gen, .. } | Stmt::Create { gen, .. } => {
                    values.memory.remove(gen);
                }
                Stmt::SStore { gen, .. } => {
                    values.storage.remove(&(*gen + 1));
                }
                _ => {}
            }
        }
        let other = |s: &Stmt| {
            let writes = matches!(s, Stmt::Copy { .. } | Stmt::Create { .. });
            writes || matches!(s, Stmt::Call { .. } | Stmt::Internal { .. })
        };
        values.alone = !nd.stmts.iter().any(other);
        values.memory.insert(nd.mgen, Rc::new(m.memory.clone()));
        let held = (m.storage.clone(), m.transient.clone());
        values.storage.insert(nd.sgen, Rc::new(held));
        let mut memo = HashMap::new();
        let said = nd.entry_stack.iter().rev();
        for (i, (said, held)) in said.zip(m.stack.iter().rev()).enumerate() {
            let outside = matches!(
                expr::node(*said),
                Node::Var(_)
                    | Node::IntRet(..)
                    | Node::Unknown(_)
                    | Node::CallResult(_)
                    | Node::CreateResult(_)
            );
            if outside && !given.contains(said) {
                values.known.insert(*said, *held);
                continue;
            }
            match values.value(*said, m, &mut memo) {
                Some(x) => {
                    self.found.values += 1;
                    if x != *held && wrong.is_none() {
                        wrong = Some(format!(
                            "{here}: value {i} on the stack is read as {x:?}, and the run has {held:?}"
                        ));
                    }
                }
                None if matches!(expr::node(*said), Node::Arg(_)) => {
                    values.known.insert(*said, *held);
                }
                None => {}
            }
        }
        if let Some(said) = wrong {
            self.off(said);
        }
    }

    // The instruction about to run, against the statement the text has for it.
    fn doing(&mut self, m: &Machine<'_>) {
        /* A block that ends in a call may stand in the text with what the function it
        calls does written into it. Its statements are then more than its own
        instructions make, and none is matched to one. */
        let calls = self.frames.last().is_some_and(|f| {
            let node = f.unit.and_then(|unit| unit.nodes.get(f.node));
            node.is_none_or(|node| node.call.is_some())
        });
        let Some(values) = self.frames.last_mut().and_then(|f| f.values.as_mut()) else {
            return;
        };
        let (Some(n), Some(o)) = (values.node, m.code.get(m.pc).copied()) else {
            return;
        };
        let o = op::read(o);
        let nd = &values.read.lifted.nodes[n];
        let top = |k: usize| m.stack.len().checked_sub(1 + k).map(|at| m.stack[at]);
        let mut memo = HashMap::new();
        // Each pair is a value the text gives and the one the run is about to use.
        let mut held: Vec<(&str, Option<U256>, Option<U256>)> = Vec::new();
        if let Some(kind) = kind_of(o).filter(|_| !calls) {
            let passed = values.passed[kind];
            values.passed[kind] += 1;
            let sites = values
                .read
                .sites
                .get(&n)
                .and_then(|kinds| kinds[kind].as_ref());
            let stated = sites.and_then(|at| at.get(passed)).map(|j| &nd.stmts[*j]);
            match stated {
                Some(Stmt::SStore {
                    key,
                    val,
                    transient,
                    gen,
                }) if *transient == (o == op::TSTORE) => {
                    held.push((
                        "the slot of a store",
                        values.value(*key, m, &mut memo),
                        top(0),
                    ));
                    held.push((
                        "the value of a store",
                        values.value(*val, m, &mut memo),
                        top(1),
                    ));
                    values.after = values.alone.then_some(After::Storage(*gen + 1));
                }
                Some(Stmt::MStore {
                    off,
                    val,
                    width,
                    gen,
                }) if (*width == 1) == (o == op::MSTORE8) => {
                    held.push((
                        "the place of a write to memory",
                        values.value(*off, m, &mut memo),
                        top(0),
                    ));
                    let low = |x: U256| match width {
                        1 => x & U256::from_u64(0xff),
                        _ => x,
                    };
                    let said = values.value(*val, m, &mut memo).map(low);
                    held.push(("the value of a write to memory", said, top(1).map(low)));
                    values.after = values.alone.then_some(After::Memory(*gen));
                }
                Some(Stmt::Call {
                    seq,
                    kind,
                    addr,
                    value,
                    result,
                    ..
                }) if *kind == o => {
                    let low = |x: U256| x & expr::mask_bits(160);
                    let said = values.value(*addr, m, &mut memo).map(low);
                    // One of Tron's that stake acts on the contract itself, and has no
                    // address on the stack to hold the text against.
                    let stakes = matches!(o, op::FREEZE..=op::UNDELEGATERESOURCE);
                    if !stakes {
                        held.push(("the address of a call", said, top(1).map(low)));
                    }
                    if let Some(value) = value.filter(|_| matches!(o, op::CALL | op::CALLCODE)) {
                        held.push((
                            "the value of a call",
                            values.value(value, m, &mut memo),
                            top(2),
                        ));
                    }
                    values.after = Some(After::Answer(*seq, *result));
                }
                Some(Stmt::Log { topics, data, .. }) => {
                    for (i, topic) in topics.iter().enumerate() {
                        held.push((
                            "a topic of a log",
                            values.value(*topic, m, &mut memo),
                            top(2 + i),
                        ));
                    }
                    let length = top(1).and_then(|l| l.as_usize()).unwrap_or(0);
                    let words = data.iter().flatten().enumerate();
                    for (i, word) in words.filter(|(i, _)| 32 * (i + 1) <= length) {
                        let at = top(0).map(|at| at.wrapping_add(U256::from(32 * i)));
                        let logged = at.map(|at| word_at(&m.memory, at));
                        held.push((
                            "a value of a log",
                            values.value(*word, m, &mut memo),
                            logged,
                        ));
                    }
                }
                _ => {}
            }
        }
        match (&nd.term, o) {
            (
                Term::Branch {
                    cond,
                    t: Some(yes),
                    f: no,
                },
                op::JUMPI,
            ) if yes != no => {
                let said = values.value(*cond, m, &mut memo);
                values.tested = said.map(|x| (*yes, *no, !x.is_zero()));
            }
            (Term::Return { data, .. }, op::RETURN) | (Term::Revert { data, .. }, op::REVERT) => {
                let length = top(1).and_then(|l| l.as_usize()).unwrap_or(0);
                let words = data.iter().flatten().enumerate();
                for (i, word) in words.filter(|(i, _)| 32 * (i + 1) <= length) {
                    let at = top(0).map(|at| at.wrapping_add(U256::from(32 * i)));
                    let given = at.map(|at| word_at(&m.memory, at));
                    held.push((
                        "a value given back",
                        values.value(*word, m, &mut memo),
                        given,
                    ));
                }
            }
            _ => {}
        }
        let name = values.read.name;
        let mut wrong: Option<String> = None;
        for (what, said, run) in held {
            let (Some(said), Some(run)) = (said, run) else {
                continue;
            };
            self.found.values += 1;
            if said != run && wrong.is_none() {
                wrong = Some(format!(
                    "in {name} at {:#x}: {what} is read as {said:?}, and the run has {run:?}",
                    m.pc
                ));
            }
        }
        if let Some(said) = wrong {
            self.off(said);
        }
    }
}

#[must_use]
pub fn walk(c: &Contract, runs: usize) -> Walk {
    let Some(graph) = c.graph.as_deref() else {
        return Walk::default();
    };
    let (prog, graph) = graph;
    let mut reads: HashMap<usize, Read<'_>> = HashMap::new();
    for f in &c.functions {
        let block = prog
            .block_at_pc
            .get(&f.pc)
            .filter(|b| prog.blocks[**b].start == f.pc);
        if let (Some(block), Some(lifted)) = (block, f.lifted.as_ref()) {
            reads.insert(*block, Read::new(&f.name, lifted, prog));
        }
    }
    let mut walker = Walker {
        prog,
        graph,
        reads: &reads,
        frames: Vec::new(),
        lost: false,
        found: Walk::default(),
    };
    let entries = check::entries(c, &[]);
    check::watched(&c.info.runtime, &entries, runs, &mut |m| match m {
        None => walker.start(),
        Some(m) if !walker.lost => {
            walker.ran(m);
            if let Some(block) = prog
                .block_at_pc
                .get(&m.pc)
                .filter(|b| prog.blocks[**b].start == m.pc)
            {
                let depth = walker.frames.len();
                walker.entered(m, *block);
                if !walker.lost {
                    walker.arrived(m, *block, depth);
                }
            }
            if !walker.lost {
                walker.doing(m);
            }
        }
        Some(_) => {}
    });
    walker.found
}
