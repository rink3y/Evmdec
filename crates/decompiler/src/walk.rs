use crate::cfg::{AVal, Edge, Program, Recovered, Unit};
use crate::check;
use crate::decompile::Contract;
use crate::interp::Machine;
use crate::u256::U256;
use serde::Serialize;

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
    // Runs that reached a place the graph itself marks as not followed.
    pub unsure: usize,
    pub off: Vec<String>,
}

// Where a run is: in which function's graph, at which of its nodes. A call that is
// being made remembers the stack it was made with.
struct Frame<'a> {
    unit: Option<&'a Unit>,
    node: usize,
    entered: Vec<U256>,
}

struct Walker<'a> {
    prog: &'a Program,
    graph: &'a Recovered,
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

#[must_use]
pub fn walk(c: &Contract, runs: usize) -> Walk {
    let Some(graph) = c.graph.as_deref() else {
        return Walk::default();
    };
    let (prog, graph) = graph;
    let mut walker = Walker {
        prog,
        graph,
        frames: Vec::new(),
        lost: false,
        found: Walk::default(),
    };
    let entries = check::entries(c, &[]);
    check::watched(&c.info.runtime, &entries, runs, &mut |m| match m {
        None => walker.start(),
        Some(m) if !walker.lost => {
            if let Some(block) = prog
                .block_at_pc
                .get(&m.pc)
                .filter(|b| prog.blocks[**b].start == m.pc)
            {
                walker.entered(m, *block);
            }
        }
        Some(_) => {}
    });
    walker.found
}
