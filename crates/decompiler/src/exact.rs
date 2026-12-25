use crate::opcode as op;
use crate::U256;
use std::collections::BTreeMap;

/* Bytecode turned into an assembly block instruction by instruction, with no analysis in
between. It is the form every function can fall back to, so nothing here may guess.

The machine's stack is kept in memory below `SHIFT` and the program's own memory starts
at `SHIFT`. Variables would be simpler, but a compiler reaches only sixteen of them. */
const SHIFT: u64 = 0x8000;
const FAR: &str = "0xffffffff";
const LEAF: usize = 4;

struct Stack {
    top: i64,
    constants: BTreeMap<i64, U256>,
}

fn home(index: i64) -> String {
    match index {
        0 => "sp".to_string(),
        i if i > 0 => format!("add(sp, {:#x})", 32 * i),
        i => format!("sub(sp, {:#x})", -32 * i),
    }
}

impl Stack {
    fn pop(&mut self) -> String {
        self.top -= 1;
        match self.constants.remove(&self.top) {
            Some(c) => c.to_hex(),
            None => format!("mload({})", home(self.top)),
        }
    }

    fn constant(&self, depth: i64) -> Option<U256> {
        self.constants.get(&(self.top - 1 - depth)).copied()
    }

    fn push_constant(&mut self, value: U256) {
        self.constants.insert(self.top, value);
        self.top += 1;
    }

    fn push(&mut self, value: &str, out: &mut Vec<String>) {
        out.push(format!("mstore({}, {value})", home(self.top)));
        self.top += 1;
    }

    fn dup(&mut self, n: i64, out: &mut Vec<String>) {
        let from = self.top - n;
        match self.constants.get(&from).copied() {
            Some(c) => self.push_constant(c),
            None => self.push(&format!("mload({})", home(from)), out),
        }
    }

    fn swap(&mut self, n: i64, out: &mut Vec<String>) {
        let (a, b) = (self.top - 1, self.top - 1 - n);
        match (self.constants.remove(&a), self.constants.remove(&b)) {
            (Some(x), Some(y)) => {
                self.constants.insert(a, y);
                self.constants.insert(b, x);
            }
            (Some(x), None) => {
                out.push(format!("mstore({}, mload({}))", home(a), home(b)));
                self.constants.insert(b, x);
            }
            (None, Some(y)) => {
                out.push(format!("mstore({}, mload({}))", home(b), home(a)));
                self.constants.insert(a, y);
            }
            (None, None) => out.push(format!(
                "{{ let t := mload({}) mstore({}, mload({})) mstore({}, t) }}",
                home(a),
                home(a),
                home(b),
                home(b)
            )),
        }
    }

    fn settled(&self) -> Vec<String> {
        let stores = self.constants.iter();
        let mut out: Vec<String> = stores
            .map(|(i, c)| format!("mstore({}, {})", home(*i), c.to_hex()))
            .collect();
        if self.top != 0 {
            out.push(format!("sp := {}", home(self.top)));
        }
        out
    }
}

#[derive(Clone, Copy)]
enum MemLen {
    Fixed(u64),
    Operand(usize),
}

fn memory_operands(o: u8) -> &'static [(usize, MemLen)] {
    match o {
        op::MLOAD | op::MSTORE => &[(0, MemLen::Fixed(32))],
        op::MSTORE8 => &[(0, MemLen::Fixed(1))],
        op::KECCAK256 | op::RETURN | op::REVERT | op::LOG0..=op::LOG4 => &[(0, MemLen::Operand(1))],
        op::CALLDATACOPY | op::RETURNDATACOPY => &[(0, MemLen::Operand(2))],
        op::EXTCODECOPY => &[(1, MemLen::Operand(3))],
        op::MCOPY => &[(0, MemLen::Operand(2)), (1, MemLen::Operand(2))],
        op::CREATE | op::CREATE2 => &[(1, MemLen::Operand(2))],
        op::CALL | op::CALLCODE => &[(3, MemLen::Operand(4)), (5, MemLen::Operand(6))],
        op::DELEGATECALL | op::STATICCALL => &[(2, MemLen::Operand(3)), (4, MemLen::Operand(5))],
        _ => &[],
    }
}

fn placed(o: u8, mut operands: Vec<String>) -> Vec<String> {
    for (at, length) in memory_operands(o) {
        operands[*at] = match length {
            MemLen::Operand(n) => format!("ml({}, {})", operands[*at], operands[*n]),
            MemLen::Fixed(_) => format!("m({})", operands[*at]),
        };
    }
    operands
}

struct Translation<'a> {
    code: &'a [u8],
    end: usize,
    prevrandao: bool,
    reads_code: bool,
    track_size: bool,
}

fn word_at(code: &[u8], from: usize) -> U256 {
    let mut bytes = [0u8; 32];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = code.get(from.saturating_add(i)).copied().unwrap_or(0);
    }
    U256::from_be_bytes(&bytes)
}

impl Translation<'_> {
    fn copy_code(&mut self, st: &mut Stack, out: &mut Vec<String>) {
        let known = st.constant(1).zip(st.constant(2));
        let (dest, from, len) = (st.pop(), st.pop(), st.pop());
        let fixed = known.and_then(|(from, len)| from.as_usize().zip(len.as_usize()));
        let Some((from, len)) = fixed.filter(|(_, len)| *len <= self.code.len() + 64) else {
            self.reads_code = true;
            if self.track_size {
                out.push(format!("msz := mx(msz, {dest}, {len})"));
            }
            out.push(format!("cc(ml({dest}, {len}), {from}, {len})"));
            return;
        };
        if len == 0 {
            return;
        }
        if self.track_size {
            out.push(format!("msz := mx(msz, {dest}, {len:#x})"));
        }
        let mut line = format!("{{ let d := ml({dest}, {len:#x})");
        for k in (0..len / 32 * 32).step_by(32) {
            let word = word_at(self.code, from.saturating_add(k)).to_hex();
            line.push_str(&format!(" mstore(add(d, {k:#x}), {word})"));
        }
        let rest = len % 32;
        if rest != 0 {
            let k = len - rest;
            let keep = U256::MAX >> (8 * rest as u32);
            let word = word_at(self.code, from.saturating_add(k)) & !keep;
            let at = format!("add(d, {k:#x})");
            let merged = format!("or(and(mload({at}), {}), {})", keep.to_hex(), word.to_hex());
            line.push_str(&format!(" mstore({at}, {merged})"));
        }
        line.push_str(" }");
        out.push(line);
    }

    fn block(&mut self, start: usize, jump_end: &str) -> Vec<String> {
        let code = self.code;
        let mut st = Stack {
            top: 0,
            constants: BTreeMap::new(),
        };
        let mut out = Vec::new();
        if start >= self.end {
            out.push("stop()".to_string());
            return out;
        }
        let mut pc = start + usize::from(code[start] == op::JUMPDEST);
        loop {
            if pc >= self.end {
                out.push("stop()".to_string());
                return out;
            }
            let o = code[pc];
            let at = pc;
            pc += 1;
            match o {
                op::JUMPDEST => {
                    out.extend(st.settled());
                    out.push(format!("ip := {at:#x}"));
                    return out;
                }
                op::PUSH0 => st.push_constant(U256::ZERO),
                op::PUSH1..=op::PUSH32 => {
                    let n = usize::from(o - op::PUSH1) + 1;
                    st.push_constant(word_at(code, pc) >> (8 * (32 - n as u32)));
                    pc += n;
                }
                0x80..=0x8f => st.dup(i64::from(o - 0x80) + 1, &mut out),
                0x90..=0x9f => st.swap(i64::from(o - 0x90) + 1, &mut out),
                op::POP => {
                    st.pop();
                }
                op::PC => st.push_constant(U256::from(at)),
                op::CODESIZE => st.push_constant(U256::from(code.len())),
                op::MSIZE => st.push("msz", &mut out),
                op::CODECOPY => self.copy_code(&mut st, &mut out),
                op::JUMP => {
                    out.push(format!("ip := {}", st.pop()));
                    out.extend(st.settled());
                    return out;
                }
                op::JUMPI => {
                    let (target, taken) = (st.pop(), st.pop());
                    let moved = st.settled().join(" ");
                    out.push(format!(
                        "if {taken} {{ ip := {target} {moved} {jump_end} }}"
                    ));
                }
                _ => {
                    let known = op::info(o).filter(|_| o != op::INVALID);
                    let Some(info) = known else {
                        out.push("invalid()".to_string());
                        return out;
                    };
                    let name = match o {
                        0x44 if !self.prevrandao => "difficulty".to_string(),
                        _ => info.name.to_ascii_lowercase(),
                    };
                    let operands: Vec<String> = (0..info.pops).map(|_| st.pop()).collect();
                    if self.track_size && !matches!(o, op::RETURN | op::REVERT) {
                        for (at, length) in memory_operands(o) {
                            match length {
                                MemLen::Fixed(n) => {
                                    out.push(format!("msz := mx(msz, {}, {n:#x})", operands[*at]));
                                }
                                MemLen::Operand(n) => {
                                    out.push(format!(
                                        "msz := mx(msz, {}, {})",
                                        operands[*at], operands[*n]
                                    ));
                                }
                            }
                        }
                    }
                    let call = format!("{name}({})", placed(o, operands).join(", "));
                    match info.pushes {
                        0 => out.push(call),
                        _ => st.push(&call, &mut out),
                    }
                    let ends = [op::STOP, op::RETURN, op::REVERT, op::SELFDESTRUCT];
                    if ends.contains(&o) {
                        return out;
                    }
                }
            }
        }
    }
}

/* A chain of comparisons would cost one test per block on every jump. Halving the range
keeps a jump at a dozen tests in the largest contract. The tests are `if` and never
`switch`: a switch keeps its value on the compiler's stack for as long as a case runs,
and a dozen of them nested leave no room to reach a variable. Every leaf ends in `done`,
so nothing runs on into the next test, and a key no leaf took ends in `missed`. */
fn tree(
    on: &str,
    keys: &[usize],
    leaf: &dyn Fn(usize) -> Vec<String>,
    (done, missed): (&str, &str),
    depth: usize,
) -> String {
    let pad = "    ".repeat(depth);
    if keys.len() <= LEAF {
        let mut text = String::new();
        for key in keys {
            let lines = leaf(*key).into_iter();
            let body: String = lines.map(|l| format!("{pad}    {l}\n")).collect();
            text.push_str(&format!(
                "{pad}if eq({on}, {key:#x}) {{\n{body}{pad}    {done}\n{pad}}}\n"
            ));
        }
        return text;
    }
    let (low, high) = keys.split_at(keys.len() / 2);
    let below = tree(on, low, leaf, (done, missed), depth + 1);
    let above = tree(on, high, leaf, (done, missed), depth);
    let edge = high[0];
    // A key in the lower half that no leaf took is a key that is not there. Going
    // round again with it would never end.
    format!("{pad}if lt({on}, {edge:#x}) {{\n{below}{pad}    {missed}\n{pad}}}\n{above}")
}

fn jumpdests(code: &[u8], end: usize) -> Vec<usize> {
    op::each(&code[..end])
        .filter(|(_, o)| *o == op::JUMPDEST)
        .map(|(pc, _)| pc)
        .collect()
}

fn has_msize(code: &[u8], end: usize, starts: &[usize]) -> bool {
    for &start in starts {
        if start >= end {
            continue;
        }
        let mut pc = start + usize::from(code[start] == op::JUMPDEST);
        while pc < end {
            let o = code[pc];
            pc += 1;
            match o {
                op::JUMPDEST => break,
                op::MSIZE => return true,
                op::PUSH1..=op::PUSH32 => pc += usize::from(o - op::PUSH1) + 1,
                op::JUMP | op::STOP | op::RETURN | op::REVERT | op::INVALID | op::SELFDESTRUCT => {
                    break
                }
                _ if op::info(o).is_none() => break,
                _ => {}
            }
        }
    }
    false
}

const PLACES: &str = "            function m(x) -> y {
                if gt(x, FAR) { invalid() }
                y := add(x, SHIFT)
            }
            function ml(x, n) -> y {
                if n { if or(gt(x, FAR), gt(n, FAR)) { invalid() } }
                y := add(x, SHIFT)
            }
";

const EXPAND: &str = "            function mx(s, x, n) -> r {
                r := s
                if n {
                    let e := add(x, n)
                    if lt(e, x) { invalid() }
                    let u := and(add(e, 31), not(31))
                    if lt(u, e) { invalid() }
                    if gt(u, r) { r := u }
                }
            }
";

const COPY: &str = "            function cc(d, o, n) {
                for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                    let p := add(o, i)
                    if lt(p, o) { p := not(0) }
                    mstore8(add(d, i), byte(and(p, 31), cw(shr(5, p))))
                }
            }
";

const TRACKED_STACK: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Const(U256),
    Static,
    Computed,
}

impl Slot {
    fn join(self, other: Slot) -> Slot {
        match (self, other) {
            (Slot::Computed, _) | (_, Slot::Computed) => Slot::Computed,
            (Slot::Const(a), Slot::Const(b)) if a == b => Slot::Const(a),
            _ => Slot::Static,
        }
    }
}

fn canonical_stack(stack: &[Slot]) -> Vec<Slot> {
    let start = stack.len().saturating_sub(TRACKED_STACK);
    let slice = &stack[start..];
    let first = slice
        .iter()
        .position(|s| *s != Slot::Static)
        .unwrap_or(slice.len());
    slice[first..].to_vec()
}

fn join_stacks(a: &[Slot], b: &[Slot]) -> Vec<Slot> {
    let n = a.len().max(b.len()).min(TRACKED_STACK);
    let mut joined = Vec::with_capacity(n);
    for d in (0..n).rev() {
        let sa = a.len().checked_sub(1 + d).map_or(Slot::Static, |i| a[i]);
        let sb = b.len().checked_sub(1 + d).map_or(Slot::Static, |i| b[i]);
        joined.push(sa.join(sb));
    }
    canonical_stack(&joined)
}

fn reach_from(code: &[u8], end: usize, seeds: &[usize]) -> (Vec<usize>, bool) {
    let end = end.min(code.len());
    let all_jds = jumpdests(code, end);
    let lands: std::collections::BTreeSet<usize> = all_jds.iter().copied().collect();
    let mut in_stack: BTreeMap<usize, Vec<Slot>> = BTreeMap::new();
    let mut work: Vec<usize> = Vec::new();
    let mut seed_entries: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    for &seed in seeds {
        if seed < end && (seed == 0 || lands.contains(&seed)) {
            seed_entries.insert(seed);
            if in_stack.insert(seed, Vec::new()).is_none() {
                work.push(seed);
            }
        }
    }
    let mut has_dynamic = false;
    let join_into = |target: usize,
                     outgoing: &[Slot],
                     in_stack: &mut BTreeMap<usize, Vec<Slot>>,
                     work: &mut Vec<usize>| {
        if !lands.contains(&target) {
            return;
        }
        let next = canonical_stack(outgoing);
        match in_stack.get(&target) {
            None => {
                in_stack.insert(target, next);
                work.push(target);
            }
            Some(existing) => {
                let merged = join_stacks(existing, &next);
                if merged != *existing {
                    in_stack.insert(target, merged);
                    work.push(target);
                }
            }
        }
    };
    while let Some(start) = work.pop() {
        let mut stack = in_stack[&start].clone();
        let mut pc = start + usize::from(code[start] == op::JUMPDEST);
        while pc < end {
            let o = code[pc];
            let at = pc;
            pc += 1;
            match o {
                op::JUMPDEST => {
                    join_into(at, &stack, &mut in_stack, &mut work);
                    break;
                }
                op::PUSH0 => {
                    if lands.contains(&0) {
                        if let std::collections::btree_map::Entry::Vacant(e) = in_stack.entry(0) {
                            e.insert(Vec::new());
                            work.push(0);
                        }
                    }
                    stack.push(Slot::Const(U256::ZERO));
                }
                op::PUSH1..=op::PUSH32 => {
                    let n = usize::from(o - op::PUSH1) + 1;
                    let pushed = word_at(code, pc) >> (8 * (32 - n as u32));
                    if let Some(to) = pushed.as_usize().filter(|to| lands.contains(to)) {
                        if let std::collections::btree_map::Entry::Vacant(e) = in_stack.entry(to) {
                            e.insert(Vec::new());
                            work.push(to);
                        }
                    }
                    stack.push(Slot::Const(pushed));
                    pc += n;
                }
                op::PC => stack.push(Slot::Const(U256::from(at))),
                op::CODESIZE => stack.push(Slot::Const(U256::from(code.len()))),
                0x80..=0x8f => {
                    let n = usize::from(o - 0x80) + 1;
                    let v = stack
                        .len()
                        .checked_sub(n)
                        .map_or(Slot::Static, |i| stack[i]);
                    stack.push(v);
                }
                0x90..=0x9f => {
                    let n = usize::from(o - 0x90) + 1;
                    if stack.len() <= n {
                        let pad = n + 1 - stack.len();
                        stack.splice(0..0, std::iter::repeat_n(Slot::Static, pad));
                    }
                    let top = stack.len() - 1;
                    stack.swap(top, top - n);
                }
                op::POP => {
                    stack.pop();
                }
                op::JUMP => {
                    match stack.pop().unwrap_or(Slot::Static) {
                        Slot::Computed => has_dynamic = true,
                        Slot::Const(c) => {
                            if let Some(to) = c.as_usize() {
                                join_into(to, &stack, &mut in_stack, &mut work);
                            }
                        }
                        Slot::Static => {}
                    }
                    break;
                }
                op::JUMPI => {
                    let target = stack.pop().unwrap_or(Slot::Static);
                    let _cond = stack.pop();
                    match target {
                        Slot::Computed => {
                            has_dynamic = true;
                            break;
                        }
                        Slot::Const(c) => {
                            if let Some(to) = c.as_usize() {
                                join_into(to, &stack, &mut in_stack, &mut work);
                            }
                        }
                        Slot::Static => {}
                    }
                }
                op::STOP | op::RETURN | op::REVERT | op::INVALID | op::SELFDESTRUCT => break,
                _ => {
                    let Some(info) = op::info(o) else {
                        break;
                    };
                    for _ in 0..info.pops {
                        stack.pop();
                    }
                    for _ in 0..info.pushes {
                        stack.push(Slot::Computed);
                    }
                }
            }
            if has_dynamic {
                break;
            }
        }
        if has_dynamic {
            break;
        }
    }
    if has_dynamic {
        let mut all = seed_entries;
        all.extend(all_jds);
        return (all.into_iter().collect(), true);
    }
    (in_stack.keys().copied().collect(), false)
}

/* Every block code can get to from one place, by where it starts. A jump goes to a
number the code pushed, so each pushed number that is a place to land counts as a way
on, and so does running on into the next block. When any reachable jump target is
computed rather than pushed or handed in on the stack, every valid `JUMPDEST` is kept
so dynamic jumps never trap on a missing target. */
#[must_use]
pub fn reached(code: &[u8], end: usize, from: usize) -> Vec<usize> {
    reach_from(code, end, &[from]).0
}

// The address a helper run on its own is given to go back to. No code is that long.
pub const BACK: u64 = 0xffff_fffe;

/* The same translation for the blocks one helper can reach, to be entered at any of them
with a stack already laid out, and left when the code jumps to `BACK`. The machine's
stack lies wherever `top` says and the program's memory is the file's own, moved up by
`shift`. When any block executes `MSIZE`, the machine tracks the program's own virtual
high-water mark so host memory layout does not leak into `MSIZE`. */
#[must_use]
pub fn machine(
    code: &[u8],
    end: usize,
    prevrandao: bool,
    starts: &[usize],
    shift: u64,
) -> Option<String> {
    let end = end.min(code.len());
    let (expanded, has_dynamic) = reach_from(code, end, starts);
    let effective: Vec<usize> = if has_dynamic {
        let mut set: std::collections::BTreeSet<usize> = starts.iter().copied().collect();
        set.extend(expanded);
        set.into_iter().collect()
    } else {
        let set: std::collections::BTreeSet<usize> = starts.iter().copied().collect();
        set.into_iter().collect()
    };
    let track_size = has_msize(code, end, &effective);
    let mut t = Translation {
        code,
        end,
        prevrandao,
        reads_code: false,
        track_size,
    };
    let blocks: BTreeMap<usize, Vec<String>> = effective
        .iter()
        .map(|s| (*s, t.block(*s, "continue")))
        .collect();
    let starts: Vec<usize> = blocks.keys().copied().collect();
    let body = |start: usize| blocks[&start].clone();
    let named = |text: &str| {
        text.replace("SHIFT", &format!("{shift:#x}"))
            .replace("FAR", FAR)
    };
    let mut out = named(PLACES);
    if t.track_size {
        out.push_str(EXPAND);
    }
    if t.reads_code {
        let words: Vec<usize> = (0..code.len().div_ceil(32)).collect();
        let word = |i: usize| vec![format!("w := {}", word_at(code, 32 * i).to_hex())];
        out.push_str("            function cw(i) -> w {\n");
        out.push_str(&tree("i", &words, &word, ("leave", "leave"), 4));
        out.push_str("            }\n");
        out.push_str(COPY);
    }
    if t.track_size {
        out.push_str("            let msz := 0\n");
    }
    out.push_str(
        "            let sp := top\n            let ip := from\n            for {} 1 {} {\n",
    );
    out.push_str(&format!(
        "                if eq(ip, {BACK:#x}) {{ break }}\n"
    ));
    out.push_str(&tree("ip", &starts, &body, ("continue", "invalid()"), 4));
    out.push_str("                invalid()\n");
    out.push_str("            }\n            left := sp\n");
    Some(out)
}

// `prevrandao` is false for a compiler that only knows the instruction by its old name.
#[must_use]
pub fn translate(code: &[u8], end: usize, prevrandao: bool) -> String {
    let end = end.min(code.len());
    if code.is_empty() || end == 0 {
        return "            stop()\n".to_string();
    }
    let starts = jumpdests(code, end);
    let entry_is_jd = code[0] == op::JUMPDEST;
    let track_size = has_msize(code, end, &starts) || (!entry_is_jd && has_msize(code, end, &[0]));
    let mut t = Translation {
        code,
        end,
        prevrandao,
        reads_code: false,
        track_size,
    };
    let entry_lines = (!entry_is_jd).then(|| t.block(0, "break"));
    let blocks: BTreeMap<usize, Vec<String>> = starts
        .iter()
        .map(|s| (*s, t.block(*s, "continue")))
        .collect();
    let body = |start: usize| blocks[&start].clone();
    let shift = format!("{SHIFT:#x}");
    let named = |text: &str| text.replace("SHIFT", &shift).replace("FAR", FAR);
    let mut out = named(PLACES);
    if t.track_size {
        out.push_str(EXPAND);
    }
    if t.reads_code {
        let words: Vec<usize> = (0..code.len().div_ceil(32)).collect();
        let word = |i: usize| vec![format!("w := {}", word_at(code, 32 * i).to_hex())];
        out.push_str("            function cw(i) -> w {\n");
        out.push_str(&tree("i", &words, &word, ("leave", "leave"), 4));
        out.push_str("            }\n");
        out.push_str(COPY);
    }
    if t.track_size {
        out.push_str("            let msz := 0\n");
    }
    out.push_str("            let sp := 0\n            let ip := 0\n");
    if let Some(lines) = entry_lines {
        out.push_str("            for {} 1 {} {\n");
        for l in lines {
            out.push_str(&format!("                {l}\n"));
        }
        out.push_str("                break\n            }\n");
    }
    if starts.is_empty() {
        out.push_str("            invalid()\n");
    } else {
        out.push_str("            for {} 1 {} {\n");
        out.push_str(&tree("ip", &starts, &body, ("continue", "invalid()"), 4));
        out.push_str("                invalid()\n");
        out.push_str("            }\n");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    // Lands at 0, jumps to 6, where it jumps to whatever it was handed. Nothing goes to 4.
    const CODE: [u8; 11] = [
        0x5b, 0x60, 0x06, 0x56, 0x5b, 0x00, 0x5b, 0x60, 0x01, 0x50, 0x56,
    ];

    #[test]
    fn the_blocks_a_helper_can_get_to_are_those_its_code_names() {
        assert_eq!(reached(&CODE, CODE.len(), 0), vec![0, 6]);
        assert_eq!(reached(&CODE, CODE.len(), 4), vec![4]);
        assert_eq!(reached(&CODE, CODE.len(), 1), Vec::<usize>::new());
    }

    #[test]
    fn a_helper_run_on_its_own_is_left_where_it_goes_back() {
        let run = machine(&CODE, CODE.len(), true, &[0, 6], 0x80).unwrap();
        assert!(run.contains("let sp := top") && run.contains("let ip := from"));
        assert!(run.contains(&format!("if eq(ip, {BACK:#x}) {{ break }}")));
        assert!(run.contains("y := add(x, 0x80)") && run.ends_with("left := sp\n"));
        assert!(!run.contains("let msz := 0"));
    }

    #[test]
    fn machine_tracks_virtual_msize_instead_of_returning_none() {
        // 0: JUMPDEST; MSIZE; PUSH1 1; PUSH1 0; MSTORE8; MSIZE; PUSH1 0x20; MLOAD; POP; MSIZE; STOP
        let sized = [
            0x5b, 0x59, 0x60, 0x01, 0x60, 0x00, 0x53, 0x59, 0x60, 0x20, 0x51, 0x50, 0x59, 0x00,
        ];
        let run = machine(&sized, sized.len(), true, &[0], 0x80).unwrap();
        assert!(run.contains("function mx(s, x, n) -> r"));
        assert!(run.contains("let msz := 0"));
        assert!(run.contains("msz := mx(msz, 0x0, 0x1)"));
        assert!(run.contains("msz := mx(msz, 0x20, 0x20)"));
        assert!(run.contains("mstore(sp, msz)"));
        assert!(!run.contains("msize()"));
        // Verify the generated assembly passes the static Solidity/Yul semantic checker.
        let src = format!(
            "contract C {{\n    function _machine(uint256 from, uint256 top) private returns (uint256 left) {{\n        assembly {{\n{run}        }}\n    }}\n}}\n"
        );
        let faults = crate::sema::faults(&src);
        assert!(faults.is_empty(), "sema faults: {faults:?}\n{src}");
    }

    #[test]
    fn translate_tracks_virtual_msize_and_guards_length_against_far() {
        // PUSH1 0x00; PUSH1 0x00; PUSH1 0x00; CALLDATACOPY; MSIZE; STOP
        let code = [0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x37, 0x59, 0x00];
        let run = translate(&code, code.len(), true);
        assert!(run.contains("function mx(s, x, n) -> r"));
        assert!(run.contains("let msz := 0"));
        assert!(run.contains("msz := mx(msz, 0x0, 0x0)"));
        assert!(run.contains("or(gt(x, 0xffffffff), gt(n, 0xffffffff))"));
        assert!(!run.contains("msize()"));
        // pc 0 is not a JUMPDEST, so `0x0` must not be in the dispatch loop as a valid jump target.
        assert!(!run.contains("if eq(ip, 0x0)"));
        let src = format!(
            "contract C {{\n    function _original() private {{\n        assembly {{\n{run}        }}\n    }}\n}}\n"
        );
        let faults = crate::sema::faults(&src);
        assert!(faults.is_empty(), "sema faults: {faults:?}\n{src}");
    }

    #[test]
    fn computed_jumps_include_all_valid_jumpdests() {
        // 0: JUMPDEST; PUSH1 0x04; PUSH1 0x04; ADD; JUMP; 7: STOP; 8: JUMPDEST; STOP; 10: JUMPDEST; STOP
        let dyn_jump = [
            0x5b, 0x60, 0x04, 0x60, 0x04, 0x01, 0x56, 0x00, 0x5b, 0x00, 0x5b, 0x00,
        ];
        assert_eq!(reached(&dyn_jump, dyn_jump.len(), 0), vec![0, 8, 10]);
        let run = machine(&dyn_jump, dyn_jump.len(), true, &[0], 0).unwrap();
        assert!(run.contains("if eq(ip, 0x8)"));
        assert!(run.contains("if eq(ip, 0xa)"));
    }

    #[test]
    fn cross_block_computed_jump_includes_all_valid_jumpdests() {
        // 0: JUMPDEST; PUSH1 0x05; PUSH1 0x05; ADD; PUSH1 0x09; JUMP;
        // 8: STOP; 9: JUMPDEST; JUMP; 11: JUMPDEST; STOP
        let cross = [
            0x5b, 0x60, 0x05, 0x60, 0x05, 0x01, 0x60, 0x09, 0x56, 0x5b, 0x56, 0x5b, 0x00,
        ];
        assert_eq!(reached(&cross, cross.len(), 0), vec![0, 9, 11]);
    }

    #[test]
    fn helper_arithmetic_return_jump_is_not_treated_as_computed() {
        // 0: JUMPDEST; ADD; SWAP1; JUMP; 4: JUMPDEST; STOP
        let helper = [0x5b, 0x01, 0x90, 0x56, 0x5b, 0x00];
        assert_eq!(reached(&helper, helper.len(), 0), vec![0]);
    }

    #[test]
    fn pc_zero_without_jumpdest_is_traversed_from_byte_zero() {
        // 0: PUSH1 0x05; JUMP; 3: STOP; 4: STOP; 5: JUMPDEST; STOP
        let code = [0x60, 0x05, 0x56, 0x00, 0x00, 0x5b, 0x00];
        assert_eq!(reached(&code, code.len(), 0), vec![0, 5]);
    }
}
