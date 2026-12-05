use crate::syntax::{
    self, Expr, ExprKind, File, Function, FunctionKind, Member, Param, Place, Span, Stmt, StmtKind,
    TypeName, Visibility,
};
use std::collections::HashMap;

/* A compiler keeps every argument, result and local of a function on the machine's
stack, where an instruction reaches sixteen deep. It refuses a function that needs to
reach further, and no rule of the language says which those are: it depends on the order
the compiler works values out in. That order is followed here as solc does it without
its optimizer. The limits it has for what it encodes and decodes were measured, and where
its order is not known the count here is the larger one, so a function passed here is
within reach. */
const REACH: usize = 16;
const DECODED: usize = 11;
const ENCODED: usize = 12;

#[derive(Clone, Copy, Debug)]
struct Slot {
    at: usize,
    size: usize,
}

struct Frame<'a> {
    source: &'a str,
    returned: &'a HashMap<&'a str, usize>,
    // What a function of another contract answers with, which is decoded where it is called.
    answered: &'a HashMap<&'a str, usize>,
    scopes: Vec<HashMap<&'a str, Slot>>,
    height: usize,
    results_at: Option<usize>,
    deep: Option<Span>,
}

fn unsized_type(ty: &TypeName) -> bool {
    match ty {
        TypeName::Elementary(word) => word == "bytes" || word == "string",
        TypeName::Array(_, length) => length.is_none(),
        _ => false,
    }
}

fn slots(param: &Param) -> usize {
    1 + usize::from(param.place == Some(Place::Calldata) && unsized_type(&param.ty))
}

fn total(params: &[Param]) -> usize {
    params.iter().map(slots).sum()
}

impl<'a> Frame<'a> {
    fn declare(&mut self, param: &'a Param) {
        let size = slots(param);
        if let (Some(name), Some(scope)) = (&param.name, self.scopes.last_mut()) {
            let at = self.height;
            scope.insert(name.as_str(), Slot { at, size });
        }
        self.height += size;
    }

    fn slot(&self, name: &str) -> Option<Slot> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .copied()
    }

    fn reached(&mut self, name: &str, above: usize, span: Span) -> usize {
        let Some(slot) = self.slot(name) else {
            return 1;
        };
        if self.height + above - slot.at > REACH {
            self.deep.get_or_insert(span);
        }
        slot.size
    }

    fn listed(&mut self, args: &[Expr], above: usize) -> usize {
        let mut held = 0;
        for arg in args {
            held += self.value(arg, above + held);
        }
        held
    }

    fn encoded(&mut self, args: &[Expr], above: usize, limit: usize, span: Span) {
        let (mut held, mut wide) = (0, 0usize);
        for arg in args {
            let size = self.value(arg, above + held);
            held += size;
            wide += usize::from(size > 1);
        }
        // Each value after the first that has a length beside it takes room of its own.
        if held + wide.saturating_sub(1) > limit {
            self.deep.get_or_insert(span);
        }
    }

    fn call(&mut self, callee: &Expr, args: &[Expr], above: usize, span: Span) -> usize {
        let (callee, options) = match &callee.kind {
            ExprKind::Options(inner, options) => (&**inner, options.as_slice()),
            _ => (callee, &[][..]),
        };
        match &callee.kind {
            ExprKind::Member(base, name) => {
                let magic = matches!(&base.kind, ExprKind::Name(n) if n == "abi");
                if magic && name == "decode" {
                    let held = args.first().map_or(0, |data| self.value(data, above));
                    return held.max(args.len());
                }
                if magic {
                    // A selector or a signature given first is no part of what is encoded.
                    let selected = name != "encode" && name != "encodePacked";
                    let limit = ENCODED + usize::from(selected);
                    self.encoded(args, above, limit, span);
                    return 1;
                }
                // The account called lies under the arguments, and under the function
                // asked of it where the call is not a bare one.
                let bare = ["call", "delegatecall", "staticcall", "push", "pop"];
                let mut held =
                    self.value(base, above) + usize::from(!bare.contains(&name.as_str()));
                for (_, option) in options {
                    held += self.value(option, above + held);
                }
                self.encoded(args, above + held, ENCODED, span);
                if self
                    .answered
                    .get(name.as_str())
                    .is_some_and(|slots| *slots > DECODED)
                {
                    self.deep.get_or_insert(span);
                }
                2
            }
            ExprKind::Name(name) => {
                if let Some(returned) = self.returned.get(name.as_str()) {
                    self.listed(args, above + 1);
                    return *returned;
                }
                /* How a function of the language lays out its arguments was measured for
                each. One that is not listed is taken to make room for what it builds and
                to hold every argument under all the others, as a struct does. */
                let others = args.len().saturating_sub(1);
                let held = match name.as_str() {
                    "require" | "assert" | "revert" | "keccak256" => self.listed(args, above),
                    "blockhash" | "blobhash" | "gasleft" | "selfdestruct" => {
                        self.listed(args, above)
                    }
                    "sha256" | "ripemd160" | "ecrecover" => self.listed(args, above + 1),
                    "addmod" | "mulmod" => {
                        for (i, arg) in args.iter().rev().enumerate() {
                            self.value(arg, above + i);
                        }
                        args.len()
                    }
                    _ => {
                        for arg in args {
                            self.value(arg, above + 1 + others);
                        }
                        args.len()
                    }
                };
                held.min(1)
            }
            _ => {
                let mut held = 0;
                for arg in args {
                    held += self.value(arg, above + held);
                }
                held.max(1)
            }
        }
    }

    // A place that is written is worked out after the value written to it.
    fn target(&mut self, target: &Expr, above: usize) {
        match &target.kind {
            ExprKind::Name(name) => {
                self.reached(name, above, target.span);
            }
            // The values of a list stay on the stack until each is in its place, under
            // the slot and offset of every place that is no local.
            ExprKind::Tuple(parts) => {
                let local = |part: &&Expr| matches!(&part.kind, ExprKind::Name(name) if self.slot(name).is_some());
                let stored = parts.iter().flatten().filter(|p| !local(p)).count();
                for part in parts.iter().flatten() {
                    self.target(part, above + parts.len() + 2 * stored);
                }
            }
            ExprKind::Index(base, index) => {
                let held = self.value(base, above);
                if let Some(index) = index {
                    self.value(index, above + held + 1);
                }
            }
            _ => {
                self.value(target, above);
            }
        }
    }

    fn value(&mut self, e: &Expr, above: usize) -> usize {
        match &e.kind {
            ExprKind::Number { .. } | ExprKind::Text { .. } | ExprKind::Bool(_) => 1,
            ExprKind::Type(_) | ExprKind::New(_) | ExprKind::TypeOf(_) => 1,
            ExprKind::Name(name) => self.reached(name, above, e.span),
            ExprKind::Member(base, _) => self.value(base, above).max(1),
            ExprKind::Index(base, index) => {
                let held = self.value(base, above);
                if let Some(index) = index {
                    self.value(index, above + held + 1);
                }
                1
            }
            ExprKind::Slice { base, from, to } => {
                let held = self.value(base, above);
                for bound in [from, to].into_iter().flatten() {
                    self.value(bound, above + held + 2);
                }
                2
            }
            ExprKind::Call { callee, args, .. } => self.call(callee, args, above, e.span),
            ExprKind::Options(inner, _) => self.value(inner, above),
            ExprKind::Unary { op, operand, .. } => {
                // A step by one reads the place, keeps what it held and writes it back.
                match *op {
                    "delete" => self.target(operand, above),
                    "++" | "--" => self.target(operand, above + 1),
                    _ => {
                        self.value(operand, above);
                    }
                }
                1
            }
            ExprKind::Binary { op, left, right } => {
                // The first value of `&&` and `||` is tested and gone before the second.
                if *op == "&&" || *op == "||" {
                    self.value(left, above);
                    self.value(right, above);
                } else {
                    let held = self.value(right, above);
                    self.value(left, above + held);
                }
                1
            }
            ExprKind::Assign { op, left, right } => {
                let held = self.value(right, above);
                let extra = match &left.kind {
                    ExprKind::Name(_) => usize::from(*op != "="),
                    ExprKind::Tuple(_) => 0,
                    _ => held,
                };
                self.target(left, above + extra);
                held
            }
            ExprKind::Conditional { test, yes, no } => {
                self.value(test, above);
                self.value(yes, above).max(self.value(no, above))
            }
            ExprKind::Tuple(parts) => {
                let mut held = 0;
                for part in parts.iter().flatten() {
                    held += self.value(part, above + held);
                }
                held
            }
        }
    }

    fn block(&mut self, body: &'a [Stmt]) {
        let before = self.height;
        self.scopes.push(HashMap::new());
        for statement in body {
            self.statement(statement);
        }
        self.scopes.pop();
        self.height = before;
    }

    fn nested(&mut self, statement: &'a Stmt) {
        self.block(std::slice::from_ref(statement));
    }

    fn assembly(&mut self, span: Span) {
        let text = self.source.get(span.from..span.to).unwrap_or_default();
        let words: Vec<&str> = syntax::assembly_words(text)
            .into_iter()
            .map(|(_, w)| w)
            .collect();
        let Some(open) = words.iter().position(|w| *w == "{") else {
            return;
        };
        let mut yul = Yul {
            words: &words,
            at: open,
            span,
        };
        yul.block(self, 0);
    }

    fn statement(&mut self, statement: &'a Stmt) {
        match &statement.kind {
            StmtKind::Block { body, .. } => self.block(body),
            StmtKind::Declare { vars, init } => {
                // The compiler makes room for a variable before it works out its value.
                for var in vars.iter().flatten() {
                    self.declare(var);
                }
                if let Some(init) = init {
                    self.value(init, 0);
                }
            }
            StmtKind::Expr(e) => {
                self.value(e, 0);
            }
            StmtKind::If {
                test,
                then,
                otherwise,
            } => {
                self.value(test, 0);
                self.nested(then);
                if let Some(otherwise) = otherwise {
                    self.nested(otherwise);
                }
            }
            StmtKind::While { test, body } | StmtKind::DoWhile { body, test } => {
                self.value(test, 0);
                self.nested(body);
            }
            StmtKind::For {
                init,
                test,
                step,
                body,
            } => {
                let before = self.height;
                self.scopes.push(HashMap::new());
                if let Some(init) = init {
                    self.statement(init);
                }
                for part in [test, step].into_iter().flatten() {
                    self.value(part, 0);
                }
                self.nested(body);
                self.scopes.pop();
                self.height = before;
            }
            StmtKind::Return(value) => {
                let Some(value) = value else {
                    return;
                };
                self.value(value, 0);
                // What is given back is moved down into the results, which lie under
                // every local.
                if self.results_at.is_some_and(|at| self.height - at > REACH) {
                    self.deep.get_or_insert(statement.span);
                }
            }
            StmtKind::Emit(raised) | StmtKind::Revert(raised) => {
                let ExprKind::Call { args, .. } = &raised.kind else {
                    return;
                };
                // An event keeps its name under what it carries.
                let under = usize::from(matches!(statement.kind, StmtKind::Emit(_)));
                self.encoded(args, under, ENCODED, statement.span);
            }
            StmtKind::Assembly => self.assembly(statement.span),
            StmtKind::Break | StmtKind::Continue | StmtKind::Placeholder => {}
        }
    }
}

/* Assembly keeps the values it names for itself above everything the function holds,
and works the arguments of a call out from the last to the first. A local of the function
named in it lies under both. */
struct Yul<'w> {
    words: &'w [&'w str],
    at: usize,
    span: Span,
}

impl Yul<'_> {
    fn word(&self) -> &str {
        self.words.get(self.at).copied().unwrap_or("}")
    }

    fn next(&self) -> &str {
        self.words.get(self.at + 1).copied().unwrap_or("}")
    }

    fn skip_block(&mut self) {
        let mut depth = 0usize;
        while self.at < self.words.len() {
            match self.word() {
                "{" => depth += 1,
                "}" => depth -= 1,
                _ => {}
            }
            self.at += 1;
            if depth == 0 {
                return;
            }
        }
    }

    fn arguments(&self) -> usize {
        let (mut depth, mut commas, mut any) = (0usize, 0, false);
        for word in &self.words[self.at.min(self.words.len())..] {
            match *word {
                "(" => depth += 1,
                ")" if depth == 1 => return commas + usize::from(any),
                ")" => depth -= 1,
                "," if depth == 1 => commas += 1,
                _ => {}
            }
            any |= depth >= 1 && *word != "(";
        }
        commas + usize::from(any)
    }

    fn value(&mut self, frame: &mut Frame<'_>, above: usize) {
        let word = self.word().to_string();
        if matches!(word.as_str(), "," | ")" | "{" | "}") {
            return;
        }
        self.at += 1;
        if self.word() != "(" {
            let name = word.split('.').next().unwrap_or(&word);
            frame.reached(name, above, self.span);
            return;
        }
        let count = self.arguments();
        self.at += 1;
        for i in 0..count {
            self.value(frame, above + count - 1 - i);
            if self.word() == "," {
                self.at += 1;
            }
        }
        self.at += usize::from(self.word() == ")");
    }

    fn names(&mut self) -> Vec<String> {
        let mut found = Vec::new();
        while !matches!(self.word(), ":=" | "{" | "}") {
            if self.word() != "," {
                found.push(self.word().to_string());
            }
            self.at += 1;
            if !matches!(self.word(), "," | ":=") {
                break;
            }
        }
        found
    }

    fn statement(&mut self, frame: &mut Frame<'_>, held: &mut usize) {
        match self.word() {
            "{" => self.block(frame, *held),
            "let" => {
                self.at += 1;
                let named = self.names();
                if self.word() == ":=" {
                    self.at += 1;
                    self.value(frame, *held);
                }
                *held += named.len();
            }
            "function" => {
                while !matches!(self.word(), "{" | "}") {
                    self.at += 1;
                }
                self.skip_block();
            }
            "if" => {
                self.at += 1;
                self.value(frame, *held);
                self.block(frame, *held);
            }
            "switch" => {
                self.at += 1;
                self.value(frame, *held);
                while matches!(self.word(), "case" | "default") {
                    while self.word() != "{" && self.at < self.words.len() {
                        self.at += 1;
                    }
                    self.block(frame, *held + 1);
                }
            }
            "for" => {
                self.at += 1;
                let mut within = *held;
                self.statements(frame, &mut within);
                self.value(frame, within);
                self.block(frame, within);
                self.block(frame, within);
            }
            "break" | "continue" | "leave" => self.at += 1,
            _ if matches!(self.next(), ":=" | ",") => {
                let targets = self.names();
                self.at += usize::from(self.word() == ":=");
                self.value(frame, *held);
                for target in &targets {
                    let name = target.split('.').next().unwrap_or(target);
                    frame.reached(name, *held + targets.len() - 1, self.span);
                }
            }
            _ => {
                let before = self.at;
                self.value(frame, *held);
                self.at += usize::from(self.at == before);
            }
        }
    }

    fn statements(&mut self, frame: &mut Frame<'_>, held: &mut usize) {
        self.at += usize::from(self.word() == "{");
        while self.word() != "}" && self.at < self.words.len() {
            self.statement(frame, held);
        }
        self.at += 1;
    }

    fn block(&mut self, frame: &mut Frame<'_>, above: usize) {
        let mut held = above;
        self.statements(frame, &mut held);
    }
}

fn functions(file: &File) -> impl Iterator<Item = &Function> {
    let members = file.units.iter().flat_map(|unit| &unit.members);
    members.filter_map(|member| match member {
        Member::Function(f) => Some(f),
        _ => None,
    })
}

#[must_use]
pub fn too_deep(file: &File, source: &str) -> Vec<Span> {
    let mut returned: HashMap<&str, usize> = HashMap::new();
    let mut wrapped: HashMap<&str, usize> = HashMap::new();
    let mut answered: HashMap<&str, usize> = HashMap::new();
    for f in functions(file) {
        match f.kind {
            FunctionKind::Function if f.body.is_none() => {
                let most = answered.entry(f.name.as_str()).or_default();
                *most = (*most).max(total(&f.returns));
            }
            FunctionKind::Function => {
                let most = returned.entry(f.name.as_str()).or_default();
                *most = (*most).max(total(&f.returns));
            }
            // A modifier is built into each function it guards, around its body.
            FunctionKind::Modifier => {
                let held = total(&f.params) + f.body.as_deref().map_or(0, declared);
                wrapped.insert(f.name.as_str(), held);
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    let own_code = |f: &&Function| f.name == "_original" || f.name == "_machine";
    for f in functions(file).filter(|f| f.body.is_some() && !own_code(f)) {
        let outward = matches!(
            f.visibility,
            Some(Visibility::External | Visibility::Public)
        );
        let decoded = !outward || total(&f.params) <= DECODED;
        let encoded = !outward || total(&f.returns) <= ENCODED;
        if !decoded || !encoded || total(&f.params) + total(&f.returns) > REACH {
            found.push(f.head);
            continue;
        }
        let Some(body) = &f.body else {
            continue;
        };
        let mut frame = Frame {
            source,
            returned: &returned,
            answered: &answered,
            scopes: vec![HashMap::new()],
            height: 0,
            results_at: (!f.returns.is_empty()).then(|| total(&f.params)),
            deep: None,
        };
        for param in f.params.iter().chain(&f.returns) {
            frame.declare(param);
        }
        let around = f
            .modifiers
            .iter()
            .filter_map(|m| wrapped.get(m.name.as_str()));
        frame.height += around.sum::<usize>();
        frame.block(body);
        found.extend(frame.deep);
    }
    found
}

fn declared(body: &[Stmt]) -> usize {
    let mut count = 0;
    for statement in body {
        count += match &statement.kind {
            StmtKind::Declare { vars, .. } => total_of(vars),
            StmtKind::Block { body, .. } => declared(body),
            StmtKind::If {
                then, otherwise, ..
            } => {
                let other = otherwise
                    .as_deref()
                    .map_or(0, |o| declared(std::slice::from_ref(o)));
                declared(std::slice::from_ref(then)) + other
            }
            StmtKind::While { body, .. } | StmtKind::DoWhile { body, .. } => {
                declared(std::slice::from_ref(body))
            }
            StmtKind::For { init, body, .. } => {
                let first = init
                    .as_deref()
                    .map_or(0, |i| declared(std::slice::from_ref(i)));
                first + declared(std::slice::from_ref(body))
            }
            _ => 0,
        };
    }
    count
}

fn total_of(vars: &[Option<Param>]) -> usize {
    vars.iter().flatten().map(slots).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn deep(members: &str) -> bool {
        let source =
            format!("pragma solidity 0.8.26;\ncontract C {{\n    uint256 s;\n{members}\n}}\n");
        !too_deep(&syntax::parse(&source), &source).is_empty()
    }

    fn with_locals(count: usize, statement: &str) -> bool {
        let locals: Vec<String> = (0..count).map(|i| format!("uint256 l{i};")).collect();
        let body = locals.join(" ");
        deep(&format!(
            "    function f(address t) external {{ {body} {statement} }}"
        ))
    }

    // The most locals each statement can stand under, as solc 0.8 was found to take them.
    #[test]
    fn a_local_is_reached_as_far_as_the_compiler_reaches_it() {
        let measured = [
            ("s = l0;", 16),
            ("l0 = s;", 16),
            ("s = l0 + 1;", 15),
            ("s = 1 + l0;", 16),
            ("s = (l0 + s) * (s + 2);", 14),
            ("s = s > 2 && l0 > 1 ? 1 : 2;", 15),
            ("uint256 z = l0 + s; s = z;", 14),
            ("s = uint256(keccak256(abi.encode(s, l0)));", 15),
            ("s = addmod(l0, s, s);", 14),
            ("s = uint256(uint160(t));", 15),
            ("(bool ok, ) = t.call{value: l0}(\"\"); require(ok);", 14),
            ("assembly { sstore(add(l0, 1), 2) }", 14),
            (
                "assembly { let x := 1 let y := 2 sstore(add(x, y), l0) }",
                14,
            ),
            (
                "assembly { switch s.slot case 0 { sstore(0, l0) } default { sstore(1, 2) } }",
                15,
            ),
        ];
        for (statement, most) in measured {
            assert!(!with_locals(most, statement), "{statement} with {most}");
            assert!(
                with_locals(most + 1, statement),
                "{statement} with {}",
                most + 1
            );
        }
    }

    #[test]
    fn a_call_is_counted_with_what_lies_under_its_arguments() {
        let helpers = "    function g(uint256 a, uint256 b) internal view returns (uint256) { \
                       return a + b + s; }\n";
        let calling = |count: usize, call: &str| {
            let locals: Vec<String> = (0..count).map(|i| format!("uint256 l{i};")).collect();
            let body = locals.join(" ");
            deep(&format!(
                "{helpers}    function f() external {{ {body} s = {call}; }}"
            ))
        };
        assert!(!calling(14, "g(s, l0)") && calling(15, "g(s, l0)"));
        assert!(!calling(15, "g(l0, s)") && calling(16, "g(l0, s)"));
        assert!(!calling(12, "g(g(s, s), g(s, l0))") && calling(13, "g(g(s, s), g(s, l0))"));
    }

    #[test]
    fn a_header_is_held_to_what_can_be_decoded_and_encoded() {
        let taking = |count: usize, more: &str| {
            let params: Vec<String> = (0..count).map(|i| format!("uint256 a{i}")).collect();
            deep(&format!(
                "    function f({}{more}) external {{}}",
                params.join(", ")
            ))
        };
        assert!(!taking(11, "") && taking(12, ""));
        assert!(!taking(9, ", bytes calldata c") && taking(10, ", bytes calldata c"));
        let giving = |count: usize| {
            let kinds = vec!["uint256"; count].join(", ");
            let values = vec!["s"; count].join(", ");
            let head = format!("function f() external view returns ({kinds})");
            deep(&format!("    {head} {{ return ({values}); }}"))
        };
        assert!(!giving(12) && giving(13));
        let inside = |count: usize| {
            let params: Vec<String> = (0..count).map(|i| format!("uint256 a{i}")).collect();
            deep(&format!(
                "    function g({}) internal {{}}",
                params.join(", ")
            ))
        };
        assert!(!inside(16) && inside(17));
    }
}
