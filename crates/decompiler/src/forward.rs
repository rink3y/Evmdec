use crate::interp::{Host, Machine, Outcome};
use crate::opcode as op;
use crate::{expr, keccak, U256};

pub trait State {
    fn stored(&mut self, slot: U256) -> Option<U256>;
    fn code(&mut self, account: U256) -> Option<Vec<u8>>;
    fn answer(&mut self, to: U256, input: &[u8]) -> Option<Vec<u8>>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forward {
    pub to: U256,
    pub named_by: Option<U256>,
}

// No function has this selector, so the call falls to whatever the code does with a call
// it does not know.
pub const PROBE: [u8; 4] = [0xfa, 0x11, 0xba, 0xc4];
// An admin is answered by the proxy itself. This account is nobody's admin.
const CALLER: u64 = 0x00ca_11e4_0f00_7e57;
const STEPS: usize = 200_000;
// shortcut: a proxy that picks its target by selector gives none for the probe, try the
// selectors of its targets when one is met.
const ASKED: usize = 48;

/* Where a call the code does not know is handed on, found by making that call on the
state the chain holds. A rule for each kind of proxy knows the kinds it was written for.
The code itself knows where it sends a call, wherever it keeps or asks for the address. */
pub fn target(code: &[u8], address: U256, chain: u64, state: &mut dyn State) -> Option<Forward> {
    if !delegates(code) {
        return None;
    }
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    let mut host = Host::controlled(address, U256::from_u64(CALLER), PROBE.to_vec(), U256::ZERO);
    host.intercept_calls = true;
    host.chainid = U256::from_u64(chain);
    host.timestamp = U256::from_u64(now.map_or(0, |d| d.as_secs()));
    let targets = crate::check::jump_targets(code);
    let goes = |t: U256| t.as_usize().filter(|t| targets.get(*t) == Some(&true));
    let mut m = Machine::new(code, &host);
    let mut asked = 0;
    let mut named_by = None;
    for _ in 0..STEPS {
        let at = m.pc;
        let top = m.stack.last().copied();
        match (*code.get(at)?, top) {
            (op::SLOAD, Some(slot)) if !m.storage.contains_key(&slot) => {
                asked += 1;
                m.storage.insert(slot, state.stored(slot)?);
            }
            (op::EXTCODESIZE | op::EXTCODEHASH, Some(account)) if account != address => {
                asked += 1;
                let held = state.code(account & expr::mask_bits(160))?;
                let said = match (code[at], held.is_empty()) {
                    (op::EXTCODESIZE, _) => U256::from(held.len()),
                    (_, true) => U256::ZERO,
                    (_, false) => U256::from_be_bytes(&keccak::keccak256(&held)),
                };
                *m.stack.last_mut()? = said;
                m.pc += 1;
                continue;
            }
            _ => {}
        }
        if asked > ASKED {
            return None;
        }
        match m.step().ok()? {
            None => {}
            Some(Outcome::Jump(t)) => m.pc = goes(t)?,
            Some(Outcome::JumpI(_, c)) if c.is_zero() => m.pc += 1,
            Some(Outcome::JumpI(t, _)) => m.pc = goes(t)?,
            Some(Outcome::Call(i)) => {
                let call = m.calls[i].clone();
                let to = call.addr & expr::mask_bits(160);
                if call.kind == op::DELEGATECALL {
                    let handed_on = call.input.starts_with(&PROBE) && !to.is_zero();
                    return handed_on.then_some(Forward { to, named_by });
                }
                let said = match crate::interp::built_in(to) {
                    // The identity contract is how old code copies memory.
                    true if to == U256::from_u64(4) => Some(call.input),
                    true => return None,
                    false => {
                        asked += 1;
                        state.answer(to, &call.input)
                    }
                };
                if said.as_ref().is_some_and(|data| data.len() >= 32) {
                    named_by = Some(to);
                }
                let (ok, data) = (said.is_some(), said.unwrap_or_default());
                m.resume_after_call(i, ok, data).ok()?;
                m.pc += 1;
            }
            Some(_) => return None,
        }
    }
    None
}

// Code with no such instruction hands nothing on, and is not worth a question to a node.
fn delegates(code: &[u8]) -> bool {
    let mut at = 0;
    while at < code.len() {
        if code[at] == op::DELEGATECALL {
            return true;
        }
        at += 1 + match op::is_push(code[at]) {
            true => usize::from(code[at] - op::PUSH0),
            false => 0,
        };
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Chain {
        stored: Vec<(U256, U256)>,
        answers: Vec<(U256, Vec<u8>)>,
    }

    impl State for Chain {
        fn stored(&mut self, slot: U256) -> Option<U256> {
            let found = self.stored.iter().find(|(k, _)| *k == slot);
            Some(found.map_or(U256::ZERO, |(_, v)| *v))
        }

        fn code(&mut self, _: U256) -> Option<Vec<u8>> {
            Some(vec![0])
        }

        fn answer(&mut self, to: U256, _: &[u8]) -> Option<Vec<u8>> {
            let found = self.answers.iter().find(|(k, _)| *k == to);
            found.map(|(_, v)| v.clone())
        }
    }

    fn word(n: u64) -> Vec<u8> {
        U256::from_u64(n).to_be_bytes().to_vec()
    }

    #[test]
    fn a_target_another_contract_names_is_found_by_asking_it() {
        /* The beacon is read from slot 7 and asked with no input. The word it answers is
        the account the whole calldata is handed to. */
        let code = [
            0x60, 0x20, 0x5f, 0x5f, 0x5f, 0x60, 0x07, 0x54, 0x5a, 0xfa, 0x50, 0x36, 0x5f, 0x60,
            0x20, 0x37, 0x5f, 0x5f, 0x36, 0x60, 0x20, 0x5f, 0x51, 0x5a, 0xf4, 0x00,
        ];
        let beacon = U256::from_u64(0xbeac);
        let mut chain = Chain {
            stored: vec![(U256::from_u64(7), beacon)],
            answers: vec![(beacon, word(0x1234))],
        };
        let found = target(&code, U256::from_u64(0xaaaa), 1, &mut chain);
        let wanted = Forward {
            to: U256::from_u64(0x1234),
            named_by: Some(beacon),
        };
        assert_eq!(found, Some(wanted));
    }

    #[test]
    fn a_library_call_is_not_where_the_calldata_goes() {
        let code = [0x5f, 0x5f, 0x5f, 0x5f, 0x61, 0x12, 0x34, 0x5a, 0xf4, 0x00];
        let mut chain = Chain {
            stored: Vec::new(),
            answers: Vec::new(),
        };
        assert_eq!(target(&code, U256::from_u64(0xaaaa), 1, &mut chain), None);
    }
}
