use crate::sigdb;
use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock, PoisonError};

/* A name is the text whose hash the code holds, and the program carries no list of them.
They come from the index installed beside it. Where none is installed, the program asks a
public service for the names one piece of code needs, and keeps the answers for as long
as it runs. */
#[derive(Default)]
struct Learned {
    functions: HashMap<u32, String>,
    events: HashMap<[u8; 32], String>,
    // The failures a text was printed with, by name and number of values, so that the
    // file that fails with one can declare it.
    failures: HashMap<(String, usize), String>,
}

// shortcut: what was learned is dropped whole past this many names, keep the newest
// instead if a long-running server ever fills it
const MAX_LEARNED: usize = 100_000;

fn learned() -> std::sync::MutexGuard<'static, Learned> {
    static LEARNED: OnceLock<Mutex<Learned>> = OnceLock::new();
    let kept = LEARNED.get_or_init(Mutex::default);
    kept.lock().unwrap_or_else(PoisonError::into_inner)
}

// The two failures the language itself defines.
const SEL_ERROR: u32 = 0x08c3_79a0;
const SEL_PANIC: u32 = 0x4e48_7b71;

fn named(selector: u32) -> Vec<String> {
    match sigdb::global() {
        Some(db) => db.selector(selector),
        None => Vec::from_iter(learned().functions.get(&selector).cloned()),
    }
}

pub fn function(selector: u32) -> Option<Cow<'static, str>> {
    named(selector).into_iter().next().map(Cow::Owned)
}

pub fn event(topic: &[u8; 32]) -> Option<Cow<'static, str>> {
    let found = match sigdb::global() {
        Some(db) => db.topic(topic),
        None => learned().events.get(topic).cloned(),
    };
    found.map(Cow::Owned)
}

/* A failure and a function are told apart by nothing but their names: both are four
bytes of a hash. An author starts the name of a failure with a capital, so of the names
a selector has, the first written that way is taken. */
pub fn error(selector: u32) -> Option<Cow<'static, str>> {
    match selector {
        SEL_ERROR => return Some(Cow::Borrowed("Error(string)")),
        SEL_PANIC => return Some(Cow::Borrowed("Panic(uint256)")),
        _ => {}
    }
    let capital = |name: &String| name.starts_with(|c: char| c.is_ascii_uppercase());
    named(selector).into_iter().find(capital).map(Cow::Owned)
}

pub fn failure_printed(signature: &str) {
    let key = (name_of(signature).to_string(), params_of(signature).len());
    let mut kept = learned();
    if kept.failures.len() >= MAX_LEARNED {
        kept.failures.clear();
    }
    kept.failures.insert(key, signature.to_string());
}

pub fn error_named(name: &str, values: usize) -> Option<String> {
    learned().failures.get(&(name.to_string(), values)).cloned()
}

// A lookup service is not trusted. Its names end up in the output and the report.
#[cfg(feature = "rpc")]
fn answers(sig: &str, hash: &[u8]) -> bool {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_$(),[]".contains(c);
    sig.chars().all(plain) && crate::keccak::keccak256(sig.as_bytes()).starts_with(hash)
}

// A large input can have thousands of unknown selectors. Asking for each would turn one
// request to this program into thousands to a service that owes it nothing.
#[cfg(feature = "rpc")]
const MAX_LOOKED_UP: usize = 200;
#[cfg(feature = "rpc")]
const MAX_ASKED_SINGLY: usize = 24;
#[cfg(feature = "rpc")]
const MAX_ANSWER: u64 = 1 << 20;

#[cfg(feature = "rpc")]
fn answer(agent: &ureq::Agent, url: &str) -> Option<serde_json::Value> {
    use std::io::Read;
    let body = agent.get(url).call().ok()?.into_reader().take(MAX_ANSWER);
    serde_json::from_reader(body).ok()
}

/* The names of these selectors and topics, asked of a public service. Only a program
with no index installed asks, as the index holds what the service does. The answers are
kept, and the number of new ones is given back. */
#[cfg(feature = "rpc")]
pub fn learn(selectors: &[u32], topics: &[[u8; 32]]) -> usize {
    if sigdb::global().is_some() {
        return 0;
    }
    let (selectors, topics): (Vec<u32>, Vec<[u8; 32]>) = {
        let kept = learned();
        let new = selectors.iter().filter(|s| !kept.functions.contains_key(s));
        let fresh = topics.iter().filter(|t| !kept.events.contains_key(*t));
        let mut selectors: Vec<u32> = new.copied().collect();
        selectors.sort_unstable();
        selectors.dedup();
        selectors.truncate(MAX_LOOKED_UP);
        (selectors, fresh.copied().take(MAX_LOOKED_UP).collect())
    };
    let agent = ureq::AgentBuilder::new()
        .timeout(std::time::Duration::from_secs(10))
        .build();
    let hex = |bytes: &[u8]| -> String {
        let digits: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        format!("0x{digits}")
    };
    let mut functions: HashMap<u32, String> = HashMap::new();
    let mut events: HashMap<[u8; 32], String> = HashMap::new();
    let asked = selectors.chunks(50).map(|c| (c, &[][..]));
    let asked = asked.chain(topics.chunks(20).map(|c| (&[][..], c)));
    for (some, logged) in asked {
        let by_selector: Vec<String> = some.iter().map(|s| hex(&s.to_be_bytes())).collect();
        let by_topic: Vec<String> = logged.iter().map(|t| hex(t)).collect();
        // The service refuses a kind that is named with nothing after it.
        let mut asked: Vec<String> = Vec::new();
        for (kind, hashes) in [("function", &by_selector), ("event", &by_topic)] {
            if !hashes.is_empty() {
                asked.push(format!("{kind}={}", hashes.join(",")));
            }
        }
        let url = format!(
            "https://api.4byte.sourcify.dev/signature-database/v1/lookup?{}&filter=true",
            asked.join("&")
        );
        // A service that fails once is left alone for the rest of this request.
        let Some(v) = answer(&agent, &url) else { break };
        let first = |kind: &str, key: &str, hash: &[u8]| -> Option<String> {
            let names = v.pointer(&format!("/result/{kind}/{key}"))?.as_array()?;
            let texts = names.iter().filter_map(|e| e.get("name")?.as_str());
            let mut fitting: Vec<&str> = texts.filter(|t| answers(t, hash)).collect();
            // Shortest first, as the index gives them.
            fitting.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
            fitting.first().map(|t| t.to_string())
        };
        for (s, key) in some.iter().zip(&by_selector) {
            functions.extend(first("function", key, &s.to_be_bytes()).map(|name| (*s, name)));
        }
        for (t, key) in logged.iter().zip(&by_topic) {
            events.extend(first("event", key, t).map(|name| (*t, name)));
        }
    }
    let missing = selectors.iter().filter(|s| !functions.contains_key(s));
    let missing: Vec<u32> = missing.copied().take(MAX_ASKED_SINGLY).collect();
    for sel in missing {
        let url = format!("https://www.4byte.directory/api/v1/signatures/?hex_signature={sel:#010x}&ordering=created_at");
        let Some(v) = answer(&agent, &url) else { break };
        let text = v.pointer("/results/0/text_signature");
        if let Some(t) = text
            .and_then(|x| x.as_str())
            .filter(|t| answers(t, &sel.to_be_bytes()))
        {
            functions.insert(sel, t.to_string());
        }
    }
    let found = functions.len() + events.len();
    let mut kept = learned();
    if kept.functions.len() + kept.events.len() + found > MAX_LEARNED {
        kept.functions.clear();
        kept.events.clear();
    }
    kept.functions.extend(functions);
    kept.events.extend(events);
    found
}

pub fn name_of(sig: &str) -> &str {
    sig.split('(').next().unwrap_or(sig)
}

pub fn params_of(sig: &str) -> Vec<String> {
    let inner = match (sig.find('('), sig.rfind(')')) {
        (Some(a), Some(b)) if b > a => &sig[a + 1..b],
        _ => return vec![],
    };
    let mut out = Vec::new();
    let mut depth = 0;
    let mut cur = String::new();
    for c in inner.chars() {
        match c {
            '(' => {
                depth += 1;
                cur.push(c);
            }
            ')' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut cur));
            }
            _ => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

#[cfg(all(test, feature = "rpc"))]
mod tests {
    #[test]
    fn nothing_is_asked_online_while_an_index_is_installed() {
        assert!(crate::sigdb::global().is_some(), "a test run has its list");
        assert_eq!(super::learn(&[0x1234_5678], &[[7; 32]]), 0);
        assert_eq!(super::function(0x1234_5678), None);
        assert_eq!(super::error(0x08c3_79a0).as_deref(), Some("Error(string)"));
    }
}
