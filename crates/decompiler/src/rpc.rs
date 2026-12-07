use crate::decompile::DiamondLookup;
use crate::hex;
use crate::u256::U256;
use crate::{expr, forward, keccak};
use serde_json::{json, Value};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct Chain {
    pub name: &'static str,
    pub id: u64,
    pub endpoints: &'static [&'static str],
}

// The last endpoints of a chain are the ones seen to answer for old blocks. They are asked
// last, so a read of the newest block goes where it always went.
pub const CHAINS: &[Chain] = &[
    Chain {
        name: "mainnet",
        id: 1,
        endpoints: &[
            "https://ethereum-rpc.publicnode.com",
            "https://eth.llamarpc.com",
            "https://cloudflare-eth.com",
            "https://rpc.ankr.com/eth",
            "https://eth-mainnet.public.blastapi.io",
            "https://rpc.mevblocker.io",
        ],
    },
    Chain {
        name: "sepolia",
        id: 11155111,
        endpoints: &[
            "https://ethereum-sepolia-rpc.publicnode.com",
            "https://rpc.sepolia.org",
        ],
    },
    Chain {
        name: "arbitrum",
        id: 42161,
        endpoints: &[
            "https://arbitrum-one-rpc.publicnode.com",
            "https://arb1.arbitrum.io/rpc",
            "https://arbitrum-one.public.blastapi.io",
        ],
    },
    Chain {
        name: "optimism",
        id: 10,
        endpoints: &[
            "https://optimism-rpc.publicnode.com",
            "https://mainnet.optimism.io",
        ],
    },
    Chain {
        name: "base",
        id: 8453,
        endpoints: &[
            "https://base-rpc.publicnode.com",
            "https://mainnet.base.org",
            "https://base-mainnet.public.blastapi.io",
        ],
    },
    Chain {
        name: "polygon",
        id: 137,
        endpoints: &[
            "https://polygon-bor-rpc.publicnode.com",
            "https://polygon-rpc.com",
            "https://api.zan.top/polygon-mainnet",
        ],
    },
    Chain {
        name: "bsc",
        id: 56,
        endpoints: &[
            "https://bsc-rpc.publicnode.com",
            "https://bsc-dataseed.binance.org",
            "https://bsc-mainnet.public.blastapi.io",
            "https://api.zan.top/bsc-mainnet",
        ],
    },
    Chain {
        name: "avalanche",
        id: 43114,
        endpoints: &[
            "https://avalanche-c-chain-rpc.publicnode.com",
            "https://api.avax.network/ext/bc/C/rpc",
        ],
    },
    Chain {
        name: "gnosis",
        id: 100,
        endpoints: &[
            "https://gnosis-rpc.publicnode.com",
            "https://rpc.gnosischain.com",
        ],
    },
    Chain {
        name: "fantom",
        id: 250,
        endpoints: &["https://fantom-rpc.publicnode.com", "https://rpc.ftm.tools"],
    },
    Chain {
        name: "linea",
        id: 59144,
        endpoints: &[
            "https://linea-rpc.publicnode.com",
            "https://rpc.linea.build",
        ],
    },
    Chain {
        name: "scroll",
        id: 534352,
        endpoints: &["https://scroll-rpc.publicnode.com", "https://rpc.scroll.io"],
    },
    Chain {
        name: "blast",
        id: 81457,
        endpoints: &["https://blast-rpc.publicnode.com", "https://rpc.blast.io"],
    },
    Chain {
        name: "pulsechain",
        id: 369,
        endpoints: &[
            "https://pulsechain-rpc.publicnode.com",
            "https://rpc.pulsechain.com",
            "https://rpc-pulsechain.g4mm4.io",
        ],
    },
    Chain {
        name: "opbnb",
        id: 204,
        endpoints: &[
            "https://opbnb-rpc.publicnode.com",
            "https://opbnb-mainnet-rpc.bnbchain.org",
        ],
    },
    Chain {
        name: "unichain",
        id: 130,
        endpoints: &[
            "https://unichain-rpc.publicnode.com",
            "https://mainnet.unichain.org",
            "https://unichain.drpc.org",
        ],
    },
    Chain {
        name: "sonic",
        id: 146,
        endpoints: &[
            "https://sonic-rpc.publicnode.com",
            "https://rpc.soniclabs.com",
            "https://sonic.drpc.org",
        ],
    },
    Chain {
        name: "cronos",
        id: 25,
        endpoints: &[
            "https://cronos-evm-rpc.publicnode.com",
            "https://evm.cronos.org",
            "https://cronos.drpc.org",
        ],
    },
    Chain {
        name: "mantle",
        id: 5000,
        endpoints: &[
            "https://mantle-rpc.publicnode.com",
            "https://rpc.mantle.xyz",
            "https://mantle.drpc.org",
        ],
    },
    Chain {
        name: "mode",
        id: 34443,
        endpoints: &["https://mainnet.mode.network", "https://mode.drpc.org"],
    },
    Chain {
        name: "celo",
        id: 42220,
        endpoints: &["https://celo-rpc.publicnode.com", "https://forno.celo.org"],
    },
    Chain {
        name: "sei",
        id: 1329,
        endpoints: &[
            "https://sei-evm-rpc.publicnode.com",
            "https://evm-rpc.sei-apis.com",
        ],
    },
    Chain {
        name: "robinhood",
        id: 4663,
        endpoints: &[
            "https://robinhood-rpc.publicnode.com",
            "https://rpc.mainnet.chain.robinhood.com",
            "https://robinhood.drpc.org",
        ],
    },
    Chain {
        name: "classic",
        id: 61,
        endpoints: &[
            "https://rpc.etcmc.xyz",
            "https://ethereum-classic-mainnet.gateway.tatum.io",
            "https://0xrpc.io/etc",
            "https://rpc.swiftnodes.io/rpc/etc",
            "https://lb.routeme.sh/rpc/evm/61",
            "https://geth-at.etc-network.info",
            "https://etc.rivet.link",
            "https://besu-at.etc-network.info",
            "https://etc.etcdesktop.com",
        ],
    },
    // Tron's nodes speak the same JSON-RPC under their own paths.
    Chain {
        name: "tron",
        id: TRON,
        endpoints: &[
            "https://tron-rpc.publicnode.com/jsonrpc",
            "https://tron-evm-rpc.publicnode.com",
            "https://api.trongrid.io/jsonrpc",
            "https://tron.rpc.sentio.xyz",
            "https://tron-mainnet.gateway.tatum.io/jsonrpc",
            "https://tron.api.pocket.network",
        ],
    },
    Chain {
        name: "tron-nile",
        id: TRON_NILE,
        endpoints: &["https://nile.trongrid.io/jsonrpc"],
    },
    Chain {
        name: "tron-shasta",
        id: TRON_SHASTA,
        endpoints: &["https://api.shasta.trongrid.io/jsonrpc"],
    },
];

const TRON: u64 = 728_126_428;
const TRON_NILE: u64 = 3_448_148_188;
const TRON_SHASTA: u64 = 2_494_104_990;

#[must_use]
pub fn is_tron(chain: &str) -> bool {
    let tron = [TRON, TRON_NILE, TRON_SHASTA];
    chain_by_name(chain).is_some_and(|c| tron.contains(&c.id))
}

/* What a caller asked for, as the program works with it: the address in the forty hex
digits a node takes, and the chain it is on. An address written Tron's way is on Tron
whatever chain was named beside it, since no other chain writes one so. */
#[must_use]
pub fn asked_for(address: &str, chain: &str) -> Option<(String, String)> {
    let t = address.trim();
    if is_address(t) {
        return Some((t.to_string(), chain.to_string()));
    }
    let hex = crate::tron::to_hex(t)?;
    let chain = match is_tron(chain) {
        true => chain,
        false => "tron",
    };
    Some((hex, chain.to_string()))
}

pub fn chain_by_name(name: &str) -> Option<&'static Chain> {
    CHAINS
        .iter()
        .find(|c| c.name.eq_ignore_ascii_case(name) || c.id.to_string() == name)
}

const CALL_TIME: Duration = Duration::from_secs(20);
// One request to this program may make this many calls to remote nodes, in this much
// time. A contract of many parts could otherwise ask for a quarter of a million.
const MAX_CALLS: usize = 4_000;
const TOTAL_TIME: Duration = Duration::from_secs(240);
// An answer is read through this limit. Without it a node that streams without end
// fills the memory. Code is two hex digits a byte, so this leaves room for the largest.
const MAX_ANSWER: u64 = 4 << 20;
pub const MAX_CODE: usize = 1 << 20;

#[derive(Clone, Debug)]
pub struct Client {
    pub endpoints: Vec<String>,
    agent: ureq::Agent,
    started: Instant,
    calls: Cell<usize>,
    // An endpoint that did not answer is not asked again. Each try costs the full wait.
    dead: RefCell<Vec<bool>>,
    chain: String,
    block: Option<u64>,
    // The endpoint that answered the last read at a fixed block. Few serve old blocks,
    // and asking the others first costs a refusal from each on every read.
    first: Cell<usize>,
    kept: Option<Kept>,
    // What the newest block was asked, and what was said. A contract is read a second
    // time once its names are learned, and that reading asks the same things.
    asked: RefCell<HashMap<String, Result<String, String>>>,
}

/* What was read at a fixed block, one file for each account, one line for each answer.
The state at a block never changes, so a second run reads it from here and gets the same
report without asking a node. */
#[derive(Clone, Debug)]
struct Kept {
    dir: PathBuf,
    files: RefCell<HashMap<String, HashMap<String, String>>>,
}

impl Kept {
    fn recall(&self, account: &str, key: &str) -> Option<String> {
        let mut files = self.files.borrow_mut();
        let lines = files.entry(account.to_string()).or_insert_with(|| {
            let text = std::fs::read_to_string(self.dir.join(account)).unwrap_or_default();
            let pairs = text.lines().filter_map(|l| l.split_once('\t'));
            pairs.map(|(k, v)| (k.to_string(), v.to_string())).collect()
        });
        lines.get(key).cloned()
    }

    fn keep(&self, account: &str, key: &str, value: &str) {
        let mut files = self.files.borrow_mut();
        let lines = files.entry(account.to_string()).or_default();
        lines.insert(key.to_string(), value.to_string());
        let file = std::fs::create_dir_all(&self.dir).and_then(|()| {
            let mut options = std::fs::OpenOptions::new();
            options
                .create(true)
                .append(true)
                .open(self.dir.join(account))
        });
        // A cache that cannot be written costs the next run its speed and nothing else.
        if let Ok(mut file) = file {
            let _ = file.write_all(format!("{key}\t{value}\n").as_bytes());
        }
    }
}

fn cache_dir() -> Option<PathBuf> {
    let set = std::env::var_os("EVMDEC_STATE_CACHE").filter(|d| !d.is_empty());
    set.map(PathBuf::from)
}

fn listed(urls: &str) -> Vec<String> {
    let trimmed = urls.split(',').map(|s| s.trim().to_string());
    trimmed.filter(|s| !s.is_empty()).collect()
}

impl Client {
    pub fn new(rpc: Option<&str>, chain: &str) -> Result<Client, String> {
        let known = || {
            chain_by_name(chain).ok_or_else(|| {
                format!(
                    "unknown chain '{}' (known: {})",
                    chain,
                    CHAINS.iter().map(|c| c.name).collect::<Vec<_>>().join(", ")
                )
            })
        };
        let named = rpc.map(listed).filter(|urls| !urls.is_empty());
        let set = std::env::var("EVMDEC_RPC_URL")
            .ok()
            .map(|urls| listed(&urls));
        let set = set.filter(|urls| !urls.is_empty());
        let (endpoints, expected) = match (named, set) {
            // Whoever names a node on the command line knows which chain it serves.
            (Some(urls), _) => (urls, None),
            // A node set for the whole program serves one chain. The chain asked for has
            // to be that one, or the answer would be another chain's contract under the
            // name of the chain asked for.
            (None, Some(urls)) => (urls, Some(known()?)),
            (None, None) => {
                let urls = known()?.endpoints.iter().map(|s| s.to_string());
                (urls.collect(), None)
            }
        };
        let client = Client {
            dead: RefCell::new(vec![false; endpoints.len()]),
            endpoints,
            agent: ureq::AgentBuilder::new().timeout(CALL_TIME).build(),
            started: Instant::now(),
            calls: Cell::new(0),
            chain: chain.to_ascii_lowercase(),
            block: None,
            first: Cell::new(0),
            kept: None,
            asked: RefCell::default(),
        };
        // Which chain these nodes serve was checked by the run that filled the cache.
        let checked = cache_dir().map(|dir| Kept {
            dir: dir.join(&client.chain),
            files: RefCell::default(),
        });
        let nodes = client.endpoints.join(",");
        let known = |kept: &Kept| kept.recall("nodes", &nodes).is_some();
        if let Some(chain) = expected.filter(|_| !checked.as_ref().is_some_and(known)) {
            let served = client.chain_id()?;
            if served != chain.id {
                return Err(format!(
                    "the node this program is set to use serves chain {served}, not {} ({})",
                    chain.name, chain.id
                ));
            }
            if let Some(kept) = &checked {
                kept.keep("nodes", &nodes, &served.to_string());
            }
        }
        Ok(client)
    }

    pub fn at(mut self, block: Option<u64>) -> Result<(Client, u64, u64), String> {
        let chain = self.chain.clone();
        let kept = |number: u64| {
            cache_dir().map(|dir| Kept {
                dir: dir.join(&chain).join(number.to_string()),
                files: RefCell::default(),
            })
        };
        let known = block.and_then(|n| Some((n, kept(n)?.recall("block", "time")?)));
        let number_of = |hex: &str| u64::from_str_radix(hex.trim_start_matches("0x"), 16).ok();
        let (number, time) = match known.and_then(|(n, time)| Some((n, number_of(&time)?))) {
            Some(known) => known,
            None => {
                let tag = block.map_or("latest".to_string(), |n| format!("{n:#x}"));
                let head = self.call("eth_getBlockByNumber", json!([tag, false]))?;
                let field = |name: &str| head.get(name).and_then(Value::as_str).and_then(number_of);
                let found = field("number").zip(field("timestamp"));
                found.ok_or_else(|| format!("no node knows block {tag} of {chain}"))?
            }
        };
        self.block = Some(number);
        self.kept = kept(number);
        if let Some(kept) = &self.kept {
            kept.keep("block", "time", &format!("{time:#x}"));
        }
        Ok((self, number, time))
    }

    fn spend_a_call(&self) -> Result<(), String> {
        if self.calls.get() >= MAX_CALLS {
            return Err(format!(
                "the limit of {MAX_CALLS} calls to remote nodes for one request was reached"
            ));
        }
        self.calls.set(self.calls.get() + 1);
        Ok(())
    }

    /* At a fixed block any node that answers is believed, since a node that is behind
    does not have the block at all. A kept answer counts as a call, so the limit falls at
    the same read whether or not the cache is warm. */
    fn state(
        &self,
        method: &str,
        account: &str,
        key: &str,
        params: impl Fn(&str) -> Value,
        conclusive: impl Fn(&Value) -> bool,
    ) -> Result<String, String> {
        let text = |v: Value| {
            let s = v.as_str().map(str::to_string);
            s.ok_or_else(|| format!("{method}: result is not a string"))
        };
        let account = account.to_ascii_lowercase();
        let Some(block) = self.block else {
            let at = format!("{method} {account} {key}");
            if let Some(known) = self.asked.borrow().get(&at) {
                self.spend_a_call()?;
                return known.clone();
            }
            let read = self.call_where(method, params("latest"), conclusive);
            let read = read.and_then(text);
            self.asked.borrow_mut().insert(at, read.clone());
            return read;
        };
        let kept = self.kept.as_ref();
        if let Some(known) = kept.and_then(|k| k.recall(&account, key)) {
            self.spend_a_call()?;
            return Ok(known);
        }
        let read = text(self.call_where(method, params(&format!("{block:#x}")), |_| true)?)?;
        if let Some(kept) = kept {
            kept.keep(&account, key, &read);
        }
        Ok(read)
    }

    pub fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        self.call_where(method, params, |_| true)
    }

    // A node that is behind or on the wrong network answers no code for an account that exists.
    // Only agreement across endpoints makes an empty answer believable.
    pub fn call_where(
        &self,
        method: &str,
        params: Value,
        conclusive: impl Fn(&Value) -> bool,
    ) -> Result<Value, String> {
        let Some(left) = TOTAL_TIME.checked_sub(self.started.elapsed()) else {
            return Err(format!(
                "calls to remote nodes had taken {} s",
                TOTAL_TIME.as_secs()
            ));
        };
        self.spend_a_call()?;
        let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
        let mut last_err = String::from("no endpoint answers");
        let mut inconclusive: Option<Value> = None;
        let count = self.endpoints.len();
        for index in (0..count).map(|step| (self.first.get() + step) % count) {
            let ep = &self.endpoints[index];
            if self.dead.borrow()[index] {
                continue;
            }
            let resp = self
                .agent
                .post(ep)
                .timeout(left.min(CALL_TIME))
                .set("content-type", "application/json")
                .send_json(body.clone());
            if matches!(resp, Err(ureq::Error::Transport(_))) {
                self.dead.borrow_mut()[index] = true;
            }
            let read = |r: ureq::Response| {
                serde_json::from_reader::<_, Value>(r.into_reader().take(MAX_ANSWER))
            };
            match resp {
                Ok(r) => match read(r) {
                    Ok(v) => {
                        if let Some(err) = v.get("error") {
                            last_err = format!("{}: {}", ep, err);
                            continue;
                        }
                        match v.get("result") {
                            Some(res) if conclusive(res) => {
                                if self.block.is_some() {
                                    self.first.set(index);
                                }
                                return Ok(res.clone());
                            }
                            Some(res) => {
                                inconclusive.get_or_insert_with(|| res.clone());
                            }
                            None => last_err = format!("{}: malformed response", ep),
                        }
                    }
                    Err(e) => last_err = format!("{}: {}", ep, e),
                },
                Err(e) => last_err = format!("{}: {}", ep, e),
            }
        }
        if let Some(v) = inconclusive {
            return Ok(v);
        }
        Err(format!(
            "all RPC endpoints failed; last error: {}",
            last_err
        ))
    }

    pub fn get_code(&self, address: &str) -> Result<Vec<u8>, String> {
        let has_code = |v: &Value| {
            v.as_str()
                .is_some_and(|s| s.trim_start_matches("0x").len() > 1)
        };
        let params = |block: &str| json!([address, block]);
        let s = self.state("eth_getCode", address, "code", params, has_code)?;
        let code = hex::decode(&s)?;
        if code.len() > MAX_CODE {
            return Err(format!(
                "the code at {address} is {} bytes, over the limit of {MAX_CODE}",
                code.len()
            ));
        }
        Ok(code)
    }

    pub fn get_storage(&self, address: &str, slot: &str) -> Result<U256, String> {
        let non_zero = |v: &Value| {
            v.as_str()
                .and_then(U256::from_hex_str)
                .is_some_and(|x| !x.is_zero())
        };
        let params = |block: &str| json!([address, slot, block]);
        let key = format!("slot {slot}");
        let s = self.state("eth_getStorageAt", address, &key, params, non_zero)?;
        U256::from_hex_str(&s).ok_or_else(|| format!("bad storage value {}", s))
    }

    pub fn eth_call(&self, to: &str, data: &str) -> Result<Vec<u8>, String> {
        let params = |block: &str| json!([{"to": to, "data": data}, block]);
        let key = format!("call {data}");
        let s = self.state("eth_call", to, &key, params, |_| true)?;
        hex::decode(&s)
    }

    // Some contracts answer by who asks, so the question carries the account it is asked for.
    pub fn eth_call_from(&self, from: &str, to: &str, data: &str) -> Result<Vec<u8>, String> {
        let params = |block: &str| json!([{"from": from, "to": to, "data": data}, block]);
        let key = format!("call {data} from {from}");
        let s = self.state("eth_call", to, &key, params, |_| true)?;
        hex::decode(&s)
    }

    pub fn chain_id(&self) -> Result<u64, String> {
        let v = self.call("eth_chainId", json!([]))?;
        let s = v.as_str().ok_or("eth_chainId: result is not a string")?;
        u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|e| e.to_string())
    }
}

pub fn is_address(s: &str) -> bool {
    let t = s.trim();
    t.len() == 42 && t.starts_with("0x") && t[2..].chars().all(|c| c.is_ascii_hexdigit())
}

pub fn addr_to_string(a: U256) -> String {
    a.to_hex_padded(20)
}

pub const EIP1967_IMPL: &str = "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc";
pub const EIP1967_BEACON: &str =
    "0xa3f0ad74e5423aebfd80d3ef4346578335a9a72aeaee59ff6cb3582b35133d50";
pub const EIP1967_ADMIN: &str =
    "0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103";
pub const ZEPPELINOS_IMPL: &str =
    "0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3";

#[derive(Clone, Debug, serde::Serialize)]
pub struct ProxyInfo {
    pub kind: String,
    pub implementation: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub admin: Option<String>,
}

// An account with a key can name a contract to run in its place. Its code is then this
// mark and the address, and no instruction at all.
pub fn delegation_target(code: &[u8]) -> Option<String> {
    match code {
        [0xef, 0x01, 0x00, account @ ..] if account.len() == 20 => Some(hex::encode(account)),
        _ => None,
    }
}

pub fn minimal_proxy_target(code: &[u8]) -> Option<String> {
    let pats: [&[u8]; 2] = [
        &[0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73],
        &[
            0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x3d, 0x73,
        ],
    ];
    for p in pats {
        if code.len() >= p.len() + 20 && code.starts_with(p) {
            return Some(hex::encode(&code[p.len()..p.len() + 20]));
        }
    }
    if code.len() < 120 {
        let pushed = crate::opcode::each(code)
            .find(|(i, op)| *op == 0x73 && i + 21 <= code.len() && code[i + 21..].contains(&0xf4));
        return pushed.map(|(i, _)| hex::encode(&code[i + 1..i + 21]));
    }
    None
}

struct Live<'a> {
    client: &'a Client,
    address: &'a str,
}

impl forward::State for Live<'_> {
    fn stored(&mut self, slot: U256) -> Option<U256> {
        let read = self
            .client
            .get_storage(self.address, &slot.to_hex_padded(32));
        read.ok()
    }

    fn code(&mut self, account: U256) -> Option<Vec<u8>> {
        self.client.get_code(&addr_to_string(account)).ok()
    }

    fn answer(&mut self, to: U256, input: &[u8]) -> Option<Vec<u8>> {
        let (to, input) = (addr_to_string(to), hex::encode(input));
        self.client.eth_call_from(self.address, &to, &input).ok()
    }
}

pub fn forwarded(client: &Client, address: &str, code: &[u8]) -> Option<ProxyInfo> {
    let this = U256::from_hex_str(address)?;
    let chain = chain_by_name(&client.chain).map(|c| c.id);
    let chain = chain.or_else(|| client.chain_id().ok())?;
    let found = forward::target(code, this, chain, &mut Live { client, address })?;
    let kind = match found.named_by {
        Some(by) => format!("proxy (implementation named by {})", addr_to_string(by)),
        None => "proxy (implementation its fallback hands calls to)".into(),
    };
    Some(ProxyInfo {
        kind,
        implementation: addr_to_string(found.to),
        admin: None,
    })
}

pub fn resolve_proxy(
    client: &Client,
    address: &str,
    code: &[u8],
    delegatecall_slots: &[U256],
    const_targets: &[U256],
) -> Result<Option<ProxyInfo>, String> {
    if let Some(account) = delegation_target(code) {
        return Ok(Some(ProxyInfo {
            kind: "EIP-7702 delegation".into(),
            implementation: account,
            admin: None,
        }));
    }
    if let Some(t) = minimal_proxy_target(code) {
        return Ok(Some(ProxyInfo {
            kind: "EIP-1167 minimal proxy".into(),
            implementation: t,
            admin: None,
        }));
    }
    let nonzero = |v: U256| -> Option<String> {
        if v.is_zero() {
            None
        } else {
            Some(addr_to_string(v))
        }
    };
    if let Some(impl_) = nonzero(client.get_storage(address, EIP1967_IMPL)?) {
        let admin = nonzero(client.get_storage(address, EIP1967_ADMIN)?);
        return Ok(Some(ProxyInfo {
            kind: "EIP-1967 proxy".into(),
            implementation: impl_,
            admin,
        }));
    }
    if let Some(beacon) = nonzero(client.get_storage(address, EIP1967_BEACON)?) {
        let data = client.eth_call(&beacon, "0x5c60da1b")?;
        if data.len() >= 32 {
            let impl_ = U256::from_be_bytes(&data[..32]);
            if !impl_.is_zero() {
                return Ok(Some(ProxyInfo {
                    kind: format!("EIP-1967 beacon proxy (beacon {})", beacon),
                    implementation: addr_to_string(impl_),
                    admin: None,
                }));
            }
        }
    }
    if let Some(impl_) = nonzero(client.get_storage(address, ZEPPELINOS_IMPL)?) {
        return Ok(Some(ProxyInfo {
            kind: "ZeppelinOS proxy".into(),
            implementation: impl_,
            admin: None,
        }));
    }
    for slot in delegatecall_slots {
        let v = client.get_storage(address, &slot.to_hex_padded(32))?;
        let a = v & expr::mask_bits(160);
        if !a.is_zero() {
            return Ok(Some(ProxyInfo {
                kind: format!("proxy (implementation in storage slot {})", slot.to_hex()),
                implementation: addr_to_string(a),
                admin: None,
            }));
        }
    }
    if let Some(t) = const_targets.first() {
        return Ok(Some(ProxyInfo {
            kind: "proxy (hard-coded implementation)".into(),
            implementation: addr_to_string(*t),
            admin: None,
        }));
    }
    Ok(None)
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct Facet {
    pub address: String,
    pub selectors: Vec<String>,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct DiamondInfo {
    pub facets: Vec<Facet>,
    pub source: &'static str,
}

pub(crate) const SEL_FACETS: &str = "0x7a0ed627";
pub(crate) const SEL_DIAMOND_CUT: &str = "0x1f931c1c";
const SEL_FACET_ADDRESSES: &str = "0x52ef6b2c";
const SEL_FACET_SELECTORS: &str = "0xadfca15e";
// Bounds a hostile or broken loupe.
const MAX_FACETS: usize = 128;

pub fn resolve_diamond(
    client: &Client,
    address: &str,
    lookup: Option<&DiamondLookup>,
) -> Result<Option<DiamondInfo>, String> {
    if let Some(facets) = loupe_facets(client, address) {
        return Ok(Some(DiamondInfo {
            facets,
            source: "loupe",
        }));
    }
    if let Some(facets) = loupe_facets_by_address(client, address) {
        return Ok(Some(DiamondInfo {
            facets,
            source: "loupe",
        }));
    }
    let Some(lookup) = lookup else {
        return Ok(None);
    };
    let Some(root) = U256::from_hex_str(&lookup.slot) else {
        return Ok(None);
    };
    let facets = storage_facets(client, address, root)?;
    Ok((!facets.is_empty()).then_some(DiamondInfo {
        facets,
        source: "storage",
    }))
}

fn loupe_facets(client: &Client, address: &str) -> Option<Vec<Facet>> {
    let data = client.eth_call(address, SEL_FACETS).ok()?;
    let r = AbiReader::new(&data);
    let array = r.offset(0)?;
    let n = r.word(array)?.as_usize()?;
    if n == 0 || n > MAX_FACETS {
        return None;
    }
    let mut facets = Vec::with_capacity(n);
    for i in 0..n {
        let tuple = r.offset_from(array + 32, array + 32 + 32 * i)?;
        let facet = r.word(tuple)?;
        let sels = r.offset_from(tuple, tuple + 32)?;
        let selectors = r.selectors(sels)?;
        facets.push(Facet {
            address: addr_to_string(facet & expr::mask_bits(160)),
            selectors,
        });
    }
    Some(facets)
}

fn loupe_facets_by_address(client: &Client, address: &str) -> Option<Vec<Facet>> {
    let data = client.eth_call(address, SEL_FACET_ADDRESSES).ok()?;
    let r = AbiReader::new(&data);
    let array = r.offset(0)?;
    let n = r.word(array)?.as_usize()?;
    if n == 0 || n > MAX_FACETS {
        return None;
    }
    let mut facets = Vec::with_capacity(n);
    for i in 0..n {
        let facet = addr_to_string(r.word(array + 32 + 32 * i)? & expr::mask_bits(160));
        let arg = format!(
            "{}{:0>64}",
            SEL_FACET_SELECTORS,
            facet.trim_start_matches("0x")
        );
        let data = client.eth_call(address, &arg).ok()?;
        let rr = AbiReader::new(&data);
        let sels = rr.offset(0)?;
        let selectors = rr.selectors(sels)?;
        facets.push(Facet {
            address: facet,
            selectors,
        });
    }
    Some(facets)
}

fn storage_facets(client: &Client, address: &str, root: U256) -> Result<Vec<Facet>, String> {
    let slot = |k: U256| k.to_hex_padded(32);
    let addresses_len = client
        .get_storage(address, &slot(root + U256::from_u64(2)))?
        .as_usize()
        .unwrap_or(0);
    if addresses_len == 0 || addresses_len > MAX_FACETS {
        return Ok(Vec::new());
    }
    let addresses_data = U256::from_be_bytes(&keccak::keccak256(
        &(root + U256::from_u64(2)).to_be_bytes(),
    ));
    let mut facets = Vec::new();
    for i in 0..addresses_len {
        let facet = client
            .get_storage(address, &slot(addresses_data + U256::from_u64(i as u64)))?
            & expr::mask_bits(160);
        if facet.is_zero() {
            continue;
        }
        let mut pre = Vec::with_capacity(64);
        pre.extend_from_slice(&facet.to_be_bytes());
        pre.extend_from_slice(&(root + U256::ONE).to_be_bytes());
        let entry = U256::from_be_bytes(&keccak::keccak256(&pre));
        let n = client
            .get_storage(address, &slot(entry))?
            .as_usize()
            .unwrap_or(0)
            .min(4096);
        let data = U256::from_be_bytes(&keccak::keccak256(&entry.to_be_bytes()));
        let mut selectors = Vec::with_capacity(n);
        let mut word = U256::ZERO;
        for j in 0..n {
            if j % 8 == 0 {
                word = client.get_storage(address, &slot(data + U256::from_u64((j / 8) as u64)))?;
            }
            let bytes = word.to_be_bytes();
            let lo = 32 - 4 * (j % 8 + 1);
            selectors.push(format!(
                "0x{}",
                hex::encode(&bytes[lo..lo + 4]).trim_start_matches("0x")
            ));
        }
        facets.push(Facet {
            address: addr_to_string(facet),
            selectors,
        });
    }
    Ok(facets)
}

struct AbiReader<'a> {
    data: &'a [u8],
}

impl<'a> AbiReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        AbiReader { data }
    }

    fn word(&self, at: usize) -> Option<U256> {
        let end = at.checked_add(32)?;
        (end <= self.data.len()).then(|| U256::from_be_bytes(&self.data[at..end]))
    }

    fn offset(&self, at: usize) -> Option<usize> {
        self.offset_from(0, at)
    }

    fn offset_from(&self, base: usize, at: usize) -> Option<usize> {
        let off = base.checked_add(self.word(at)?.as_usize()?)?;
        (off < self.data.len()).then_some(off)
    }

    fn selectors(&self, at: usize) -> Option<Vec<String>> {
        let n = self.word(at)?.as_usize()?;
        if n > 4096 {
            return None;
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let w = self.word(at + 32 + 32 * i)?.to_be_bytes();
            out.push(format!(
                "0x{}",
                hex::encode(&w[..4]).trim_start_matches("0x")
            ));
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_written_trons_way_is_asked_for_on_tron() {
        let hex = "0xa614f803b6fd780986a42c78ec9c7f77e6ded13c";
        let on = |address: &str, chain: &str| asked_for(address, chain);
        let tron = Some((hex.to_string(), "tron".to_string()));
        assert_eq!(on("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6t", "mainnet"), tron);
        assert_eq!(on("41a614f803b6fd780986a42c78ec9c7f77e6ded13c", "1"), tron);
        // A test network of Tron's that was named stays the one asked.
        let nile = on("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6t", "tron-nile");
        assert_eq!(nile.map(|(_, chain)| chain).as_deref(), Some("tron-nile"));
        // The hex a node takes says nothing of the chain, so the chain named stands.
        assert_eq!(
            on(hex, "mainnet"),
            Some((hex.to_string(), "mainnet".to_string()))
        );
        assert_eq!(on(hex, "tron"), tron);
        assert_eq!(on("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6u", "tron"), None);
        assert!(is_tron("728126428") && is_tron("tron-shasta") && !is_tron("mainnet"));
    }
}
