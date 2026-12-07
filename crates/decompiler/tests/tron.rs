use evmdec::decompile::{decompile, Dialect, Options};

// Code of contracts on Tron, which has instructions the EVM does not. See testdata/tron.
fn fixture(name: &str) -> Vec<u8> {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testdata/tron");
    let hex = std::fs::read_to_string(dir.join(name)).expect("the fixture is in testdata/tron");
    evmdec::hex::decode(hex.trim()).expect("valid hex")
}

fn text(name: &str) -> String {
    decompile(&fixture(name), &Options::default()).source
}

fn read_as(code_hex: &str, dialect: Dialect) -> String {
    let code = evmdec::hex::decode(code_hex).expect("valid hex");
    let asked = Options {
        dialect,
        ..Options::default()
    };
    decompile(&code, &asked).source
}

/* Tron's compiler starts a function that takes no tokens by failing unless none came
with the call. Read as the EVM's, the first of those instructions ended every function
where it stood. */
#[test]
fn a_function_is_read_past_the_test_for_tokens() {
    for name in ["usdd.hex", "strx.hex", "sunpump.hex", "wtrx.hex"] {
        let out = text(name);
        assert!(!out.contains("// INVALID"), "{name}:\n{out}");
        // The header says the function takes nothing, as it does of ether.
        assert!(
            !out.contains("require(msg.tokenvalue == 0);"),
            "{name}:\n{out}"
        );
        assert!(
            !out.contains("require(msg.tokenid == 0);"),
            "{name}:\n{out}"
        );
    }
    let wtrx = text("wtrx.hex");
    assert!(
        wtrx.contains("function withdraw(uint256 amount) external {"),
        "{wtrx}"
    );
    let taken = "_balanceOf[msg.sender] = _balanceOf[msg.sender] - amount;";
    assert!(wtrx.contains(taken), "{wtrx}");
}

#[test]
fn tokens_that_come_and_go_with_a_call_are_said_in_trons_words() {
    let out = text("usdd.hex");
    let came = "require(msg.tokenid == stor_3, \"deposit tokenId not USDD\");";
    assert!(out.contains(came), "{out}");
    assert!(
        out.contains("emit Deposit(msg.sender, msg.tokenvalue);"),
        "{out}"
    );
    let sent = "msg.sender.call{tokenValue: arg0, tokenId: stor_3, ";
    assert!(out.contains(sent), "{out}");
}

#[test]
fn staking_voting_and_withdrawing_are_calls_by_their_names() {
    let out = text("strx.hex");
    for said in [
        "= freezebalancev2(",
        "= unfreezebalancev2(",
        "= vote(",
        " = withdrawreward();",
        " = withdrawexpireunfreeze();",
        ".delegateResource(",
        ".unDelegateResource(",
    ] {
        assert!(out.contains(said), "{said}:\n{out}");
    }
    // What a withdrawal gave back is an amount, declared as one.
    assert!(out.contains("uint256 withdrawn_"), "{out}");
    // One of Tron's built-in contracts is named beside its number, and is no
    // contract the code calls out to.
    assert!(out.contains("// getChainParameter"), "{out}");
    assert!(out.contains("// totalDelegatedResource"), "{out}");
}

/* Whether the account the caller names is a contract goes to slot 0, and how much of
token 7 it holds to slot 1. The token is taken off the stack before the account. */
const ASKS_THE_CHAIN: &str = "600435d46000556004356007d160015500";

#[test]
fn what_an_account_is_and_holds_is_asked_in_trons_words() {
    let out = read_as(ASKS_THE_CHAIN, Dialect::Tron);
    assert!(out.contains(".isContract"), "{out}");
    assert!(out.contains(".tokenBalance(7)"), "{out}");
}

/* The same bytes are no instruction on the EVM. Code is read with Tron's only where it
is Tron's, which it says by the test for tokens its compiler writes. */
#[test]
fn code_for_the_evm_is_not_read_with_trons_instructions() {
    let evm = read_as(ASKS_THE_CHAIN, Dialect::Detected);
    assert!(!evm.contains("isContract"), "{evm}");
    assert!(!evm.contains("tokenBalance"), "{evm}");
    // The first of them ends the function there, and nothing is stored.
    assert!(!evm.contains("stor_0"), "{evm}");
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testdata/mainnet");
    let mut seen = 0;
    for entry in std::fs::read_dir(dir).expect("testdata/mainnet") {
        let path = entry.expect("an entry").path();
        if path.extension().is_some_and(|x| x == "hex") {
            let hex = std::fs::read_to_string(&path).expect("readable");
            let code = evmdec::hex::decode(hex.trim()).expect("valid hex");
            assert!(!evmdec::opcode::tron_guard(&code), "{}", path.display());
            seen += 1;
        }
    }
    assert!(seen >= 20, "the corpus is missing");
    for name in ["usdd.hex", "strx.hex", "sunpump.hex", "wtrx.hex"] {
        assert!(evmdec::opcode::tron_guard(&fixture(name)), "{name}");
    }
}
