/* Tron writes an address as the byte 0x41, the twenty bytes the EVM calls the address,
and the first four bytes of a double SHA-256 of those twenty-one, all in base 58: the
`T...` form. It also writes the twenty-one bytes in hex. Its nodes take the twenty bytes
with `0x` before them, as Ethereum's do, and that is the form the program works in. */

const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const PREFIX: u8 = 0x41;
// The prefix, the address and the four bytes that check them.
const WHOLE: usize = 25;
const CHECKED: usize = 21;
// Every address starts with `T` and is this long, since the first byte is fixed.
const WRITTEN: usize = 34;

const ROUND: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/* The contracts Tron's machine has built in beside the EVM's own first eight, by the
names java-tron gives them in PrecompiledContracts. None holds code of anyone's, so none
is a contract to fetch. */
#[must_use]
pub fn built_in(address: u64) -> Option<&'static str> {
    Some(match address {
        0x9 => "batchValidateSign",
        0xa => "validateMultiSign",
        0x100 => "p256Verify",
        0x2_0003 => "ripemd160",
        0x2_0009 => "blake2f",
        0x100_0001 => "verifyMintProof",
        0x100_0002 => "verifyTransferProof",
        0x100_0003 => "verifyBurnProof",
        0x100_0004 => "merkleHash",
        0x100_0005 => "rewardBalance",
        0x100_0006 => "isSrCandidate",
        0x100_0007 => "voteCount",
        0x100_0008 => "usedVoteCount",
        0x100_0009 => "receivedVoteCount",
        0x100_000a => "totalVoteCount",
        0x100_000b => "getChainParameter",
        0x100_000c => "availableUnfreezeV2Size",
        0x100_000d => "unfreezableBalanceV2",
        0x100_000e => "expireUnfreezeBalanceV2",
        0x100_000f => "delegatableResource",
        0x100_0010 => "resourceV2",
        0x100_0011 => "checkUnDelegateResource",
        0x100_0012 => "resourceUsage",
        0x100_0013 => "totalResource",
        0x100_0014 => "totalDelegatedResource",
        0x100_0015 => "totalAcquiredResource",
        _ => return None,
    })
}

// SHA-256 as FIPS 180-4 gives it. Only an address is ever hashed here.
fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let mut padded = data.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&(data.len() as u64 * 8).to_be_bytes());
    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let choice = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7]
                .wrapping_add(s1)
                .wrapping_add(choice)
                .wrapping_add(ROUND[i])
                .wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let majority = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(majority);
            v = [
                t1.wrapping_add(t2),
                v[0],
                v[1],
                v[2],
                v[3].wrapping_add(t1),
                v[4],
                v[5],
                v[6],
            ];
        }
        for (sum, part) in h.iter_mut().zip(v) {
            *sum = sum.wrapping_add(part);
        }
    }
    let mut out = [0u8; 32];
    for (bytes, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        *bytes = word.to_be_bytes();
    }
    out
}

fn check(body: &[u8]) -> [u8; 4] {
    let twice = sha256(&sha256(body));
    [twice[0], twice[1], twice[2], twice[3]]
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/* An address in one of Tron's own two forms, as the forty hex digits a node takes. The
four bytes that check a `T...` address have to be right: one mistyped letter would
otherwise name another account. */
#[must_use]
pub fn to_hex(address: &str) -> Option<String> {
    let t = address.trim();
    let hex = |digits: &str| digits.bytes().all(|b| b.is_ascii_hexdigit());
    if let Some(account) = t.strip_prefix("41").filter(|a| a.len() == 40 && hex(a)) {
        return Some(format!("0x{}", account.to_ascii_lowercase()));
    }
    if t.len() != WRITTEN || !t.starts_with('T') {
        return None;
    }
    let mut whole = [0u8; WHOLE];
    for letter in t.bytes() {
        let mut carry = ALPHABET.iter().position(|a| *a == letter)? as u32;
        for byte in whole.iter_mut().rev() {
            carry += u32::from(*byte) * 58;
            *byte = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return None;
        }
    }
    let (body, given) = whole.split_at(CHECKED);
    (body[0] == PREFIX && given == check(body)).then(|| format!("0x{}", hex_of(&body[1..])))
}

// An address of forty hex digits as Tron writes it.
#[must_use]
pub fn from_hex(address: &str) -> Option<String> {
    let digits = address.trim().strip_prefix("0x")?;
    let account = crate::hex::decode(digits).ok().filter(|a| a.len() == 20)?;
    let mut whole = vec![PREFIX];
    whole.extend_from_slice(&account);
    let checked = check(&whole);
    whole.extend_from_slice(&checked);
    let mut letters = Vec::with_capacity(WRITTEN);
    while whole.iter().any(|b| *b != 0) {
        let mut rest = 0u32;
        for byte in &mut whole {
            let value = rest * 256 + u32::from(*byte);
            *byte = (value / 58) as u8;
            rest = value % 58;
        }
        letters.push(ALPHABET[rest as usize]);
    }
    letters.reverse();
    String::from_utf8(letters).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_hash_is_the_one_the_standard_gives() {
        let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
        assert_eq!(hex_of(&sha256(b"abc")), abc);
        let empty = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
        assert_eq!(hex_of(&sha256(b"")), empty);
        // Long enough to need a second block.
        let long = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
        let text = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(hex_of(&sha256(text)), long);
    }

    #[test]
    fn an_address_goes_to_hex_and_back() {
        let usdt = "TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6t";
        let hex = "0xa614f803b6fd780986a42c78ec9c7f77e6ded13c";
        assert_eq!(to_hex(usdt).as_deref(), Some(hex));
        assert_eq!(from_hex(hex).as_deref(), Some(usdt));
        let with_prefix = "41a614f803b6fd780986a42c78ec9c7f77e6ded13c";
        assert_eq!(to_hex(with_prefix).as_deref(), Some(hex));
    }

    #[test]
    fn a_mistyped_address_is_no_address() {
        // The last letter is changed, so the four bytes that check it no longer fit.
        assert_eq!(to_hex("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6u"), None);
        assert_eq!(to_hex("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6"), None);
        assert_eq!(to_hex("0xa614f803b6fd780986a42c78ec9c7f77e6ded13c"), None);
        assert_eq!(to_hex("TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj0t"), None);
    }
}
