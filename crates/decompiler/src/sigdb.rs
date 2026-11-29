use crate::keccak;
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAGIC: &[u8; 8] = b"EVMSIG1\n";
const HEADER_LEN: u64 = 24;
const ENTRY_LEN: u64 = 12;
const MAX_SIG: usize = 8192;
// More than this means a corrupt file.
const MAX_FANOUT: usize = 256;

// The index is advisory. A read error means no signature, never a failed decompilation.
#[derive(Debug)]
pub struct SigDb {
    file: File,
    entries: u64,
    pool: u64,
    len: u64,
    // A plain list of signatures, one to a line, read whole. A project's own list and
    // the tests use this form, which no tool has to build.
    listed: Vec<(u64, String)>,
}

// A list is read into memory, so it is kept to what a person writes.
const MAX_LIST: u64 = 4 << 20;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Match {
    Selector,
    Prefix,
}

#[cfg(unix)]
fn read_at(file: &File, off: u64, buf: &mut [u8]) -> io::Result<()> {
    use std::os::unix::fs::FileExt;
    file.read_exact_at(buf, off)
}

#[cfg(windows)]
fn read_at(file: &File, off: u64, buf: &mut [u8]) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    let mut done = 0;
    while done < buf.len() {
        let n = file.seek_read(&mut buf[done..], off + done as u64)?;
        if n == 0 {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "short read"));
        }
        done += n;
    }
    Ok(())
}

#[cfg(not(any(unix, windows)))]
fn read_at(file: &File, off: u64, buf: &mut [u8]) -> io::Result<()> {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = file.try_clone()?;
    f.seek(SeekFrom::Start(off))?;
    f.read_exact(buf)
}

impl SigDb {
    pub fn open(path: &Path) -> io::Result<SigDb> {
        let file = File::open(path)?;
        let mut header = [0u8; HEADER_LEN as usize];
        let read = read_at(&file, 0, &mut header);
        if read.is_err() || &header[0..8] != MAGIC {
            return SigDb::listed(file, path);
        }
        let entries =
            u64::from_le_bytes(header[8..16].try_into().expect("header[8..16] is 8 bytes"));
        let pool = u64::from_le_bytes(
            header[16..24]
                .try_into()
                .expect("header[16..24] is 8 bytes"),
        );
        let len = file.metadata()?.len();
        let expected = entries
            .checked_mul(ENTRY_LEN)
            .and_then(|table| table.checked_add(HEADER_LEN));
        if expected != Some(pool) || len < pool {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "signature index header does not match its size",
            ));
        }
        Ok(SigDb {
            file,
            entries,
            pool,
            len,
            listed: Vec::new(),
        })
    }

    fn listed(file: File, path: &Path) -> io::Result<SigDb> {
        let refused = |why: &str| io::Error::new(io::ErrorKind::InvalidData, why.to_string());
        if file.metadata()?.len() > MAX_LIST {
            return Err(refused(
                "neither an EVMSIG1 index nor a short list of signatures",
            ));
        }
        let text = std::fs::read_to_string(path)?;
        let lines = text.lines().map(str::trim);
        let named = lines.filter(|l| !l.is_empty() && !l.starts_with('#'));
        let mut listed: Vec<(u64, String)> = Vec::new();
        for signature in named {
            let shaped = signature.ends_with(')') && signature.find('(').is_some_and(|at| at > 0);
            if !shaped || signature.len() > MAX_SIG {
                return Err(refused("a line of the list is not a signature"));
            }
            let hash = keccak::keccak256(signature.as_bytes());
            let prefix = u64::from_be_bytes(hash[0..8].try_into().expect("hash[0..8] is 8 bytes"));
            listed.push((prefix, signature.to_string()));
        }
        // An empty file is what a build leaves when it was told to fetch no index.
        if listed.is_empty() {
            return Err(refused("the list holds no signature"));
        }
        listed.sort();
        listed.dedup();
        let entries = listed.len() as u64;
        Ok(SigDb {
            file,
            entries,
            pool: 0,
            len: 0,
            listed,
        })
    }

    #[must_use]
    pub fn len(&self) -> usize {
        usize::try_from(self.entries)
            .expect("a file with more than usize::MAX entries cannot be read")
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries == 0
    }

    fn entry(&self, i: u64) -> io::Result<(u64, u32)> {
        if let Some((prefix, _)) = self.listed.get(i as usize) {
            return Ok((*prefix, i as u32));
        }
        let mut buf = [0u8; ENTRY_LEN as usize];
        read_at(&self.file, HEADER_LEN + i * ENTRY_LEN, &mut buf)?;
        Ok((
            u64::from_le_bytes(buf[0..8].try_into().expect("buf[0..8] is 8 bytes")),
            u32::from_le_bytes(buf[8..12].try_into().expect("buf[8..12] is 4 bytes")),
        ))
    }

    fn lower_bound(&self, prefix: u64) -> io::Result<u64> {
        let (mut lo, mut hi) = (0u64, self.entries);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.entry(mid)?.0 < prefix {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    fn string_at(&self, off: u32) -> io::Result<String> {
        if let Some((_, signature)) = self.listed.get(off as usize) {
            return Ok(signature.clone());
        }
        let mut out: Vec<u8> = Vec::new();
        let mut pos = self.pool + off as u64;
        let end = self.len;
        let mut chunk = [0u8; 96];
        while out.len() < MAX_SIG && pos < end {
            let n = chunk.len().min((end - pos) as usize);
            read_at(&self.file, pos, &mut chunk[..n])?;
            if let Some(nul) = chunk[..n].iter().position(|b| *b == 0) {
                out.extend_from_slice(&chunk[..nul]);
                return String::from_utf8(out)
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e));
            }
            out.extend_from_slice(&chunk[..n]);
            pos += n as u64;
        }
        Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "unterminated signature in index",
        ))
    }

    fn candidates(&self, prefix: u64, what: Match, limit: usize) -> io::Result<Vec<String>> {
        let mut out = Vec::new();
        let mut i = self.lower_bound(match what {
            Match::Selector => prefix & 0xffff_ffff_0000_0000,
            Match::Prefix => prefix,
        })?;
        let same = |p: u64| match what {
            Match::Selector => p >> 32 == prefix >> 32,
            Match::Prefix => p == prefix,
        };
        while i < self.entries && out.len() < limit {
            let (p, off) = self.entry(i)?;
            if !same(p) {
                break;
            }
            out.push(self.string_at(off)?);
            i += 1;
        }
        Ok(out)
    }

    // Shortest first. The canonical name of a collision is almost always the shorter one.
    #[must_use]
    pub fn selector(&self, selector: u32) -> Vec<String> {
        let mut v = self
            .candidates((selector as u64) << 32, Match::Selector, MAX_FANOUT)
            .unwrap_or_default();
        // The file is not trusted to pair a name with the right number. A name is kept
        // only when its own hash gives the selector that was asked for.
        v.retain(|name| keccak::keccak256(name.as_bytes())[..4] == selector.to_be_bytes());
        v.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
        v.dedup();
        v
    }

    #[must_use]
    pub fn topic(&self, topic: &[u8; 32]) -> Option<String> {
        let prefix = u64::from_be_bytes(topic[0..8].try_into().expect("topic[0..8] is 8 bytes"));
        self.candidates(prefix, Match::Prefix, MAX_FANOUT)
            .unwrap_or_default()
            .into_iter()
            .find(|s| keccak::keccak256(s.as_bytes()) == *topic)
    }
}

fn default_paths() -> Vec<PathBuf> {
    let mut v = vec![PathBuf::from("sigs.idx")];
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            v.push(dir.join("sigs.idx"));
        }
    }
    v.push(PathBuf::from("/var/lib/evmdec/sigs.idx"));
    if let Ok(home) = std::env::var("HOME") {
        v.push(PathBuf::from(home).join(".evmdec").join("sigs.idx"));
    }
    v
}

#[must_use]
pub fn global() -> Option<&'static SigDb> {
    static DB: OnceLock<Option<SigDb>> = OnceLock::new();
    DB.get_or_init(|| {
        let paths: Vec<PathBuf> = match std::env::var("EVMDEC_SIGS") {
            Ok(p) if p.is_empty() => return None,
            Ok(p) => vec![PathBuf::from(p)],
            Err(_) => default_paths(),
        };
        paths.iter().find_map(|p| SigDb::open(p).ok())
    })
    .as_ref()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::io::Write;

    // The real index is built by corpus/build_sigs.py. This writer only makes fixtures for
    // the reader, in the same format.
    fn write(path: &Path, entries: impl IntoIterator<Item = ([u8; 32], String)>) -> io::Result<()> {
        let mut pool: Vec<u8> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut table: Vec<(u64, u32)> = Vec::new();
        for (hash, sig) in entries {
            if seen.contains(&sig) {
                continue;
            }
            let off = u32::try_from(pool.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "pool over 4 GiB"))?;
            pool.extend_from_slice(sig.as_bytes());
            pool.push(0);
            let prefix = u64::from_be_bytes(hash[0..8].try_into().expect("hash[0..8] is 8 bytes"));
            table.push((prefix, off));
            seen.insert(sig);
        }
        table.sort_unstable();
        let mut out = io::BufWriter::new(File::create(path)?);
        out.write_all(MAGIC)?;
        out.write_all(&(table.len() as u64).to_le_bytes())?;
        out.write_all(&(HEADER_LEN + table.len() as u64 * ENTRY_LEN).to_le_bytes())?;
        for (prefix, off) in &table {
            out.write_all(&prefix.to_le_bytes())?;
            out.write_all(&off.to_le_bytes())?;
        }
        out.write_all(&pool)?;
        out.flush()
    }

    fn h(s: &str) -> [u8; 32] {
        keccak::keccak256(s.as_bytes())
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> TempDir {
            let dir = std::env::temp_dir().join(format!("evmdec-{tag}-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            TempDir(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn selector_and_topic_lookups_round_trip() {
        let dir = TempDir::new("sigdb");
        let path = dir.0.join("sigs.idx");
        let mut forged = h("transfer(address,uint256)");
        forged[4] ^= 0xff;
        write(
            &path,
            vec![
                (h("balanceOf(address)"), "balanceOf(address)".to_string()),
                (
                    h("transfer(address,uint256)"),
                    "transfer(address,uint256)".to_string(),
                ),
                (
                    forged,
                    "transfer_with_a_longer_colliding_name(address,uint256)".to_string(),
                ),
                (
                    h("many_msg_babbage(bytes1)"),
                    "many_msg_babbage(bytes1)".to_string(),
                ),
                (
                    h("Transfer(address,address,uint256)"),
                    "Transfer(address,address,uint256)".to_string(),
                ),
                (
                    h("Approval(address,address,uint256)"),
                    "Approval(address,address,uint256)".to_string(),
                ),
                (h("balanceOf(address)"), "balanceOf(address)".to_string()),
            ],
        )
        .unwrap();
        let db = SigDb::open(&path).unwrap();
        assert_eq!(db.len(), 6, "duplicates are stored once");
        assert_eq!(
            db.selector(0xa9059cbb),
            vec![
                "many_msg_babbage(bytes1)".to_string(),
                "transfer(address,uint256)".to_string(),
            ],
            "a real collision is kept and a name filed under the wrong number is not"
        );
        assert_eq!(
            db.selector(0x70a08231),
            vec!["balanceOf(address)".to_string()]
        );
        assert!(db.selector(0x12345678).is_empty());
        assert_eq!(
            db.topic(&h("Transfer(address,address,uint256)")).as_deref(),
            Some("Transfer(address,address,uint256)")
        );
        assert_eq!(db.topic(&h("Nothing()")), None);
    }

    #[test]
    fn open_rejects_a_header_whose_count_overflows() {
        let dir = TempDir::new("sigdb-count");
        let path = dir.0.join("sigs.idx");
        write(&path, vec![(h("a()"), "a()".to_string())]).unwrap();
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        assert!(SigDb::open(&path).is_err());
    }

    #[test]
    fn a_plain_list_of_signatures_is_an_index_too() {
        let dir = TempDir::new("sigdb-list");
        let path = dir.0.join("signatures.txt");
        let list = "# the functions of a token\ntransfer(address,uint256)\n\nTransfer(address,address,uint256)\n";
        std::fs::write(&path, list).unwrap();
        let db = SigDb::open(&path).unwrap();
        assert_eq!(db.len(), 2);
        assert_eq!(db.selector(0xa9059cbb), ["transfer(address,uint256)"]);
        assert_eq!(
            db.topic(&h("Transfer(address,address,uint256)")).as_deref(),
            Some("Transfer(address,address,uint256)")
        );
        assert!(db.selector(0x70a08231).is_empty());
    }

    #[test]
    fn open_rejects_other_files() {
        let dir = TempDir::new("sigdb-bad");
        let path = dir.0.join("not.idx");
        std::fs::write(&path, b"hello world, this is not an index at all").unwrap();
        assert!(SigDb::open(&path).is_err());
    }
}
