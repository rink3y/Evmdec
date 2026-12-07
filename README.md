# evmdec

EVM bytecode decompiler, written from scratch in Rust.

Give it an address on any EVM chain, or the compiled bytecode of a contract that is not
deployed yet, and it returns a readable Solidity file with a recovered interface and storage
layout. Proxies and diamonds are fetched and assembled with their implementation or facets
and decompiled as one contract, and the contracts they call are fetched and decompiled too,
so a token whose sender check trusts a hook contract is read together with that hook.

A security analyzer is planned and will be added later. An earlier one was removed, and the
web page keeps its place.

The decompiler ships its own correctness oracle: a concrete interpreter executes every basic
block and the result is compared with the lifted code. The numbers in this file are measured
by scripts in `corpus/`, not asserted.

## Pipeline

```mermaid
flowchart LR
    A0[address] --> A1[fetch<br/>proxy, diamond, call graph,<br/>created contracts]
    A1 --> B
    A[bytes] --> B[disassembly, metadata,<br/>compiler fingerprint]
    B --> C[control-flow recovery<br/>summary analysis, internal functions]
    C --> D[symbolic lifter<br/>hash-consed IR]
    D --> E[type solver]
    E --> N[names from roles]
    N --> F[structurer and printer]
    F --> G[Solidity file]
    D -. every block, random states .-> K[block oracle]
```

The decompiler is `crates/decompiler`, the command-line tool `crates/cli` and the web server
`crates/server`.

| module | role |
|---|---|
| `u256`, `keccak`, `hex`, `opcode`, `disasm`, `metadata` | arithmetic, hashing, instruction table, linear disassembly, CBOR metadata and compiler version |
| `cfg` | jump resolution by compositional summaries; dispatcher, internal functions, argument and return counts |
| `expr`, `lift`, `ssa`, `idiom` | hash-consed expression IR, symbolic execution of blocks, def-use index, compiler idioms |
| `types` | type recovery as constraint solving over parameters, storage, helpers and merges |
| `structure`, `emit`, `function`, `sigs`, `sigdb`, `naming` | loops, conditionals and short-circuits; printing; the signature index and the online fallback; names inferred from roles |
| `compiler` | compiler version and feature fingerprints when the metadata is missing |
| `interp`, `verify` | reference EVM interpreter and the block oracle |
| `syntax`, `sema`, `depth` | reads the printed file as a compiler does, with no compiler: what would be refused in it, and which functions would reach too deep into the stack |
| `check`, `solc` | runs the original bytecode beside a compiled Solidity source and compares what they do; fetches the compiler a pragma asks for |
| `exact`, `solidity` | bytecode as an assembly block, instruction by instruction; the Solidity file around it |
| `rpc`, `fetch`, `decompile`, `slots`, `clock` | chain access, proxy and diamond resolution, the walk over call targets, composition, well-known storage slots, the time limit one dependency is given |

## What it recovers

- Any bytecode. Runtime or creation code, solc 0.4 to 0.8, Vyper 0.2 to 0.3, hand-written and
  minimal proxies, embedded `CREATE` and `CREATE2` payloads (decompiled with `--embedded`, and
  always when the contract is fetched by address). Unreferenced code is still printed
  as `orphan_<pc>` functions; anything unresolved is reported, not dropped.
- The interface. Linear, binary-search, `XOR` and `SUB` dispatchers and Vyper jump tables;
  parameter and return types from ABI head checks, masks, sign extension, dynamic offsets and
  the solc 0.8 decoder helpers, refined by a solver that follows values through phi merges,
  internal calls and storage; `view`, `pure` and `payable` from effects; events with `indexed`
  from the topic count; custom errors; `require(cond, "reason")` and `Panic(...)`.
- Storage. Mappings, dynamic and fixed arrays, packed fields (`uint112 reserve0; uint112
  reserve1; uint32 blockTimestampLast;`), strings, precomputed array slots, EIP-1967,
  ZeppelinOS, diamond and ERC-7201 namespaced slots by name. A variable at such a hashed
  place fills no slot a file can declare, so it is read and written through two small
  functions the file declares (`_eip1967_implementation()`,
  `_set_eip1967_implementation(to)`). A mapping or array whose
  elements span several slots is declared with its struct (`struct Struct_264 { address
  field0; uint256 field1; bytes field2; }`) and read by member (`stor_264[key].field1`):
  members packed into one slot, byte strings, and arrays and mappings held inside the
  element each get their own type, and a member takes its name from the getter that returns
  it or from the setter that writes it (`struct Struct_0 { address owner; address resolver;
  uint64 ttl; }`).
- Readable code. Helpers (SafeMath, ABI coders, getters) inlined with their checks kept as
  `require` lines, checked arithmetic printed plain, `payable(to).transfer(v)`, `members.push(x)`,
  locals for values the source held in locals, the previous value of a slot read before it is
  overwritten, loops folded back together after control-flow recovery peeled an iteration.
- Written the way an author writes it. A call to another contract that carries every test a
  compiler adds for a call by name (the failure handed on as it came, the test that the
  answer is long enough, the test of a narrow answer, and the test for code where no answer
  is read) is that call: `uint256 balance = IERC20(token0).balanceOf(address(this));`. The
  file declares the interface with the functions called through it, named `IERC20` for the
  functions of that standard and after the variable that holds the contract otherwise. A
  call that lacks one of the tests was not made by name and stays a low-level call. An
  argument is a word of the type the signature names, or a run of bytes. A test
  of the caller that several functions open with is written once as a modifier
  (`onlyOwner`), and so is a lock that several functions test, set and set back before
  every return (`nonReentrant`). The body a compiler placed in a helper that only one function calls is
  written in that function, under the function's own argument names. A call given only the
  2300 gas stipend is `send` or `transfer`. Code two branches share is written after them
  where every way through the other branches ends by leaving or by jumping to it, with
  no label and no `goto`, also where the shared code lies several blocks deep.
- Loops that count on the stack. Old Vyper hands back a fixed array by pushing its words
  in a loop, and saves a function's variables around a call the same way. Such a loop is
  followed by its count, so the function returns once and with the right number of
  values. Without that, one contract of the corpus came out as 65,056 lines with 486
  `goto`. It is 2,642 lines with 4 now, in 2 seconds where it took 23.
- Memory. Each allocation at solc's free memory pointer is a named block (`ptr1`, `ptr2`), so
  two structs never read as one address; a run of stores that fills a block prints as one line
  (`ptr1 = memory(arg0, arg1, ptr2)`), a string built in memory as its text, and the
  allocator's own bookkeeping and overflow panics are left out. A call's payload prints as
  what it is: `abi.encodeWithSignature("transfer(address,uint256)", to, amount)` when its
  words fit a known signature, `abi.encodeWithSelector(...)` when only the four bytes are
  known, `msg.data` when a proxy
  forwards its calldata, `bytes(p)` for the byte string at a pointer, and the selector with
  the leading arguments when only the head is known. Precompiles are called by name.
  Vyper has no free pointer and keeps every variable at a fixed address, so there a word at
  one prints as a local (`loc_280`) and a word-scaled index from one as an element of the
  list that starts there (`loc_240[loc_280]`). Vyper from 0.3 keeps a value at `0x40`, where
  Solidity keeps the start of free memory, and a store there is printed as the store of a
  value like any other. A store to a fixed address is printed only
  when something that runs afterwards can read it: a later load, a byte range handed to a
  call, a hash or a return, or an internal function that loads the address before writing it
  itself (the lifter records, load by load, whether the function had already written those
  bytes on every path). In code without a free pointer the lifter also keeps what it knows
  of memory across a call to an internal function whose writes are all to fixed addresses.
- Names. The program carries no list of names. They come from a local index of the whole
  public signature database, and only where none is installed from Sourcify's public
  service, asked once for the names one contract needs. Where no
  signature gives a name, the code does: a variable is named by its getter, by the setter that
  writes it (`setFee` writes `fee`), by the event announcing its change, or by its role (the
  `owner` the guards compare the caller with, the `reentrancyLock` toggled around calls, the
  `balances` a transfer debits and credits with their `allowances` and `totalSupply`). An
  internal function is named by what it does (`_transfer` emits `Transfer`, `_callBalanceOf`
  makes one call, `_onlyOwner` checks the caller). A parameter is named by its use: `from`,
  `to` and `amount` on a ledger, `deadline`, the `v`, `r`, `s` given to `ecrecover`, a call
  `target`, a `recipient`, `newFee` for the value stored into `fee`. A name is given only
  where `stor_3`, `func_0x1fbb` or `arg0` would stand, and only when the type fits the role.

## Composites and linked contracts

```mermaid
flowchart TD
    A[address] --> B{what is it?}
    B -->|EIP-1967, beacon, ZeppelinOS, EIP-1167,<br/>EIP-7702, storage slot, or where its<br/>fallback hands a call| C[proxy shell + implementation]
    B -->|EIP-2535 loupe or<br/>reference storage layout| D[diamond + facets]
    B -->|plain| E[single contract]
    C --> F[compose: one function list,<br/>one storage layout]
    D --> F
    E --> F
    F --> T[collect its call targets]
    T --> G[libraries, fixed addresses,<br/>code its clones run]
    T --> H[addresses held in storage,<br/>read from the chain]
    T --> M[contracts it creates:<br/>creation code in its own bytecode,<br/>decompiled with it]
    M -->|their libraries and<br/>fixed addresses| G
    G --> I[fetch in order: libraries,<br/>targets a call may change,<br/>targets only read]
    H --> I
    I -->|each fetched contract, until the<br/>depth or a limit is reached| T
    I --> U[targets seen and not fetched<br/>are listed with the reason]
```

Each function is marked with the address whose code holds it. Slots that two parts type
differently are reported as storage collisions, and a function the shell answers itself is
reported as shadowed. Linked contracts carry their own code.

The walk over call targets goes level by level. At each level the targets of every contract
fetched so far are collected and fetched in this order: libraries (their code runs in the
caller's storage), then targets some call may change, then targets that are only read. A
target is fetched once however many contracts call it, the same code at two addresses is
decompiled once, and every contract says how it was reached (which contract calls it, through
a fixed address, a library call or which storage slot, and how many calls away it is).

How far it goes: 5 call edges from the contract asked for by default (`--depth`, at most 5;
`depth` in the server's request), at most 8 targets fetched from one contract, at most 40 code
units per request across parts and dependencies, 20 seconds to decompile one dependency and
120 seconds for the whole walk. Whatever was seen and not fetched is listed with its reason
(a limit, the depth, an empty slot, no code, too slow) in the server's answer (`unfollowed`)
and on the page's call graph, so the edge of what was read is always stated.

A proxy is found by its kind where the kind is known: the EIP-1967 slots, a beacon, the
ZeppelinOS slot, the EIP-1167 bytes, an EIP-7702 delegation, a slot or a fixed address the
code delegates to. A proxy of no known kind is found by what it does. A call with a selector
no function has is run through the proxy's own code on the state the chain holds: storage it
reads is read from the chain, a contract it asks is asked, and the account the calldata is
then delegated to is the implementation. This finds a proxy that asks a kernel, a registry or
a beacon of its own design, with no rule written for it. It does not find a proxy that picks
its target by selector and has none for a selector it does not know.

Contracts a contract creates are part of the walk too. Creation code a contract copies out of
its own bytecode is decompiled with it (constructor and runtime), the libraries and fixed
addresses that created code calls are fetched like any other target, and the address a
minimal proxy forwards to is fetched as the code its clones run.

`--no-follow-proxy` turns all of this off.

## Accuracy

Two measurements of the decompiler on 22 unmodified mainnet contracts, solc 0.4.18 to 0.8.17
and Vyper 0.2.4 and 0.3.9 (WETH, USDT, USDC proxy and implementation, Uniswap V2 router and
pair, Uniswap V3 factory, Permit2, Universal Router, 1inch v5, Seaport 1.5, Gnosis Safe,
Compound cETH, MakerDAO Vat, Aave v3 pool proxy, ENS registry, Lido stETH proxy, Multicall3,
Curve 3pool and TriCrypto-NG, the CREATE2 deployer, UNI), and a comparison of its output with
verified source.

### Interface recovery against verified ABIs

`python3 corpus/bench.py`, with no signature used.

| metric | result |
|---|---|
| external selectors found | 515 / 515 |
| state mutability | 509 / 515 |
| parameter count | 513 / 515 |
| return count | 514 / 515 |
| parameter types, exact Solidity type | 916 / 955 |
| parameters passed by pointer read as the right kind: byte string, array, struct | 108 / 108 |
| arrays and structs with the right layout of members and elements | 40 / 43 |
| arrays and structs with every member and element type exact | 24 / 43 |
| return types | 365 / 380 |
| events | 119 / 121 |
| code blocks covered by some function | 10,810 / 10,810 |
| unresolved jumps | 0 |
| time for the corpus | about 6 s |

The mutability misses are `view` functions that make external calls on a pre-0.5 compiler, or
proxy getters that fall through to `delegatecall`. Most type misses are `bytes32` mapping keys,
which the bytecode handles exactly like a number. A `bytes32` is recovered where the code shows
it: a hash or signature half passed to `ecrecover`, a block or code hash, a hash-like constant,
or a comparison with a text literal. Six are the address parts of a struct left in the call
data, which the code holds to their type only where it reads them: a header that named them
addresses would turn a call away before the code does, so they stay whole words.

A return type is narrower than a word only where the code is seen to cut the value to that
type on every way out. Most of the 15 misses are values the code hands back as they lie, a
Vyper getter of an address among them: the file gives `uint256` there, because a narrower
type would cut a word that the code returns whole.

A parameter passed by pointer is typed by how the code decodes it. A struct is checked for
a fixed number of bytes after its pointer and read at fixed places after it, an array has
its length scaled by the size of one element, and a byte string has neither. Before this
every such parameter was `bytes`, right for the 65 byte strings and wrong for the 34 arrays
and 9 structs. A member or element is `address` where the code masks it to 160 bits and
`uint256` otherwise: a narrower mask may be one field taken out of a packed word. The three
layouts still missed are arrays whose elements the code walks with a moving pointer. With the
right shapes the search enters 9 more functions of the development set, 6,228 of 9,684.

With signatures used, the declared parameter
types are used directly (939 / 955) and flow on into the storage and helpers they reach.

### Block oracle

`RUNS=8 ./corpus/verify_all.sh`. Every basic block, reachable or not, is executed by the
reference interpreter and by the lifted statements from the same random state; stack, memory,
storage, logs, calls and the control decision are compared.

| | |
|---|---|
| blocks | 13,656 |
| runs | 109,003 |
| mismatches | 0 |
| inconclusive runs | 1,586 |
| instructions in verified blocks | 158,341 / 159,940 |

A mismatch is a decompiler bug by definition. An inconclusive run is one the reference cannot
execute from the drawn state, or one that makes two differently based memory accesses alias.

### Graph walk

The block oracle says nothing about how blocks are joined. What the decompiler prints is
read off a graph: which block follows which, where one function calls another, and what
the call leaves on the stack. The same script walks that graph beside whole runs of the
code. Every step a run takes has to be a step the graph has, and after every internal call
the stack has to hold as many values as the graph says, with the values it says where it
names them.

The walk also holds each function, as the text of it is read, against the run. As a run
enters a block, every value the text says is on the stack is worked out from the run's own
call data, memory and storage, and has to be the value the run has there. As the run makes
a store, a write to memory, a call or a log, the slot, the place, the address, the topics
and the values the text states for it have to be the ones the run uses. A test has to send
the run the way the text says it goes, and a function has to give back the values the text
says it gives back. No compiler is asked, so this covers Vyper, functions no signature is
known for, and functions a compiler would refuse.

| | |
|---|---|
| contracts | 74 |
| runs | 16,368 |
| steps of a run checked against the graph | 683,035 |
| internal calls whose result was checked | 34,520 |
| values and statements checked against a run | 2,174,113 |
| steps, calls or values off | 0 |

A value is checked only where the run shows it: the gas left, the size of memory and what
another contract answered are taken from the run, not worked out. A statement is matched to
the instruction that makes it by its place in the block, which holds only where the block
keeps one statement for each such instruction, so a block that ends in a call, or whose
stores were folded into a hash or a call, has its values checked and its statements left
out. A run that takes a way through a function the text does not have is followed no
further in that function. What is checked is what the text is printed from, one step
before it is laid out as `if` and `while`. The layout is checked where a function is
compiled and compared.

### Source check

`evmdec check original.hex source.sol` compiles a Solidity file with the compiler its pragma
asks for and runs the result beside the original bytecode. Both get the same calls on the same
state: every function with arguments drawn for its types, as several callers, with and
without ether, on drawn storage and on storage nobody has used. Drawn storage is a mix of
empty words, small numbers and random words, and a quarter of the other accounts hold no
code, as on a chain. An account without code answers a call with nothing and never fails,
except the few a chain provides itself. Each run must agree on what
another account can see: whether it returned, the data, every storage slot written, events,
outside calls in order, and contracts created. A call is compared by the low twenty bytes of
its address, which is all a chain uses of it. Gas and the layout of memory are left out,
since two builds of one source differ in both.

Where a run compared two values, the call is made again with the two made equal, so the edge
between `<` and `<=` is tried and a function open to one account is run as that account.
A value another contract answered is made equal the same way, so code that goes on only
when a balance is high enough is reached. A compared value that lies a short way from an
argument is taken for that argument with a constant added, and the argument is moved by as
much. Numbers are also drawn at the limits of their types and at the numbers the bytecode
itself is written with, with the one on each side of them. One call in four is made after
one or two other calls to the contract, on storage nobody had written before those, so that
a function is also run on what the contract's own functions leave behind. On
the four source fixtures every one of 20 single changes to an operator or a check is caught.
The WETH contract on mainnet, built with solc 0.4.19, compares equal to its published source
built with 0.4.26 on all 12 functions with every branch reached.

This is the test the decompiler's own output has to pass. What `evmdec decompile --exact`
prints is a file a compiler takes, written with no compiler asked and nothing run beside the
bytecode. The tests build that file and put it through this check, as described below.

A source still running at many times the steps the original took to end is a difference,
not a run left unsettled. A run of the original longer than 50,000 steps is left out: it is
a loop over a length the drawn state made up.

It is evidence and not a proof. The last line of the output says how many branch outcomes of
the original the calls reached. A function is marked `unproven` in place of `equal` where no
call got the original to return, or where most calls could not be compared: no difference
found on such calls shows little. With no
source, `evmdec check original.hex` reports that reach alone: 76 of 76 on WETH, 259 of 268 on
USDT, 442 of 984 on Compound cETH, whose paths depend on what other contracts answer.

### Solidity file

`evmdec decompile my.hex` prints a Solidity file made to be read: a licence line, a
`pragma` (the contract's own compiler version when it was built with solc 0.8, a current
one otherwise), the state variables, the events and every function as plain text. Nothing
in it is kept as bytecode and nothing is commented out, so it is short, and some of it a
compiler would refuse: a slot the code works out is shown as `stor[...]`, memory the text
cannot place as `mem[...]`. The web app shows this form.

`evmdec decompile --exact my.hex` prints the file that always builds, which the rest of
this section describes. Each function in it is the same text where a compiler takes that
text, and its exact code where it does not. A function whose signature is known is declared by name, and any other under the
name of its selector. Where the pragma is not the contract's own, a comment under it names
the compiler the contract was built with.

No compiler is asked for either form. For the file that builds, the program reads its own
text as a compiler does: names, types, casts, what a header lets a function touch, and how
deep the stack has to be reached. A function a compiler would refuse is printed as a call
to `_original`, a private function that holds
the bytecode translated instruction by instruction, and the text the function would have
had stands above it as a comment with what would be refused in it. So the file builds, and
each function either reads as plain Solidity or runs as the code it was. A file that keeps
code says so at its top, and is built without the optimizer, which gives up on a block that
long. `python3 corpus/logic.py agree` holds that reading against solc: over the 16,216
function texts of the fixtures the program lets nothing through that solc refuses, and
refuses two that solc takes, where it counts the stack one place deeper than solc does.

The top of the file also says what in it was worked out and is not in the bytecode: how
many functions have no known signature and so carry argument types worked out from use
(each is marked where it stands), that a type given back is the one the code cuts its value
to and a whole word otherwise, that a variable named `stor_N` has a type worked out from
use, and how many events are known only by their first topic. What a function does is none
of these. It is read from the code.

An event with a known signature is declared by its name with the values that are topics
marked `indexed`. A signature does not say which those are, so they are worked out from
every place the code logs the event: each topic and each word of the data has to be a value
of the type it would be given. Where no choice of indexed values fits, the event is logged
in the anonymous form, which is exact whatever the author declared.

Nothing is run beside the bytecode, so what the plain text of a function does is not tested
here. That is the source check, which the tests make on the same file.

`testdata/logic` holds 21 contracts written for that test, one feature to a function, in
179 builds: solc 0.4.26 to 0.8.39 with and without the optimizer and through the IR, and
Vyper 0.4.0. Each build is decompiled with names and without and its file run beside its
code, 6,050 functions either way. With names 5,369 are plain text that compares equal,
627 are kept as code and 54 are unproven. Without names it is 5,204, 797 and 49. None
differs. `corpus/gen.py` writes contracts at random and puts them through the same
comparison: of 1,500 seeds 1,361 build, about 49,000 functions, and none differs either. Every change
is held to the counts of the fixtures, kept in `testdata/logic/baseline.json`, and to the
random contracts that have found a fault before.

The tests hold the same file to more. `evmdec checked my.hex`, a test command the help does
not list, compiles the file and puts it through the source check before it prints it, and
reports the result beside it. The rest of this section, and its numbers, are about that
checked file. `evmdec facts my.hex`, the other test command, prints what was recovered as
JSON for the benchmark to read.

In the checked file every function starts as a call to one private function that holds the
bytecode translated instruction by instruction into an assembly block, with no analysis in
between, so it cannot be wrong in the way a decompiled body can. That is the floor. From
there each function is written out as plain Solidity, with the state variables declared on
the slots and bytes the code uses, and the file is built and checked again. A function whose
text the compiler refuses, or that does not do what the bytecode does, goes back to the
exact form. What is printed is the file that survives, after one longer comparison.

A helper that goes back does not take its callers with it. Its code is kept, block by
block as the exact form keeps it, behind a private function with the header its text would
have had. That function lays out the machine's stack as a call to the helper finds it, runs
the code until it jumps back, and hands on what the code left. The code runs on the file's
own memory, so a place in memory a caller hands it is the place it reads. Only its stack
is elsewhere, at a fixed place sixteen megabytes up, which costs more gas to reach than a
block holds. A function that calls such a helper stays text and is compared like any
other. What the comparison then shows is that its own text is right. The text of the
helper it calls is not what ran, so the summary says how many helpers are kept as code.
A helper that asks how much memory is in use cannot be kept this way, as the file uses
memory of its own, and it takes its callers with it as before. A function that is
compared and differs is tried once more with the helpers it calls kept as code, in case
the fault was in one of them. Where that does not help, those helpers are text again.

A function no signature is known for is written out and compared as well. It has no header
that would hash to its selector, so the checked file gives it one under the name its
selector has, `func_6a627842(address)`, with the types its code shows. Built that way it
answers a selector of its own, and the comparison calls the original under the real
selector and the file under that one. A function that reads its own selector or the whole
call data then differs, and goes back to the exact form.

What Solidity has a word for is written with it. A failure reason longer than a word is
one string, whether the code copies it out of itself or stores it a word at a time. A
call to another contract is a low-level call that gives back a flag and the answer, and a
failure handed on from one is two lines of assembly, as authors write it. An event known
only by its first topic cannot be declared by a name, so it is declared anonymous with the
topic as its first indexed value. A write to memory that nothing reads any more, because
the event, call or return it fed is shown by what it means, is left out. A few things
Solidity has no word for go through a small private function added at the end of the
contract: a word of a call's answer, its length, a panic with its code, a failure whose
error has no known name, and a string taken as the place it lies at, which is how a helper
written for older compilers receives a reason. An error whose signature is known is declared
and failed with by name. Arithmetic the code does not test for overflow is put in an
`unchecked` block, one statement at a time.

A struct a function keeps in memory for itself is written as a struct in memory again, with
its words as fields. A struct of one word, which older code hands from helper to helper by
its address, is handed over as the word, in every helper and caller at once. Old code gives
a call a fixed stretch of memory to answer into and reads the answer from there: the file
keeps the answer the call gave and reads that. Where the code goes on to hash that stretch,
copy it, send it in another call or read it at the top of a loop before the call runs
again, the file also copies the answer into memory, so what is read there is what the call
gave. A value is declared in the block that gives
it, where everything that reads it lies in that block, and at the top of the function
otherwise.

A compiler reaches sixteen values on its stack and refuses a function that needs more at
once. Where it refuses one, the values the function declares are moved into one struct in
memory, as an author would do, and the function is tried again. This is done only in the
checked file and only for a function the compiler refused. The file `decompile` prints
keeps plain local values.

Memory a function builds data in is written the way the code uses it. The code takes a block
by moving the start of free memory past it. The file does the same through two small
functions, names the block, and writes and reads it a word or a stretch at a time through
others. A new array, a text handed to a helper and an array returned from memory are plain
Solidity that way, and what a function returns from memory comes back as an array or as
bytes, whichever the code made. Where the code writes first and takes after, the file takes
first, so that nothing a compiler puts in memory between two lines lands in the block. Data
the code lays out by hand for a call, with a `bytes` or a `string` in it, is written into
free memory and taken as the call is made, and only where nothing between the first write
and the call could make the compiler use that memory. An argument of type `bytes`, `string`
or array that an older compiler copies into memory before the function's own code runs is
declared as held in memory, so the compiler makes the copy, and the place the code knows it
by is the argument's own. A block the code writes in free memory and never takes, to hash
it, log it or make a contract from it, is named where it is first written, and one the code
takes only once it has written it is named there too and taken where the code takes it. Both
hold only where every line in between leaves free memory alone, a helper of the contract
included, and where no memory was taken before without a block to name it by. The file is
checked for all this: a block named on some way that does not pass its taking, or data laid
out with anything in between, is put back in a notation no compiler reads, so the function
fails to build and stays exact.

Code a contract copies out of itself is the same in every call, and a file built from the
text has other code at that place. So the bytes are written out a word at a time: the
creation code of a contract the code makes is laid in memory that way, the values it is
made with are put after it, and the contract is made from where it lies. Code that tells one
failure of a call from another reads the first four bytes of what came back through the
first word of memory, which a compiler uses for its own work. The copy and the read are one
call there that nothing can come between.

A compiler that knows where free memory starts folds that start into its sums, and the code
it writes through the IR names places in memory by number: `160` for the first word of an
array, `(i << 5) + 160` for an item. No block can be named in such code. A function refused
for that is written once more with the numbers kept as they are. That says what the code
says only in a file whose memory holds the same as the code's at every line, and that is
checked without a compiler: the function is entered from outside with nothing in memory,
its header copies no argument into memory and makes room for nothing it gives back, and
every line only takes, writes and reads memory through calls that do just that, with no
encoding, no call out and no value of its own in memory. A function that fails any of it is
kept as code.

Two things keep a block out of the text even where its lines leave free memory alone. A
place worked out from the call alone, such as `mstore(calldataload(4), x)`, may be any
place: in a block the text names elsewhere, or among the words a compiler keeps for itself.
It is printed as `anywhere(...)`, a name no file declares, so the function stays exact
unless its second text with the numbers kept stands. And a loop that takes memory moves
free memory on every round, so a place the code read as its start before the loop can lie
inside what a later round took. A function with such a loop names no block that was never
taken and drops none of its writes.

A place the code works out from where free memory started is taken to lie apart from
every block taken later. That holds while free memory still starts there, and for a block
the code took on every way to the line. Where neither holds, a block taken since may lie
on the place: the code reads the start, takes a block on one side of a branch only, and
then writes or reads at the old start. A function that reaches such a place is kept as
code.

A header holds a call to the length of its arguments and each argument to its type, and
takes no ether unless it says so, all before the body runs. The text leaves those tests
out as the compiler's own only where the code makes them the same way: the length among
its first tests and for the same length, each narrow argument held to its type by the
code itself or by a helper that does nothing but decode, or held under a number its type
can hold among the first tests, as an enum is, and the value tested on every
way through that ends other than by failing with nothing said. A function that does not
is kept as code, or is `payable` with its own test left in. Code from before 0.8 and
Vyper do these their own way and are compared on the calls a caller would make.

An event the code logs in two layouts under one first topic, as a contract that is both
kinds of token logs `Transfer`, cannot be declared twice: the two differ only in which
values are indexed, which is one event to a compiler. It is declared once, and the
functions that log it are kept as code.

An argument that is a tuple gets a struct declared for it, `Tuple1`, and the header takes the
struct from the call data. The body reads the parts where the code reads them. A header
holds every argument to its type before anything else happens, so a function nobody named
gets a narrow type for an argument only where it holds the argument to that type itself, or
through a helper that does nothing but decode. A part of a struct in the call data is tested
where the code first reads it, after the function may have failed for something else, and
stays a whole word in the header.

A struct of fixed parts lies in the head of the call part by part, and is one argument all
the same: taken apart into arguments of their own, the parts would give the header another
selector. What follows the struct lies that many words further on. A test the code makes
on a part stays a line of the text, since no header makes it. A header's own test is left
out only for a word the header gives the type the test holds it to.

A function nobody named goes by a name made from its selector, and built under that name
it answers another selector. A read of one word of the call data that may reach the first
four bytes is given the four the code saw: the file knows, for each such function, the
selector its header answers and the one its code did. A function that reads its selector
by name, copies the call data or takes it whole is kept as code.

Where the code tests that a new block fits before it takes it, or writes a block before it
takes it, the file takes the block first and makes the test and the writes after. That is
done only where the lines between do nothing else and the end of the block is known as they
start.

A slot the code works out as it runs, with no variable a file could declare for it, is read
and written through two small functions that go to the slot as the code does. A slot in
transient storage is as well.

Vyper keeps every value at a fixed place in memory, and keeps nothing where Solidity keeps
the start of free memory. The file `decompile` prints shows those places as values,
`loc_140`. The checked file keeps the memory as it is. Every place is moved up by 128
bytes, past the words a Solidity compiler keeps for itself. A function that is called from
outside first moves the start of free memory past all of it, so what the compiler puts in
memory lands behind. A mapping in Vyper hashes the key after the slot, where a mapping a
Solidity file declares hashes it before, so a Vyper mapping is read and written at the
hash the code takes. The end of the memory the code uses is taken to be the highest fixed
place the text names plus 64 kB. Code that reached past that through a place it works out
as it runs would be written over by the compiler's data, and the comparison shows that
only on a call that does it.

Code reads itself for the values it was deployed with. What it reads is the bytes the file
was made from. A read at a fixed place is written as the number that stands there, and a
read at a place worked out as the code runs goes to a copy of those bytes kept in the file.

Where the compiler refuses a value because it has another type than the place it is put
in, the file states the conversion the compiler names and asks again, up to 24 times for
one draft. Each conversion is the same word read another way, such as an address as a
number, or the cut to fewer bytes that a store to a narrower variable makes. A signed
number against an unsigned one is left alone, as stating it another way would make it
another test. The same is done where the compiler finds that a function reads or writes
state its header said it does not, or reads the ether sent to a function whose header
takes none: the header is corrected to what the compiler names. A header that now takes
ether where the original refuses it shows in the comparison. A function the compiler
still refuses goes back to the exact form.

Vyper keeps every variable in a slot of its own and reads, writes and returns the whole
word, whatever the type. The checked file of Vyper code declares each such variable a
word, and each value a function gives back, so nothing is cut on the way in or out. A
division is the machine's, where a division by nothing gives nothing, and a place in a
list is the slot the code goes to, since the code tests the place itself. A stretch of
memory the code logs as it lies is logged as it lies.

Arithmetic the code does not test, inside a line that also has arithmetic it does test,
is worked out on a line of its own just before, in an `unchecked` block, and the line reads
the result. That is done only where the line works everything out whichever way it goes.

A compiler before 0.8 copies every `bytes` argument into memory before the function's own
code runs. The first lands at a fixed place. Each later one lands behind it, at a place
worked out from the lengths. The file declares each as held in memory, the compiler makes
the copies, and the place the code worked out is the argument itself. Data a function
lays out by hand to give back or to fail with is written into free memory the same way
data for a call is.

The compiler gives no place for an error in code it writes itself, as for a call with
more values than it can reach. The function behind it is found by leaving out half of the
functions at a time.

A function that only returns one variable is not written at all: the variable is declared
`public` under the function's name, as an author would have, and the compiler writes the
function. When every function of a contract is plain, its fallback is written out too and
the exact block is dropped, which leaves a file with no assembly in it. The WETH contract
comes out that way, in 94 lines.

A function that keeps its exact form but whose arguments the compiler would decode
differently from the original, as code from before solc 0.8 does, is left out of the named
functions and answers through `fallback`.

A plain function from a contract built before solc 0.8 cannot match the original on every
input, because the file is written for a current compiler: that compiler refuses an argument
wider than its type where the old one cut it, and names its own failures with a panic code
where the old one gave no data. Such a function is compared on well-formed calls, and two
built-in failures count as the same failure. Two failures with the same reason text count as
the same too, whatever lies after the text inside its last word: old code copies a text a
word at a time and leaves there what memory held before. A run in which another contract answers with
fewer bytes than the old code gave it room for is left out as well: past the end of a
short answer that code reads whatever its compiler had left in memory, which no source
says. `evmdec check --loose` makes the same comparison. A contract built with solc 0.8 is
compared with no such allowance.

`./corpus/exact_all.sh` runs this over a directory. All 22 corpus contracts compile and
compare equal on every function, solc 0.4 to 0.8 and Vyper, and so do the 17 regression, 30
vulnerable and 5 source fixtures in `testdata`: 74 of 74. Those contracts answer 1,972
functions between them. With the short list of names the tests use
(`testdata/signatures.txt`, about 1,300 signatures) and no index installed,
the files declare 981 of them by name, and 953 of the 981 are plain Solidity: all 11 of
WETH, 29 of 29 in USDT, 26 of 26 in the Uniswap V2 pair, 24 of 24 in the Uniswap V2
router, 5 of 5 in the USDC proxy, 48 of 48 in USDC, 45 of 45 in Compound cETH. Another
804 functions that no signature of that list names are plain Solidity under the name of
their selector. That is 1,757 of the 1,972 written out and compared equal, and 38 of the
74 files have every function written out. In many of the files the functions written out
call helpers that are kept as code. The comparison shows that a function's own text is
right, not the text of such a helper. The rest answer in their exact
form: some take a struct, some are decoded differently by a current compiler than by the
original, and some use memory in a way the file does not yet write.
Over all 74 contracts the comparison reaches 19,477 of 33,748 branch outcomes, 57.7%, and
589 of the 2,046 results are unproven: equal on every call made, with no call that returned.

With the full signature index installed (see below) a run declared 1,617 of the 1,972 by
name and 1,030 of those were plain Solidity. That run was made before calls by name,
modifiers and the other rules of the list above were added, and has not been repeated with
them. USDT, the BEC token and the BOB pool then come out with no exact block at all, as
WETH does without it.

A function that is called from outside goes back to the exact form for the first thing
the compiler or the comparison finds wrong with its own text. Counted by that first thing
over the 74 contracts, for the 215 such functions the run could put a cause to: 65 were
built and did not do what the bytecode does on some call, 60 name something the file does
not declare, most of them the size of memory, which older MakerDAO code logs by, or a
block of memory the function never takes, 39 need more values at once than a compiler can
reach even with their values in a struct, 21 have a value of a type no conversion makes
right, 19 copy data into memory the file does not own, which is printed in a notation no
compiler reads, and 11 keep a jump the printer could not turn into a loop or a branch.
The compiler stops at the first line it cannot read, so a function counted under one of
these may fail for another once that one is solved.

On the WETH file, 52 of 55 single changes to an operator, a check or an event are caught, and
the other three change a value nothing reads. On the plain part of the USDT file, 66 of 80
are caught. Two of the other 14 remove a test of the call data's length that the compiler
now makes itself. The rest sit on paths that need several stored values to line up at
once, a fee that is not zero or an upgrade to a contract that holds no code, which the
drawn runs rarely reach. A change there would get past the check, so the check stays
evidence. On the MiniMe token file, whose plain part lays the data of a call out in memory,
45 of 57 are caught. The other 12 change a value nothing observes, or need the contract
that is called to answer in one particular way.

### Decompiler against verified source

Fresh verified contracts are fetched, decompiled from bytecode, and compared with their
source function by function on six points: storage, control flow, calls, transfers, access
checks and reverts. A function matches only when all six agree.

| batch | contracts | functions that match |
|---|---|---|
| first, as found | 14 (solc 0.4.24 to 0.8.30, via-IR, five proxies, one diamond) | 65 of 99 |
| first, after ten causes were fixed | the same 14 | 73 of 99 |
| second, fresh | 8 (Vyper 0.2.8 and 0.4.3, solc 0.4.21 to 0.8.36, a beacon proxy) | 55 of 83 |
| both, after a second round of fixes | all 22 | 136 of 182, no regressions |
| both, after a third round of fixes | all 22 | 157 of 182, 4 regressions from one cause |
| both, after a fourth round of fixes | all 22 | 179 of 182, no regressions |
| third, fresh, as found | 8 (Vyper 0.2.4 and 0.3.10, solc 0.4.24 to 0.8.23, via-IR, optimizer off, a proxy) | 51 of 89 |
| first and second, after a fifth round of fixes | all 22 | 180 of 182, no regressions |
| third, after the fifth round | the same 8 | 77 of 89, no regressions |
| fourth, fresh, as found | 8 (Vyper 0.3.7, solc 0.4.24, 0.6.12, 0.7.6, 0.8.7 optimizer off, 0.8.24 and 0.8.26 via-IR, a proxy) | 64 of 89 |
| first and second, after a sixth round of fixes | all 22 | 180 of 182, 2 regressions found by the check and fixed |
| third, after the sixth round | the same 8 | 77 of 89, no regressions |
| fourth, after the sixth round | the same 8 | 78 of 89 |
| first and second, after a seventh round of fixes | all 22 | 179 of 182, one verdict made stricter |
| third, after the seventh round | the same 8 | 77 of 89, no change |
| fourth, after the seventh round | the same 8 | 80 of 89, no regressions |
| fifth, fresh, as found | 8 (Vyper 0.4.3 and 0.3.7, solc 0.5.7, 0.7.6, 0.8.19 optimizer off, 0.8.21 and 0.8.17 via-IR, a diamond) | 51 of 86 |
| sixth, fresh, as found | 8 (Vyper 0.3.10, solc 0.4.14 optimizer off, 0.6.11, 0.7.1, 0.8.19, 0.8.21, 0.8.26 via-IR, a deployer) | 38 of 96 |

The number that says where the decompiler stands is the one measured on contracts it had
never been checked on: 57% in the third batch as found, 72% in the fourth, 59% in the
fifth and 40% in the sixth. Over the 38 contracts it was fixed against it is 336 of 360, 93.3%, after the seventh
round. The target is 95 to 99% on both, and neither is met. Every function of every contract
is found with the right selector, and the block oracle passes every one: it checks lifting,
and these faults are made after it, in inlining, typing and printing. Each mismatch is traced
to a cause in the decompiler, and each cause gets a general fix and a test.

One contract of the fifth batch, a Uniswap V3 pool, runs the same code as a pool in the
second batch apart from a few fixed values, so it is not fresh. Without it the fifth batch
is 43 of 74, 58.1%. The fifth batch was also judged more strictly on one point: a helper
parameter declared narrower than the full word it is passed, which read as Solidity would cut
the value, counts as wrong there. The earlier batches let that pass where the body used the
full value, so their numbers would be lower on that reading.

Open after the seventh round, wrong output in 15 functions of the 38 and 35 of the fifth
batch, from these causes: a word saved before a store that partly overlaps it printed after
that store (Seaport 9, and one function elsewhere), helper parameters typed narrower than the
words they are passed (about 10), a value kept on the stack and a fresh read of the same slot
after a call given one name, so a re-entry check prints as always true (9), a memory store
printed at the wrong free-memory offset (7), Vyper 0.4 zero-fills of memory dropped (2), an
address argument in packed call data printed 20 bytes wide (1), and the Vyper 0.2 save and
restore around internal calls (4). Unclear in 10: calls whose arguments a helper encodes. An
eighth round of fixes is being made against these.

## Quick start

```sh
cargo build --release

./target/release/evmdec decompile 0xdAC17F958D2ee523a2206206994597C13D831ec7
./target/release/evmdec decompile 0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48 --chain mainnet
./target/release/evmdec decompile 0x... --chain arbitrum --rpc https://my.node/
./target/release/evmdec decompile TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6t
./target/release/evmdec decompile 0x... --depth 1

solc --bin MyContract.sol | tail -1 > my.hex
./target/release/evmdec decompile my.hex
./target/release/evmdec sigs 0xa9059cbb
./target/release/evmdec disasm my.hex
./target/release/evmdec verify my.hex --runs 8
./target/release/evmdec check my.hex MyContract.sol
./target/release/evmdec decompile my.hex > My.sol
./target/release/evmdec decompile --exact my.hex > Builds.sol

PORT=8080 ./target/release/evmdec-server
```

The compiler release is pinned in `rust-toolchain.toml`; rustup installs it on the first build.

Chains: mainnet, sepolia, arbitrum, optimism, base, polygon, bsc, avalanche, gnosis, fantom,
linea, scroll, blast, pulsechain, classic, opbnb, unichain, sonic, cronos, mantle, mode, celo,
sei, robinhood, tron, tron-nile, tron-shasta. zkSync Era is not listed: its nodes return code for a different
machine, which would be decompiled as if it were EVM bytecode. Public endpoints are tried in order; an endpoint that
returns empty code or zero storage falls through to the next.

Docker: `docker build -t evmdec . && docker run -p 8080:8080 evmdec`. The image builds the full
signature index in its own stage; `--build-arg SIGS=0` skips it, and the names are then
asked for online.

### Tron

Tron runs the EVM with sixteen instructions of its own, for the tokens and the stake the
chain itself keeps, and its contracts are decompiled like any other. An address is taken as
Tron writes it, `T...` or `41` and forty hex digits, and is then looked up on Tron whatever
chain was named, since no other chain writes an address so. The web app shows every address
of a Tron answer in the `T...` form.

Code is read with Tron's instructions when it comes from Tron, and for a file of bytecode
when it has the test Tron's compiler writes at the head of a function that takes no tokens.
On the EVM the same bytes end a block, so other code is read as before. What the
instructions do is said in the words Tron's Solidity has:

- `msg.tokenvalue` and `msg.tokenid` for the tokens that came with a call, and
  `to.call{tokenValue: v, tokenId: id}(...)` for a call that sends some.
- `account.isContract` and `account.tokenBalance(id)`.
- `freezebalancev2`, `unfreezebalancev2`, `cancelallunfreezev2`, `withdrawexpireunfreeze`,
  `withdrawreward`, `vote`, and on an account `delegateResource`, `unDelegateResource`,
  `freeze`, `unfreeze` and `freezeExpireTime`.
- A call to one of Tron's built-in contracts names it in a comment, such as
  `// getChainParameter`, and is not followed as a contract the code calls.

A function that takes no tokens says so in its header as it does of ether, and the test for
it has no line of its own. The block oracle runs on Tron code too: on the four contracts in
`testdata/tron` it finds no block that differs.

`decompile --exact` and `check` build the printed file with solc, which has none of these
words. A function that uses one is kept as its code there, and that code cannot be built
either, so for Tron the plain text is the form to read.

### Full signature index

The whole public database, 10.7 million function, event and error signatures from
Sourcify's export, installs as one local file:

```sh
pip install pyarrow numpy
python3 corpus/build_sigs.py --out sigs.idx
sudo install -D sigs.idx /var/lib/evmdec/sigs.idx
```

The index is a sorted table searched in place with positional reads, so nothing is loaded at
start-up and a lookup costs microseconds. `evmdec sigs` shows which index is in use, and the
server prints the same at start-up.

With no index installed the program asks `api.4byte.sourcify.dev` for the names of the
selectors and topics one contract holds, and `4byte.directory` for a few it did not find
there. It asks at most 200 of each for one contract, keeps the answers while it runs, and
takes a name only when its own hash gives the number asked for. With an index installed it
asks nothing. `--no-sigs` uses neither. What has no name anywhere prints as
`func_<selector>`.

`EVMDEC_SIGS` can also point at a plain text file with one signature to a line, such as
the functions and events of a project's own contracts.

### Web app and API

The server serves a single-page UI: a title block, the function index, the code, a band of
the contracts that were followed (each one opens in place), and tabs for storage and events,
the call graph and disassembly. The Report tab and the Analyzer column hold the place
of the security analyzer, which is coming later. The call graph says how each contract was
reached (which contract calls it, how, and how many calls away) and lists the call targets
that were seen and not fetched, each with its reason. Results are linkable as `/?chain=mainnet&address=0x...`. The page meets
WCAG 2.2 AA on both colour schemes and runs no third-party scripts.

A proxy with one implementation opens on the implementation, which is the code a reader
came for. The band then offers the proxy's own code and any library or linked contract,
each named for what it is. A contract made of several parts, such as a diamond, opens with
all parts as one contract and offers each part beside it.

The code the page shows is the [Solidity file](#solidity-file) in the form it is first
written: a licence line, a `pragma`, the state variables on their slots, the events and
every function as plain Solidity, with a function no signature names written under the name
of its selector. The server runs no compiler, so this text is not checked. A function a
compiler would refuse, or that does not do what the bytecode does, is still in it as it was
written. The command line prints the same text.

```
POST /v1/decompile       {"address": "0x...", "chainid": 1}  or  {"bytecode": "0x..."}
                         optional: "depth": 0..5, "no_follow_proxy": true, "full": true
GET  /v1/address/{chainid}/{address}
GET  /v1/chains          every chain with its name and id
GET  /v1                 the API described as JSON, for a program to read
GET  /api/status         {"signature_index": 10780428}, or 0 when no index is installed
GET  /healthz
```

```sh
curl -X POST https://evm.soldec.xyz/v1/decompile \
  -H 'content-type: application/json' \
  -d '{"address": "0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48", "chainid": 1}'
```

A chain is named by its number: `1` for Ethereum, `56` for BNB Chain, and so on. The answer
is short and reads the same for a person and for a program:

```json
{
  "address": "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48",
  "chainid": 1,
  "summary": "ZeppelinOS proxy. Implementation at 0x4350...02dd. 1 linked contract followed.",
  "contracts": [
    {
      "role": "implementation",
      "address": "0x43506849d7c04f9138d1a2050bbf3a0c054402dd",
      "compiler": "solc 0.6.12",
      "source": "// SPDX-License-Identifier: UNLICENSED\npragma solidity ...",
      "functions": [
        { "name": "name", "selector": "0x06fdde03", "signature": "name()", "mutability": "view" }
      ],
      "storage": [ { "name": "owner", "slot": "0x0", "type": "address" } ]
    },
    { "role": "proxy", "address": "0xa0b8...eb48", "...": "the same fields" },
    {
      "role": "library",
      "address": "0x800c32eaa2a6c93cf4cb51794450ed77fbfbb172",
      "reached_from": "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48",
      "reached_how": "library, run in the caller's storage",
      "...": "the same fields"
    }
  ],
  "not_fetched": [],
  "checked": false
}
```

Every contract is in the one list `contracts`, each in the same shape, with the one a reader
came for first: for a proxy that is the implementation. `role` is one of `contract`, `proxy`,
`implementation`, `diamond`, `facet`, `library` and `linked`. `functions` are the ones that
can be called from outside. `not_fetched` lists what was seen and not fetched, with the
reason. `checked` is always `false`: the source is not compiled or run before it is sent.
For USDC this answer is 77 kB. `"full": true` gives everything the decompiler has instead,
with the disassembly and every function's details, which is 636 kB for the same contract.
`depth` is the number of call edges to follow (default 5, at most 5, 0 for none).

Everyone who calls `/v1/decompile` or `/v1/address` draws on one shared pool of 5,000
requests a day, which is full again at 00:00 UTC. Every answer says where the pool stands
in `x-ratelimit-limit`, `x-ratelimit-remaining` and `x-ratelimit-reset` (the second the
pool refills, in Unix time). When the pool is empty the answer is `429` with `retry-after`
in seconds. A refusal is JSON of the form `{"error": "..."}`, and a request refused for
what it asked takes nothing from the pool. The website decompiles through an address of its
own, `/api/decompile`, which answers only the page and takes nothing from the pool, so the
site keeps working when the pool is empty.

Requests are bounded: four decompilations in flight, four minutes each, sixteen more
waiting. One request makes at most 4,000 calls to remote nodes in at most 240 seconds, and
code over 1 MiB is refused.

### Configuration

| variable | effect |
|---|---|
| `EVMDEC_RPC_URL` | comma-separated JSON-RPC endpoints, used in place of the public list. The chain asked for has to be the chain they serve; a request for another chain is refused |
| `EVMDEC_API_DAILY` | requests a day the public API answers in all, shared by every caller (default 5000). The count is kept in memory, so a restart fills the pool again |
| `EVMDEC_SIGS` | path of the signature index, or of a text file with one signature to a line; empty means none is installed. Default search: `./sigs.idx`, next to the binary, `/var/lib/evmdec/sigs.idx`, `~/.evmdec/sigs.idx` |
| `EVMDEC_TIMING` | print the time spent in each stage |
| `SOLC`, `EVMDEC_SOLC_DIR` | a compiler binary for `check` and the checked file of the tests to use as it is, and where downloaded compilers are kept (default `~/.cache/evmdec/solc`). A download is the build for the machine's processor, x86-64 or ARM64, and is checked against the hash its list gives. The ARM64 builds start at 0.8.31, so there a contract built with an older 0.8 compiler gets its file under the pragma any current compiler takes |
| `PORT` | listening port of the server, default 8080 |

## Development

```sh
cargo fmt --all
cargo clippy --workspace --all-targets --all-features
cargo test --workspace
python3 corpus/bench.py
RUNS=8 ./corpus/verify_all.sh
DIR=testdata/tron RUNS=8 ./corpus/verify_all.sh
./corpus/exact_all.sh
```

The Rust crates follow Google's Rust style guide with `rustfmt.toml` as committed, and clippy
is kept at zero warnings. Comments are few and only say why. There are no documentation
comments. `.claude/agents/rust-style-reviewer.md` reviews a change against the guide. See
`CONTRIBUTING.md` for the comment rules.

## Known limitations

- Memory accesses through different symbolic bases are assumed not to alias. This holds for
  compiler output; a hand-written contract that relies on aliasing decompiles imprecisely, and
  the oracle reports such states as inconclusive rather than hiding them. The printed file
  keeps as code a function that goes back to an old start of free memory, and takes the
  code to move that start only upwards.
- A function nobody named is written under a name made from its selector. It is kept as
  code where it reads its selector by name, copies the call data or takes it whole.
- Internal functions the code does not characterise keep the name `func_<pc>`, and parameters
  nothing narrows are `uint256`. Names inferred from roles describe what the code does, not
  what the author called it.
- A payload assembled with dynamic data the lifter does not follow prints its selector and
  leading arguments, then `...`; one with no known head prints as a memory range.
- Vyper internal calls pass arguments through fixed memory, so some values in Vyper output
  print as `mem[0x...]` reads.

## License

MIT, see `LICENSE`.
