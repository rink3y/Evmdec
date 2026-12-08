Runtime code of contracts on Tron mainnet, as `eth_getCode` gave it. Each has
instructions the EVM does not have.

| File | Address | What it has |
|---|---|---|
| `usdd.hex` | `TPYmHEhy5n8TCEfYGqW2rPxsghSfzghPDn` | reads the tokens sent with a call, and sends tokens with one |
| `strx.hex` | `TUAV6ZSCXtF8KVvDKSeVmAbJEovTBf4HtG` | stakes, votes and withdraws, and calls Tron's built-in contracts |
| `sunpump.hex` | `TTfvyrAz86hbZk5iDpKD78pqLGgi8C7AAw` | built with Tron's solc 0.8, one token guard for all functions |
| `wtrx.hex` | `TNUC9Qb1rRpS5CbWLmNMxXBjyFoydXjWFR` | built with Tron's solc 0.4, a token guard in each function |
