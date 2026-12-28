# P129 endpoint-parity and limitation certificates

Exact finite certificates for the P129 Lean report on `zpd-nullstellensatz-m2` v3
(`results/p129-lean-nullstellensatz-m2.md` is not part of this repository).
They delimit the remaining split-two shortcut: they are not a proof of
`PartitionLemma` or `thm:source` and claim no counterexample to either.

## Dependencies

Python 3 (standard library only: `json`, `itertools`, `random`, `argparse`,
`collections`, `time`). No Lean, SymPy or third-party packages are needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:
- `verify_parity_certificate.py` reconstructs the 96-word signed-cube vector
  from `parity_invariant_configuration.json`, verifies it lies in
  `LowMarginKernel` at level 4, checks the six singleton detecting parity
  blocks and minimal detected five-sets, and computes the full `PartitionProp`
  system rank 459 / nullity 1 over F2, F3, F5 and F7;
- `parity_position_census.py` exhausts all 35 normalized maximal-even-run
  split-two label patterns and prints `PARITY POSITION CENSUS OK`.

The original search programs `mixed_parity_invariant.py`,
`p128_q5_partition_search.py`, `p128_q5_prime_search.py` and
`p128_q5_mixed_graph_search.py` are included for reproduction of the
certificate and its context. This check is a standalone archive and is not
part of the Lean library in `lean/`.
