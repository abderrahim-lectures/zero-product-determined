# P138 exact finite checks

Exact finite checks for the P138 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify three certificates (joint private positions, aggregate mixed-sum
relations, and the target-four common-cover obstruction), an explicit five-cube
`F2` counterexample to the unrestricted `SupportedMinimalConnected` reduction,
and an exhaustive depth-four parity-separator census. They are finite evidence
only; they do not prove `TargetMinimalFourExclusion`, `PartitionLemma`,
`paper_thm_source_statement` or any other open source statement.

## Dependencies

Python 3 standard library, a C++ compiler (`g++` with C++17 and C++20) and
`sha256sum`. No Lean, SymPy or third-party Python packages are needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then runs:

- `p138_joint_position_certificate.py`: the six-label joint-private survival
  certificate with block sums `(1,0,0)` over `F2`, `F3` and `F5`, and writes the
  exact data to `p138_joint_position_certificate.json`;
- `p138_mixed_sum_certificate.py`: four nonzero mixed words with zero aggregate
  over `F2`, non-pure tensor rank two, and a nonzero `K` rational certificate at
  source-range `(d,m) = (3,2)`;
- `p138_target_four_common_cover_certificate.py`: the `A,C,B,D` residual
  geometry with 18 union-path edges, 848 allowed subsets and 210 quadruples,
  and no independent four-set;
- `reproduce.sh`: the Python and packed-key C++ verifiers for the source-only
  `F2` `SupportedMinimalConnected` counterexample (support 32, 52 detected
  four-sets, 148 detected five-sets, no minimal five-set, supported-cover
  components `[50,1,1]` against short components `[52]`) and the exhaustive
  depth-four parity-separator check over all 3,628,800 words and 9,072,000
  eligible matching-word pairs; the fixed base orientation fails while another
  succeeds.
