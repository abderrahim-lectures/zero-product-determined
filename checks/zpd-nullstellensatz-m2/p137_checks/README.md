# P137 exact finite checks

Exact finite checks for the P137 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify the abstract self-dual four-set patterns, an `F3` long
common-matching obstruction, ten two-cycle connector cases through total
degree 8, 256 coordinate-fiber relations in the `F2` obstruction, and a
rank-two non-pure two-path relation. They are finite evidence only; they are
not a proof of `TargetMinimalFourExclusion`, the zero-total tensor-kernel
upgrade or `thm:source`.

## Dependencies

Python 3 standard library and `sha256sum`. No Lean, SymPy or third-party
Python packages are needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:

- `p137_pattern_obstruction.py` enumerates the self-dual target-minimal
  four-set patterns under the current set and scalar rules and prints
  `ABSTRACT SELF-DUAL PATTERNS {4: 1107, 5: 1512} TOTAL 2619`;
- `p137_repeated_matching_obstruction.py` checks a 32-support sum of four
  depth-three cubes over `F3` with no detected set of size at most 3 and two
  distinct label matchings, and prints `LONG COMMON-MATCHING OBSTRUCTION OK`;
- `p137_two_cycle_check.py` checks ten disjoint-connector two-cycle cases
  through total degree 8 with 78 exact symbolic word certificates, and prints
  `TWO-CYCLE DISJOINT CONNECTOR OK` and a second-transposition
  counterexample;
- `p137_tensor_fiber_check.py` checks all 256 coordinate-fiber relations in
  the P135 `F2` obstruction and the cross-fiber relation;
- `p137_word_orthogonal_check.py` checks the two-path `M3` example: four
  mixed-word certificates, nine coefficient pairs and a rank-two tensor
  difference.

These checks are a standalone archive; their Python sources are not part of
the Lean library in `lean/`. The Lean modules they support are
`PaperNullstellensatzM2ConstructiveSeparator`,
`PaperNullstellensatzM2SeparatorAssembly`,
`PaperNullstellensatzM2UniformTargetClosed`,
`PaperNullstellensatzM2SeparatorBridge`,
`PaperNullstellensatzM2SeparatorTransport`,
`PaperNullstellensatzM2RepeatedMatching`,
`PaperNullstellensatzM2TwoCycleJoin`,
`PaperNullstellensatzM2SupportFiberAudit`,
`PaperNullstellensatzM2TensorFiberRelations` and
`PaperNullstellensatzM2WordOrthogonalRelations`.
