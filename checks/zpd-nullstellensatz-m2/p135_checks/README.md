# P135 exact finite checks and certificates

Exact finite checks for the P135 Lean modules on `zpd-nullstellensatz-m2` v3.
They verify permutation-distance identities, one small `F2` bilinear
obstruction, one single-cycle gadget through degree 8, two multi-cycle
obstructions, an exhaustive `S10` separator normalization, an exhaustive
top-cube separator certificate over all `10!` words, and three abstract
label/run-pattern obstructions. They are finite evidence only; they are not a
proof of `PartitionLemma`, `DepthFourPartitionProperty`, the uniform-target
separator over general configurations, or `thm:source`.

## Dependencies

Python 3 standard library and `g++` with C++17 support (tested with `g++ -O3
-std=c++17 -Wall -Wextra -pedantic`), plus `sha256sum`. No Lean, SymPy or
third-party Python packages are needed. The top-cube check enumerates all
`10! = 3,628,800` permutations and takes about 30 seconds.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command checks `SHA256SUMS`, then:

- `p135_cycle_lens_check.py` checks 42 shortenings of cycles of lengths 3 to 9
  and 117 aligned two-block products, including transpositions and
  three-cycles, and prints `P135 CYCLE-LENS EXACT CHECKS OK`;
- `p135_tensor_obstruction.py` checks an `F2` bilinear example whose simple
  tensor zeros are preserved by `B` while one finite relation is not, and
  prints `TENSOR OBSTRUCTION CHECK OK`;
- `p135_single_cycle_check.py` checks 28 single-cycle gadget cases through
  degree 8 and 77 exact symbolic word certificates, and prints
  `SINGLE-CYCLE GADGET OK`;
- `p135_multi_cycle_counterexamples.py` checks the shared-boundary
  counterexample and the disjoint-interval dimension obstruction, and prints
  `SHARED-BOUNDARY COUNTEREXAMPLE OK`;
- `p135_topcube_check.sh` compiles and runs
  `p135_topcube/CubeSeparatorCertificate.cpp`, which enumerates all `10!`
  words for the canonical set pair `A = {0,1,2,3}`, `T = {0,2,4,6,8}`, verifies
  all 5,400 eligible top cubes and 1,209,600 residual-run words, and prints
  `CUBE SEPARATOR CERTIFICATE OK`;
- `p135_separator_transport_check.py` checks all 25,200 `(4,5,2)` set pairs
  and constructs an explicit `S10` transport for each, printing
  `P135 SEPARATOR NORMALIZATION OK`;
- `p135_pattern_obstructions.py` checks the abstract label/run-pattern
  obstructions (102 disjoint maximal-run pairs, the all-six-intersection-two
  restriction, and the 32-word top cube), and prints `PATTERN OBSTRUCTIONS OK`.

These checks are a standalone archive; their Python and C++ sources are not
part of the Lean library in `lean/`. The Lean modules they support are
`PaperNullstellensatzM2CycleLens`, `PaperNullstellensatzM2CycleLensMinimalPair`,
`PaperNullstellensatzM2MinimalSupportAudit`,
`PaperNullstellensatzM2ThreeCubeCommonMatching`,
`PaperNullstellensatzM2ThreeCubeGeneral`,
`PaperNullstellensatzM2NonzeroFourElimination`,
`PaperNullstellensatzM2TensorZeroTotal`,
`PaperNullstellensatzM2SimpleFourCycle` and
`PaperNullstellensatzM2UniformTarget`.
