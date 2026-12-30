# Check for zpd-nullstellensatz-m2

Exact certificate and standalone checker for the paper
*The Degree-Three Multilinear Nullstellensatz for Matrix Algebras and the Sharp Bound $N(2)=4$*.

## Dependencies

Python 3, SymPy and NumPy (checked with SymPy 1.14.0). No Lean or Mathlib is needed.
The checkers use only integer, symbolic and finite-field arithmetic.

## Reproduction

Run from this directory:

```bash
python3 p2_a13_n2_check.py
```

The command prints `ALL CERTIFICATES VERIFIED` and exits with code 0. It checks
the degree-three evaluation templates and the $M_1, M_2, M_3$ identities, the
exceptional plane $L$ and the separating zero triple, the degree-two and
degree-four witnesses, a $23 \times 23$ integer minor with determinant $-1$ for
$\operatorname{PI}_{2,4} = F s_4$, and an exhaustive check over $\mathbb{F}_2$.
The selected minor rows and columns are listed in `certificate.tsv`.

The degree-three theorem for every matrix size has a second checker.
Run from this directory:

```bash
python3 p10_a13_m3_check.py
```

The command prints `ALL CERTIFICATES VERIFIED` and exits with code 0. It checks
the block embedding of $M_2(F)$ in $M_3(F)$, the vanishing of
$\operatorname{PI}_{3,3}$, exhaustive tests over $\mathbb{F}_2$ and
$\mathbb{F}_3$, exact rational tests, special matrix families, and the
degree-four wall tests for $M_3(F)$.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean/`.

The degree-two and degree-four results have a third checker.
Run from this directory:

```bash
python3 p23_check.py
```

The command prints `ALL P23 CERTIFICATES VERIFIED` and exits with code 0. It checks the 24 words and the sign vector of the standard polynomial against the Lean module `lean/Research/Zpd/MultilinearNullstellensatzM2Deg4.lean`, rebuilds the 24x24 matrix-unit evaluation matrix, verifies the 23x23 integer minor of determinant -1 for $\operatorname{PI}_{2,4}=Fs_4$, and matches the 23 Lean evaluation rows to the selected certificate rows.

## P129 parity archive

The subdirectory `p129_parity/` holds the P129 endpoint-parity and 96-word
limitation certificates. Dependencies: Python 3 standard library only.
Run from that directory:

```bash
bash run_checks.sh
```

It verifies the 96-word signed-cube vector, the six minimal parity covers, the
full `PartitionProp` rank 459 / nullity 1 over F2, F3, F5 and F7, and the
35/35 split-two label-pattern census. These are limitation certificates, not a
proof of `PartitionLemma` or `thm:source`.

## P131 pattern census and depth-three certificates

The subdirectory `p131_certificates/` holds the P131 common-word pattern
census and depth-three nonvacuity certificates. Dependencies: Python 3
standard library only. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the 35 one-block and 102 ordered disjoint two-block patterns with
78 survivors, and the 52-word `F_2` depth-three vector with twelve detected
triples and one middle component `[42]`. These are limitation and nonvacuity
certificates, not a proof of `PartitionLemma` or `thm:source`.

## P134 transposition-distance and row-space checks

The subdirectory `p134_checks/` holds the P134 exact finite checks.
Dependencies: Python 3 standard library only. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the transposition-distance formula on all permutations of `S4`,
`S5` and `S6`, and reruns the exhaustive 16,383-cut `F2` row-space census at
`m = 6`, `d = 5`, `u = 4` with 0 failures. These are finite evidence only, not
a proof of `PartitionLemma` or `thm:source`.

## P135 cycle-lens, separator and tensor checks

The subdirectory `p135_checks/` holds the P135 exact finite checks.
Dependencies: Python 3 standard library and a C++17 compiler (`g++`). Run
from that directory:

```bash
bash run_checks.sh
```

It verifies 42 cycle-lens shortenings and 117 aligned products, an `F2`
simple-tensor obstruction, 28 single-cycle gadget cases through degree 8, two
multi-cycle obstructions, all 25,200 `(4,5,2)` separator-normalization set
pairs, the exhaustive 5,400-cube top-cube separator certificate over all `10!`
words, and the three abstract label/run-pattern obstructions. These are finite
evidence only, not a proof of `PartitionLemma`, the general uniform-target
separator or `thm:source`.

## P137 self-dual patterns, two-cycle and tensor-relation checks

The subdirectory `p137_checks/` holds the P137 exact finite checks.
Dependencies: Python 3 standard library only. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the 2,619 self-dual target-minimal four-set patterns (1,107 with
`|W| = 4` and 1,512 with `|W| = 5`), a 32-support `F3` four-cube long
common-matching obstruction, ten disjoint-connector two-cycle cases through
total degree 8 with 78 symbolic word certificates, all 256 coordinate-fiber
relations in the `F2` obstruction, and a rank-two non-pure two-path relation.
These are finite evidence only, not a proof of `TargetMinimalFourExclusion`,
the zero-total tensor-kernel upgrade or `thm:source`.


## P138 joint-position, mixed-sum, common-cover and source-only counterexample checks

The subdirectory `p138_checks/` holds the P138 exact finite checks.
Dependencies: Python 3 standard library, g++ (C++17 and C++20) and sha256sum.
Run from that directory:

```bash
bash run_checks.sh
```

It verifies the six-label joint-private certificate with block sums `(1,0,0)` over `F2`, `F3` and `F5`, the aggregate mixed-sum `F2` tensor-rank-two certificate and a nonzero-`K` rational certificate at source-range `(d,m) = (3,2)`, the `A,C,B,D` common-cover obstruction with 18 union-path edges and no independent four-set, an explicit five-cube `F2` source vector with supported-cover components `[50,1,1]` against short components `[52]` (refuting the unrestricted `SupportedMinimalConnected` reduction), and the exhaustive depth-four parity-separator census over all 3,628,800 words and 9,072,000 eligible matching-word pairs. These are finite evidence only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.

## P140 relation-space, auxiliary mixed-sum, separator and transposition checks

 The subdirectory `p140_checks/` holds the P140 exact finite checks.
Dependencies: Python 3 standard library, g++ (C++17) and sha256sum. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the nonconstant auxiliary mixed-sum `F2` certificate, the five-cube staircase relation-space computation (support 32, 15066 relation rows of rank 31, restricted target nullity one), the complete 185-declaration axiom audit, the exhaustive low-run separator search over 15 matchings and 9,072,000 eligible matching-word pairs, and the same-target-set complement obstruction. These are finite evidence only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.


## P142 minimal-union, finite-field support, Plücker, fixed-tail, three-cube, two-cycle and target-four strata checks

The subdirectory `p142_checks/` holds the P142 exact finite checks.
Dependencies: Python 3 standard library and sha256sum. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the finite-field support thresholds (`N=0..64`, `q=2..16`), the
two-fixed-label gadget over `F2` and `F3`, 1001 domino triples and all 295240
cube triples at `q=4`, the joined two-cycle 720-word evaluation with nine
aligned products, the nine self-dual target-four geometries and 54/54/24
set-level survivors, and the complete 213-declaration axiom audit. These are
finite evidence only, not a proof of `TargetMinimalFourExclusion`,
`PartitionLemma` or `thm:source`.

## P143 q=6 equality, ratio-fiber, two-cycle, cube and four-cube checks

The subdirectory `p143_checks/` holds the P143 exact finite checks.
Dependencies: Python 3 standard library, g++ (C++17) and sha256sum. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the `q = 6` equality arithmetic (495 four-sets, 122,760 pairs, 1,716 non-four complement cases, three-fiber threshold 24), the odd depth-five ratio thresholds (`N = 0..999`, `|F| = 2..16`, first failures 64/48/43), the 761,646 fixed-tail two-cycle source-range cases, 4,576 normalized scalar-switch patterns, 5,544 cube-support rigidity cubes and 4,158 pairs, all 396 run-feasible survivors with none eliminated, the 4,096-set four-cube grid check (972 detected five-pair covers, 32 minimal five-sets, support 32), and the complete 216-declaration axiom audit. These are finite evidence only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.

## P144 residual detection, double cosets, three cycles, normalization, cubes and transversals checks

The subdirectory `p144_checks/` holds the P144 exact finite checks.
Dependencies: Python 3 standard library, g++ (C++17) and sha256sum. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the three-cycle strong-budget cases (149,083) and three-odd cases
(19,965) with 1,327 literal-range non-odd obstructions, the 13,327-template
six-code census with histogram `{0: 5023, 1: 4992, 2: 2688, 4: 576, 8: 48}`, all
420 matchings and 12,259,940 triples at `(4, 3)` with 0 disconnected
certainly-detected graphs and 252,420 pair-private failures, samples of 20,000
at `(5, 4)` and 10,000 at `(6, 5)` with 0 failures, and the complete
166-declaration axiom audit (156 standard triple, 1 `[propext, Quot.sound]`,
9 axiom-free). These are finite evidence only, not a proof of
`TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.

## P145 q=6 pair-union isolation, transported certificates, four-cube residuals and transversal scalar checks

The subdirectory `p145_checks/` holds the P145 exact certificate checks.
Dependencies: Python 3 standard library and sha256sum. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 49-declaration axiom audit (47 with axiom set exactly
`[propext, Classical.choice, Quot.sound]`, 2 with `[propext, Quot.sound]`, 0
axiom-free, 0 `sorryAx`, 0 Lean errors) and runs the P145 strict token-scan
self-test. These are finite evidence only, not a proof of
`TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.


## P146 q=6 quadratic colors, finite nondegenerate shifts, erased-block relations and sharp four-cube checks

The subdirectory `p146_checks/` holds the P146 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that
directory:

```bash
bash run_checks.sh
```

It verifies the complete 99-declaration axiom audit (97 with axiom set exactly
`[propext, Classical.choice, Quot.sound]`, 2 with `[propext]`, 0 axiom-free,
0 `sorryAx`, 0 Lean errors), runs the P146 strict token-scan self-test, and
runs the exact finite nondegenerate shift census and the 20,112-configuration
two-pair census. These are finite evidence only, not a proof of
`TargetMinimalFourExclusion`, `PartitionLemma` or `thm:source`.


## P147 nondegenerate criteria, q=6 first-moment colors, mixed-block minors, left transport and sharp-residual obstructions

The subdirectory `p147_checks/` holds the P147 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that
directory:

```bash
bash run_checks.sh
```

It verifies the complete 185-declaration axiom audit (167 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 6 with `[propext]`, 5 with
`[propext, Quot.sound]`, 7 axiom-free, 0 `sorryAx`, 0 Lean errors) and runs
the P147 strict token-scan self-test. These are finite and formal evidence
only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or
`thm:source`.

## P148 root-color geometry, cross-matching residual defect, competitor cycle and minimal scalars

The subdirectory `p148_checks/` holds the P148 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 160-declaration axiom audit (120 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 30 with `[propext]`, 2 with
`[propext, Quot.sound]`, 8 axiom-free, 0 `sorryAx`, 0 Lean errors), runs the
P147 strict token-scan self-test, censuses all 34,650 balanced color words
(16 survivors), the q=4 external-flip pairs (30 of 30) and the q=5 middle
graphs (10,626 of 10,626 connected), and verifies the explicit q=5
non-two-external-flip configuration `(0,1,2,5)`. These are finite and formal
evidence only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma`
or `thm:source`.

## P149 other-color block geometry, transported color subsums, two-matching grids and third-scalar uniqueness

The subdirectory `p149_checks/` holds the P149 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 196-declaration axiom audit (174 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 12 with `[propext]`, 1 with
`[propext, Quot.sound]`, 9 axiom-free, 0 `sorryAx`, 0 Lean errors) and runs
the P149 and inherited P143–P147 strict token-scan self-tests. These are finite
and formal evidence only, not a proof of `TargetMinimalFourExclusion`,
`PartitionLemma` or `thm:source`.

## P150 root-free color subsums, transported involutions, target-four label geometry, residual descent and terminal-free grids

The subdirectory `p150_checks/` holds the P150 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 176-declaration axiom audit (145 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 11 with
`[propext, Quot.sound]`, 6 with `[propext, Classical.choice]`, 2 with
`[propext]`, 4 with `[Quot.sound]`, 8 axiom-free, 0 `sorryAx`, 0 Lean errors),
runs the canonical finite target-four geometry check (3 third profiles, 54 A/C
split-two five-sets, 0 saturated survivors), and runs the P150 and inherited
P143–P149 strict token-scan self-tests. These are finite and formal evidence
only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or
`thm:source`.

## P151 transported asymmetry, cross-color geometry, paired four-cubes, oriented free moves and unsaturated complements

The subdirectory `p151_checks/` holds the P151 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 104-declaration axiom audit (101 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 1 with `[propext]`, 2 with
`[propext, Quot.sound]`, 0 `sorryAx`, 0 Lean errors), and runs the P151 and
inherited P143–P150 strict token-scan self-tests. These are finite and formal
evidence only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma`
or `thm:source`.

## P152 global tripartite asymmetry, flip-classified four-cubes, terminal moved pivots, two-profile scalars and residual scalar bounds

The subdirectory `p152_checks/` holds the P152 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 218-declaration axiom audit (191 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 13 with
`[propext, Quot.sound]`, 5 with `[Quot.sound]`, 4 with `[propext]`, 5
axiom-free, 0 `sorryAx`, 0 Lean errors), and runs the P152 and inherited
P143–P151 strict token-scan self-tests. These are finite and formal evidence
only, not a proof of `TargetMinimalFourExclusion`, `PartitionLemma` or
`thm:source`.

## P153 arbitrary-label two-profile exclusion, oriented cube normalization, near-balanced residuals and two-summand cancellation

The subdirectory `p153_checks/` holds the P153 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 119-declaration axiom audit (109 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 9 with
`[propext, Quot.sound]`, 1 with `[Quot.sound]`, 0 `sorryAx`, 0 Lean errors),
and runs the P153 and inherited P143–P152 strict token-scan self-tests. These
are finite and formal evidence only, not a proof of `TargetMinimalFourExclusion`,
`PartitionLemma` or `thm:source`.

## P154 zero-total residuals, fiber-stationary support, q=6 block cancellation and four-cube cross-couple obstruction

The subdirectory `p154_checks/` holds the P154 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete 121-declaration axiom audit (120 with axiom set
exactly `[propext, Classical.choice, Quot.sound]`, 1 with `[Quot.sound]`,
0 `sorryAx`, 0 Lean errors), runs the P154 and inherited P143–P153 strict
token-scan self-tests, and runs the independent exact census of all `10!`
permutation words (44,928 third-package survivors, 0 full ten-condition
survivors, 2,368 one-sided survivors of each kind). These are finite and
formal evidence only, not a proof of `TargetMinimalFourExclusion`,
`PartitionLemma`, the corrected source theorem or `thm:source`.

## P155 recovery and P156 q=6 block geometry, mixed-parity four-cycles, 17/16 color stagnation and overlapping four-cube connectivity

The subdirectory `p156_checks/` holds the P155 recovery and P156 exact certificate checks.
Dependencies: Python 3 standard library and `sha256sum`. Run from that directory:

```bash
bash run_checks.sh
```

It verifies the complete P155 axiom audit (98 declarations: 95 with axiom
set exactly `[propext, Classical.choice, Quot.sound]`, 3 axiom-free, 0
`sorryAx`, 0 Lean errors), the complete P156 axiom audit (67 declarations:
64 with axiom set exactly `[propext, Classical.choice, Quot.sound]`, 3 with
`[propext]`, 0 `sorryAx`, 0 Lean errors), runs the P155, P156 and inherited
P143-P154 strict token-scan self-tests, and runs the independent exact check
of the mixed-parity four-cycle budget over 656,100 natural-number instances.
These are finite and formal evidence only, not a proof of
`TargetMinimalFourExclusion`, `ZeroFourFiveScalarSync`, `DepthFourPartitionProperty`,
`PartitionLemma`, the corrected source theorem or `thm:source`.
