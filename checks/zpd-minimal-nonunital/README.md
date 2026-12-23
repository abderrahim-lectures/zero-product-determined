# Check for zpd-minimal-nonunital

Exact certificate and standalone checker for the paper
*Minimal Nonunital Matrix Counterexamples and the $R_n$-Filtration in Zero Product Determined Algebras*.

## Dependencies

Python 3 and a C compiler (gcc). No Lean or SymPy is needed.

## Reproduction

Run from this directory:

```bash
python3 p7_check.py
```

The command prints `ALL P7 CHECKS PASSED` and exits with code 0. It checks
the exact $\mathbb F_2$ invariants of the benchmark algebras, the thresholds
$n_0(A_k)=k$, the defect of $M_2(A_3)$, the exhaustive dimension-two tables,
the exhaustive C scans in dimension three and in $M_3(\mathbb F_2)$, and the
commutative $\mathbb F_2$ scan. The data are listed in `certificate.tsv`.

The dimension-seven certificates have a second checker. Run from this directory:

```bash
python3 p12_a09_d7_check.py
```

The command prints `ALL P12 CHECKS PASSED` and exits with code 0. It checks
the explicit seven-dimensional two-generated algebra over $\mathbb Q$,
$\mathbb F_3$ and $\mathbb F_2$, the eight-dimensional algebra $A_3$, the
exhaustive $\mathbb F_2$ normal-form slice, and the strict-upper-triangular
equality block.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean-omm/`.
