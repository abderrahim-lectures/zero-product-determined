# Check for zpd-affine-rank-n11

Exact certificates and standalone checkers for the paper
*Affine Rank Avoidance for the Nilpotent $(1,1)$ Algebra $N_{11}$ over $\mathbb F_2$*.

## Dependencies

Python 3 with SymPy (checked with SymPy 1.14.0).
No Lean or Mathlib is needed.
All arithmetic is exact integer, rational or finite-field arithmetic.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command prints `ALL ZPD-AFFINE-RANK-N11 CHECKS PASSED` with exit code 0 on success.
It runs two checks:

1. `p38_a09_dim7_repair_check.py` with the stored logs in `p38_data/` verifies the lower $40$-flat, the coset scan, the $4008$ high-kill functionals and their histogram, the pair and SAT UNSAT logs, the true hexadecimal slices and the three-functional search, the nineteen exceptional pairs, the image-size lemma and the exception inputs.
2. `check_n11_logs.py` verifies the coset count, the high-kill record check, the lower $40$-flat log and the exception inputs.

The certificate files are listed in `SHA256SUMS` together with all scripts in this directory.
This check is a standalone archive and is not part of the Lean library in `lean/`.

The Lean formalization of the paper is in `lean/Research/Zpd/`; its case $s=0$ certificate data `n11_cert_data.txt`, `n11_compact.cnf` and `n11_compact.lrat` are in that folder and are checked by `AffineRankN11CoverCert.lean` and `AffineRankN11CoverProof.lean`.
