# Check for zpd-affine-rank-a4

Exact certificates and standalone checkers for the paper
*Affine Rank Avoidance for the Model Algebras $A_3$ and $A_4$*.

## Dependencies

Python 3 with SymPy (checked with SymPy 1.14.0), and minisat for the $\mathbb F_2$ SAT certificate.
No Lean or Mathlib is needed.
All arithmetic is exact integer, rational or finite-field arithmetic.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command prints `ALL ZPD-AFFINE-RANK-A4 CHECKS PASSED` with exit code 0 on success.
It runs three checks:

1. `p28_a09_outside_dim7_check.py` verifies the model algebras $A_3,A_4,A_5$, their lower $40$-spaces and minors, and all $6346$ guard cases over $\mathbb F_2,\mathbb F_3,\mathbb F_5$.
2. `p38_a09_dim7_repair_check.py` with the logs in `p38_data/` verifies the kernel models, the unimodular rank-one bases, the Case B spanning certificates with primitive wedges and Smith unit factors, the $40$-line arrangement and its three special lifts, and the exact $\mathbb F_2$ scan for $A_4$.
3. `check_A3_s0_f2_minisat.py` builds the exact CNF for the $A_3$ codimension-three statement over $\mathbb F_2$ and solves it with minisat; the result is UNSAT.

The certificate files are listed in `SHA256SUMS` together with all scripts in this directory.
This check is a standalone archive and is not part of the Lean library in `lean-omm/`.
