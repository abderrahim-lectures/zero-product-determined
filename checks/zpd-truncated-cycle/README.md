# Check for zpd-truncated-cycle

Exact certificate and standalone checker for the paper
*The Truncated Oriented Cycle Algebra is Zero Product Determined and Not Two-Sided Zero Product Determined*.

## Dependencies

Python 3 with SymPy and NumPy, and a C compiler (gcc). No Lean is needed.

## Reproduction

Run from this directory:

```bash
bash p13_a07_bq_repro.sh
```

The command prints `ALL P13 B_q CHECKS PASSED` and exits with code 0.
It runs four exact checks. The core checker verifies $T_{B_q}(t_q)=0$ and
$\Phi_q(t_q)=1$ for $q=2,\dots,8$, the block-matrix identities on random zero
pairs over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_5$, and the rank of
$T_{B_q}$ over $\mathbb F_2$, $\mathbb F_3$ and $\mathbb Q$. The finite-field
checker over $\mathbb F_2$ computes the exact zero-pair span ranks. The modular
checker over $\mathbb F_3$ computes the same ranks. The rational checker
computes an exact rational kernel and a modular rank lower bound over
$\mathbb Q$. For every $q=2,\dots,6$ the lower bound reaches the proved upper
bound $\dim\ker T_{B_q}-1$. The targets and reached ranks are listed in
`certificate.tsv`.

The files are listed in `SHA256SUMS`. This check is a standalone archive and is
not part of the Lean library in `lean-omm/`.
