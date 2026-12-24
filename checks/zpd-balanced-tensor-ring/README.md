# Check for zpd-balanced-tensor-ring

Exact certificates and standalone checker for the paper
*Noncommutative Rings Satisfying the Balanced Tensor Identity*.

## Dependencies

Python 3 with its standard library only. No Lean, SymPy, C compiler, or network access is needed.

## Reproduction

Run from this directory:

```bash
bash run_checks.sh
```

The command runs three exact checkers and exits with code 0 on success.
The first prints `ALL P41 A10 CHECKS PASSED` and takes about three seconds; the second prints `ALL P45 A10 TENSOR-COMMUTATOR CHECKS PASSED` and takes about three seconds; the third prints `ALL P48 A10 REDUCED TORSION CHECKS PASSED` in under a second.
The checker verifies the six finite-ring enumeration counts, the diagonal criterion
on nine sample modulus tuples, the failure witnesses for $T_3(\mathbb F_2)$ and
$M_2(\mathbb F_2)$, the bilinearity, associativity, identity and divisibility checks
for the ring $R=(\mathbb Q/\mathbb Z)\oplus(\mathbb F_2)^2$, the tensor vanishing of
Lemma 2.1, and the exact kernel and zero-product tensor computation of
Proposition 2.5 in $R\otimes_{\mathbb Z}R$.

The second checker verifies the commutator ideal and the abstract tensor product for the two counterexample rings, the homomorphism defining the reduced $p$-group, and the tensor criterion on finite diagonal rings.
The third checker verifies the reduced $p$-primary torsion results of v3: the normal forms and exact orders in $G_{p,k}$, the associativity, bilinearity, tensor-nullness, square, commutator ideal and $K$-group of $T_{p,k,r}$, the coupled ring $U_p$, the family $\mathcal T_{s,r,c}$, and the non-isomorphism invariants.
The checked statements are listed in `certificate.tsv`.
The files are listed in `SHA256SUMS`. This check is a standalone archive and
is not part of the Lean library in `lean/`.
