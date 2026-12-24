# Lean formalization of zpd-balanced-tensor-ring

Every result of v1 of this paper is formalized in the research repository in two modules:

- `lean/Research/Zpd/BalancedTensorRing.lean` (namespace `Zpd.BalancedTensorRing`) proves items (1)–(13): tensor annihilation, the ring $R=(\mathbb Q/\mathbb Z)\oplus(\mathbb F_2)^2$, the noncommutative balanced tensor identity, the general family $R_{p,D}$, the tensor square and zero-product determination of $R$, the bilinear consequence, quotients, the field-algebra and field-ring theorems, the torsion-free theorem, the diagonal theorem and its finite, finitely generated and bounded-exponent corollaries, and the general reduction.
- `lean/Research/Zpd/BalancedTensorRingCensus.lean` (namespace `Zpd.BalancedTensorRing.FiniteCensus`) proves item (14), the exact finite-ring census of Proposition `prop:finite-census`. The enumeration is proved equivalent to all $\mathbb Z$-bilinear multiplications, and the six count rows are proved in the Lean kernel by `rfl` with `maxHeartbeats 0`.

The two modules import only `Mathlib`, contain 601 explicit declarations, and build with Lean 4.37.0 and Mathlib v4.37.0 (`lake build Research.Zpd.BalancedTensorRing Research.Zpd.BalancedTensorRingCensus`, exit 0). There is no `sorry`, no new axiom, no `unsafe` and no `native_decide`. Every explicit declaration is audited with `#print axioms`; every axiom set lies inside `{propext, Classical.choice, Quot.sound}` and `sorryAx` does not occur.

The main declarations are `lem_tensor_annihilation`, `prop_ring_R`, `thm_noncommutative_solution`, `prop_general_family`, `prop_zpd`, `bilinear_consequence`, `prop_quotients`, `thm_field_algebras`, `cor_field_rings`, `thm_torsion_free`, `thm_diagonal_forward`, `thm_diagonal_converse`, `cor_finite_finite`, `cor_finite_fg`, `cor_finite_bounded`, `prop_general_reduction` and `FiniteCensus.prop_finite_census`.

The detailed declaration map is in `ledger/projects/zpd-balanced-tensor-ring/formalization-debt.md`. The seven results of v2 in Section 4 and the ten results of v3 in Section 5 are recorded there as not yet formalized. The independent Python 3 standard-library checkers for the finite census, the tensor-commutator statements and the reduced $p$-primary torsion families are published under `checks/zpd-balanced-tensor-ring/` in the mirror repository.
