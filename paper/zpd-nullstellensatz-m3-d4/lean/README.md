# Lean formalization of zpd-nullstellensatz-m3-d4

The degree-four multilinear Nullstellensatz for M_3(F) is formalized in `lean/Research/Zpd/MultilinearNullstellensatzM3Deg4.lean` (namespace `Research.Zpd`, 204 declarations), which imports `Research.Zpd.MultilinearNullstellensatzAllD`. The module proves `P4d_three_nullstellensatz`, `P4d_three_nullstellensatz_ZP4d`, `support_inclusion_P4`, `PI34_eq_bot`, `W_M3_eq_span`, `W_M3_eq_line`, `P4d_three_separator`, the template certificate lemmas `template_Q_field`, `template_P_field` and `checkAllTpl_true`, the pair relations `template_pair_relation` and `pair_relation_adj`, and the support-case lemmas `rigidity_of_connected_idx`, `disconnected_support_subset_translate`, `M1_rigidity`, `M2_rigidity` and `M3_rigidity`.

The module builds with `lake build Research.Zpd.MultilinearNullstellensatzM3Deg4` at Lean 4.37.0 and Mathlib v4.37.0 (exit 0, no `sorry`). All 204 declarations are audited with `#print axioms`; every axiom set lies inside `{propext, Classical.choice, Quot.sound}`, and `sorryAx` does not occur.

Corollary `cor:n3-lower` (the bound N(3) >= 5) has no separate declaration in this module. It follows from `P4d_three_nullstellensatz` and the N(d) >= 4 results recorded in `ledger/projects/zpd-nullstellensatz-m2/formalization-debt.md`.

The exact certificates and the standalone checker are published in the mirror repository under `checks/zpd-nullstellensatz-m3-d4/`. The checker uses Python 3 and the standard library only; it is an archive outside the Lean library.
