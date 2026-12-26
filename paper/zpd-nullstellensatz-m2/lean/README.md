# Lean formalization of zpd-nullstellensatz-m2

The degree-three theorem for M_2(F) and the vanishing of PI_{2,3} are formalized in `lean/Research/Zpd/MultilinearNullstellensatz.lean` (namespace `Research.Zpd`) in the research repository. The file builds with Lean 4.36.0 and Mathlib v4.36.0 (`lake build Research.Zpd.MultilinearNullstellensatz`, exit 0, no `sorry`, standard axioms). Its main declarations are `P3_nullstellensatz`, `P3_nullstellensatz_ZP3`, `PI23_eq_bot` and the degree-four witness `f4_zero_iff_g4_zero`.

The all-size degree-three results, the degree-four vanishing and the M_3 non-lifting witness are formalized in `lean/Research/Zpd/MultilinearNullstellensatzAllD.lean` (namespace `Research.Zpd`, 85 declarations), which imports the first file. It proves:
- the block embedding `blockEmbed` of M_2(F) in M_d(F) with `blockEmbed_mul`, `blockEmbed_injective` and `blockEmbed_one_ne_one` (the embedding is not unital for d >= 3);
- the evaluation compatibility `evalP3d_blockEmbed` and zero-set preservation `ZP3d_subset_ZP3_subset` for degree 3;
- the all-size degree-three theorem `P3d_nullstellensatz` and `P3d_nullstellensatz_ZP3d`, and `PI3d_eq_bot` (PI_{d,3} = 0) for every d >= 2;
- the degree-four vanishing `PI4d_eq_bot` (PI_{d,4} = 0 for every d >= 3) and `PI4d_three_eq_bot` (PI_{3,4} = 0), by matrix-unit chain isolation;
- the non-lifting witness `f4M3`, `g4M3`, `zeroSet_not_subset_M3` and `zeroSet_not_subset_M3_reverse`.

The module builds with `lake build Research.Zpd.MultilinearNullstellensatzAllD` at Lean 4.36.0 and Mathlib v4.36.0 (exit 0). All 85 declarations are audited with `#print axioms`; every axiom set lies inside `{propext, Classical.choice, Quot.sound}`, and `sorryAx` does not occur.

The remaining results and their gaps are recorded in `ledger/projects/zpd-nullstellensatz-m2/formalization-debt.md`. The exact certificates and the standalone checkers are published in the mirror repository under `checks/zpd-nullstellensatz-m2/`. The checkers use Python 3 and SymPy; they are archives outside the Lean library.

The degree-two theorem, the degree-four identity classification and the threshold N(2)=4 are formalized in `lean/Research/Zpd/MultilinearNullstellensatzM2Deg4.lean` (namespace `Research.Zpd.M2Deg4`, 114 declarations). It proves `P2_nullstellensatz`, `P2_nullstellensatz_ZP2`, `PI22_eq_bot`, `s4_mem_PI24`, `PI24_eq_span_s4`, `prop45_not_mem`, `g4poly_not_mem_span_sup`, `N2_eq_four` and `Threshold2_4`. It builds with `lake build Research.Zpd.MultilinearNullstellensatzM2Deg4` at Lean 4.36.0 and Mathlib v4.36.0 (exit 0). All 114 declarations are audited with `#print axioms`; every axiom set lies inside `{propext, Classical.choice, Quot.sound}`, and `sorryAx` does not occur.

P67 proves Example `ex:pi2` in `PaperNullstellensatzM2.lean` (namespace `Zpd.PaperM2`): `paper_ex_pi2_eval_E11_E12`, `paper_ex_pi2_eval_E12_E11`, `paper_ex_pi2_coefficients_eq_zero` and `paper_ex_pi2` (`M2Deg4.PI22 F = ⊥`), over every field. The local build `lake build Research.Zpd.PaperNullstellensatzM2` exits 0 at Lean 4.37.0 and Mathlib v4.37.0; the P67 audit covers 171 declarations across the three example modules with clean axioms.

The canonical module `PaperNullstellensatzM2TotalSum.lean` (P101, namespace `Zpd.PaperM2.PartitionSum`) proves `proportional_of_blockSum_of_total_ne_zero`, `blockSum_self_singleton` and `sum_blockSum`: the generic total-sum reduction for the staircase-partition route to `thm:source`. The local build `lake build Research.Zpd.PaperNullstellensatzM2TotalSum` exits 0 at Lean 4.37.0 and Mathlib v4.37.0 (18448 jobs). `thm:source` remains statement only (10/11); the conditional operator theorem in `.ultramath/smy3w2opn/m7/OffDiagonalCentral.lean` (P102) is noncanonical.
