import Research.Zpd.FzpdM2RemainingFinal
import Research.Zpd.FzpdM2SliceAgreement

/-!
# Algebraic audit of the quartic coefficient-sum condition

This file does not prove the outstanding binary census. It records three
source-faithful, unconditional facts:

* when `sum4 α ≠ 0`, the rank criterion has the concrete target `252`;
* `thm:f2-trace-zero` is equivalent to proving that rank target, or
  equivalently `CoreLemma4`, only on the nonzero-sum stratum;
* every scalar-blind quartic (`MemV0`) has coefficient sum zero.

Thus subsequent certificate work need not consider the whole binary space,
and every negative `V₀` class is already known to satisfy the trace condition.
-/

open scoped BigOperators
open Module

namespace Zpd.FzpdM2.Sum4Audit

open Zpd Zpd.FzpdM2

variable {F : Type*} [Field F]

/-- On the nonzero-sum stratum, the general rank criterion is exactly the
concrete equation `finrank Ef = 252`. -/
theorem isFZPD4_iff_finrank_Ef_eq_252 (α : P4c F) (hS : sum4 α ≠ 0) :
    IsFZPD4 α ↔ finrank F (Ef (coeffP4 α)) = 252 := by
  have hsum : sumGen (coeffP4 α) ≠ 0 := by
    rw [sumGen_coeffP4]
    exact hS
  have hr : rf (coeffP4 α) = 4 :=
    paper_lem_deg4_rf4 F 4 (Or.inr rfl) (coeffP4 α) hsum
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPDGen_iff_finrank_Ef, hr]
  have hcalc : 4 ^ 4 - 4 = (252 : ℕ) := by rfl
  rw [hcalc]

/-- The annihilator inclusion gives the matching upper bound automatically
on the nonzero-sum stratum. -/
theorem finrank_Ef_le_252 (α : P4c F) (hS : sum4 α ≠ 0) :
    finrank F (Ef (coeffP4 α)) ≤ 252 := by
  have hsum : sumGen (coeffP4 α) ≠ 0 := by
    rw [sumGen_coeffP4]
    exact hS
  have hr : rf (coeffP4 α) = 4 :=
    paper_lem_deg4_rf4 F 4 (Or.inr rfl) (coeffP4 α) hsum
  have hU : finrank F (Uf (coeffP4 α)) = 4 := by
    rw [← rf_eq_finrank_Uf, hr]
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Uf (coeffP4 α))
  have hW := finrank_WGen (F := F) (m := 4)
  have hadd : 4 + finrank F (Uf (coeffP4 α)).dualAnnihilator = 4 + 252 := by
    calc
      4 + finrank F (Uf (coeffP4 α)).dualAnnihilator =
          finrank F (Uf (coeffP4 α)) +
            finrank F (Uf (coeffP4 α)).dualAnnihilator :=
        congrArg (fun n : ℕ => n + finrank F (Uf (coeffP4 α)).dualAnnihilator) hU.symm
      _ = finrank F (WGen F 4) := hdim
      _ = 4 ^ 4 := hW
      _ = 4 + 252 := by rfl
  have hdual : finrank F (Uf (coeffP4 α)).dualAnnihilator = 252 :=
    Nat.add_left_cancel hadd
  have hle := Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf (coeffP4 α))
  rw [hdual] at hle
  exact hle

/-- Positivity on the nonzero-sum stratum is certified by a lower bound of
`252` independent zero tensors; no separate upper-bound certificate is needed. -/
theorem isFZPD4_iff_252_le_finrank_Ef (α : P4c F) (hS : sum4 α ≠ 0) :
    IsFZPD4 α ↔ 252 ≤ finrank F (Ef (coeffP4 α)) := by
  constructor
  · intro hf
    have heq := (isFZPD4_iff_finrank_Ef_eq_252 α hS).mp hf
    rw [heq]
  · intro hle
    apply (isFZPD4_iff_finrank_Ef_eq_252 α hS).mpr
    exact Nat.le_antisymm (finrank_Ef_le_252 α hS) hle

/-- Scalar-blindness forces the coefficient sum to vanish. Evaluate one
single contraction with just one nonscalar entry, that entry being `I`. -/
theorem sum4_eq_zero_of_memV0 (α : P4c F) (hV0 : MemV0 F α) : sum4 α = 0 := by
  have hz := hV0 0 (Zpd.FZPDM2.SliceAgreement.singleTriple 0 1 (1 : M2 F))
  rw [Zpd.FZPDM2.SliceAgreement.singleContraction4_singleTriple
    (zero_ne_one : (0 : Fin 4) ≠ 1), smul_eq_zero] at hz
  exact hz.resolve_right Zpd.FZPDM2.one_ne_zero_M2

/-- The exact remaining rank-certificate formulation of `thm:f2-trace-zero`.
No negative-orbit count or external enumeration is assumed. -/
theorem statement_f2_trace_zero_iff_rank_252 : Statement_f2_trace_zero ↔
    ∀ α : P4c (ZMod 2), sum4 α ≠ 0 →
      finrank (ZMod 2) (Ef (coeffP4 α)) = 252 := by
  constructor
  · intro htz α hS
    apply (isFZPD4_iff_finrank_Ef_eq_252 α hS).mp
    by_contra hneg
    exact hS (htz α hneg)
  · intro hrank α hneg
    by_contra hS
    apply hneg
    exact (isFZPD4_iff_finrank_Ef_eq_252 α hS).mpr (hrank α hS)

/-- The same binary reduction in the certificate-friendly lower-bound form. -/
theorem statement_f2_trace_zero_iff_rank_252_le : Statement_f2_trace_zero ↔
    ∀ α : P4c (ZMod 2), sum4 α ≠ 0 →
      252 ≤ finrank (ZMod 2) (Ef (coeffP4 α)) := by
  constructor
  · intro htz α hS
    apply (isFZPD4_iff_252_le_finrank_Ef α hS).mp
    by_contra hneg
    exact hS (htz α hneg)
  · intro hrank α hneg
    by_contra hS
    apply hneg
    exact (isFZPD4_iff_252_le_finrank_Ef α hS).mpr (hrank α hS)

/-- The equivalent core-lemma formulation of `thm:f2-trace-zero`, using the
already unconditional all-field core reduction. -/
theorem statement_f2_trace_zero_iff_core : Statement_f2_trace_zero ↔
    ∀ α : P4c (ZMod 2), sum4 α ≠ 0 → CoreLemma4 α := by
  constructor
  · intro htz α hS
    apply (Zpd.FzpdM2.Final.paper_thm_core_reduction (ZMod 2) α hS).mp
    by_contra hneg
    exact hS (htz α hneg)
  · intro hcore α hneg
    by_contra hS
    apply hneg
    exact (Zpd.FzpdM2.Final.paper_thm_core_reduction (ZMod 2) α hS).mpr
      (hcore α hS)

/-- The general trace conjecture has the same lower-bound rank formulation,
now quantified over every field. -/
theorem conjecture_trace_iff_rank_252_le.{u} : Conjecture_trace.{u} ↔
    ∀ (F : Type u) [Field F] (α : P4c F), sum4 α ≠ 0 →
      252 ≤ finrank F (Ef (coeffP4 α)) := by
  constructor
  · intro ht F _ α hS
    apply (isFZPD4_iff_252_le_finrank_Ef α hS).mp
    by_contra hneg
    exact hS (ht F α hneg)
  · intro hrank F _ α hneg
    by_contra hS
    apply hneg
    exact (isFZPD4_iff_252_le_finrank_Ef α hS).mpr (hrank F α hS)

/-- The general trace conjecture is also exactly the core lemma on the
nonzero-sum stratum over every field. -/
theorem conjecture_trace_iff_core.{u} : Conjecture_trace.{u} ↔
    ∀ (F : Type u) [Field F] (α : P4c F), sum4 α ≠ 0 → CoreLemma4 α := by
  constructor
  · intro ht F _ α hS
    apply (Zpd.FzpdM2.Final.paper_thm_core_reduction F α hS).mp
    by_contra hneg
    exact hS (ht F α hneg)
  · intro hcore F _ α hneg
    by_contra hS
    apply hneg
    exact (Zpd.FzpdM2.Final.paper_thm_core_reduction F α hS).mpr
      (hcore F α hS)

#print axioms Zpd.FzpdM2.Sum4Audit.isFZPD4_iff_finrank_Ef_eq_252
#print axioms Zpd.FzpdM2.Sum4Audit.finrank_Ef_le_252
#print axioms Zpd.FzpdM2.Sum4Audit.isFZPD4_iff_252_le_finrank_Ef
#print axioms Zpd.FzpdM2.Sum4Audit.sum4_eq_zero_of_memV0
#print axioms Zpd.FzpdM2.Sum4Audit.statement_f2_trace_zero_iff_rank_252
#print axioms Zpd.FzpdM2.Sum4Audit.statement_f2_trace_zero_iff_rank_252_le
#print axioms Zpd.FzpdM2.Sum4Audit.statement_f2_trace_zero_iff_core
#print axioms Zpd.FzpdM2.Sum4Audit.conjecture_trace_iff_rank_252_le
#print axioms Zpd.FzpdM2.Sum4Audit.conjecture_trace_iff_core

end Zpd.FzpdM2.Sum4Audit
