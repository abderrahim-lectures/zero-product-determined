import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdBaseChange
import Research.Zpd.FzpdM2Char2

/-!
# Paper wrapper: `zpd-fzpd-m2.tex`

Statements and proved fragments for "Low-Degree `f`-Zero-Product-Determined
Forms on `M_2(F)`".  `FzpdM2Statements` provides the faithful statement
ledger (`Zpd.FzpdM2.Statement_*`) for every numbered theorem, proposition
and corollary; `FzpdM2Char2` proves the characteristic-two family theorem;
`FzpdBaseChange` proves the rank criterion and base-change/monotonicity layer.
Statements whose proofs are still missing are recorded in
`results/formalization-status.md`.
-/

open scoped BigOperators
open Matrix

namespace Zpd
namespace PaperFzpdM2

/-- Lemma `lem:rank-criterion` in its finite-rank form. -/
theorem paper_lem_rank_criterion {F : Type*} [Field F] {m : ℕ}
    (f : Equiv.Perm (Fin m) → F) :
    Zpd.FzpdM2.IsFZPDGen f ↔
      Module.finrank F (Zpd.FzpdM2.Ef f) = 4 ^ m - Zpd.FzpdM2.rf f :=
  Zpd.FzpdM2.isFZPDGen_iff_finrank_Ef f

/-- Lemma `lem:rank-criterion` in the dual-annihilator form. -/
theorem paper_lem_rank_criterion_dual {F : Type*} [Field F] {m : ℕ}
    (f : Equiv.Perm (Fin m) → F) :
    Zpd.FzpdM2.IsFZPDGen f ↔
      Zpd.FzpdM2.Ef f = (Zpd.FzpdM2.Uf f).dualAnnihilator :=
  Zpd.FzpdM2.isFZPDGen_iff_Ef_eq_dualAnnihilator f

/-- Corollary `cor:deg4-rf4`: if the coefficient sum is nonzero then
`r_f = 4`, in degrees 3 and 4. -/
theorem paper_cor_deg4_rf4 {F : Type*} [Field F] :
    (∀ f : Zpd.P3 F,
      (∑ σ : Equiv.Perm (Fin 3), f σ) ≠ 0 →
      Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3 f) = 4) ∧
    (∀ f : Zpd.M2Deg4.P4 F,
      (∑ j : Fin 24, f j) ≠ 0 →
      Zpd.FZPDM2.rf (Zpd.FZPDM2.toML4 f) = 4) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · exact Zpd.FZPDM2.rf_eq_four_of_coeffSum3_ne_zero f hf
  · exact Zpd.FZPDM2.rf_eq_four_of_coeffSum4_ne_zero f hf


/-- Lemma `lem:monotonicity` (base change along a field homomorphism). -/
theorem paper_lem_monotonicity {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    {m : ℕ} (f : Zpd.M2Paper.MultiMat m F)
    (hf : Zpd.IsFZPD (K := F) (A := Zpd.M2Paper.A2 F) m f) :
    Zpd.IsFZPD (K := L) (A := Zpd.M2Paper.A2 L) m
      (Zpd.M2Paper.baseChangeMulti φ m f) :=
  Zpd.M2Paper.isFZPD_baseChange φ m f hf

/-- Theorem `thm:char2-family`: the explicit characteristic-two family is not
`f`-zpd.  (Proved in the paper's permutation/coefficient model.) -/
theorem paper_thm_char2_family {F : Type*} [Field F] [CharP F 2]
    (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ Zpd.IsFZPD (K := F) (A := Matrix (Fin 2) (Fin 2) F) 3
      (Zpd.FZPDM2.toML3 (Zpd.FZPDM2.alphaT t)) :=
  Zpd.FZPDM2.char2_family_not_fzpd t ht0 ht1

end PaperFzpdM2
end Zpd
