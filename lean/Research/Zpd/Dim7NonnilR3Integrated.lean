import Research.Zpd.Dim7NonnilClassification
import Research.Zpd.Dim7NonnilR3Assembly

/-!
# `thm:nonnilpotent` with the `r = 3` branch discharged

Uses `ZpdNonnil.r3_classification` from member m2's `Dim7NonnilR3Assembly`
together with the canonical `r = 2` branch and the separation exact-one
wrapper.  The `r = 4` and `r = 6` branches remain explicit hypotheses.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7

namespace ZpdNonnilFinal

variable {K : Type*} [Field K]

/-- Conditional classification with the `r = 3` branch already unconditional. -/
theorem nonNilpotent_classification_of_R4_R6
    (hR4 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 4 →
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 5) ∨
      IsIso A (nonnilModel8 (K := K) 6))
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  refine nonNilpotent_classification_of_branches ?_ hR4 hR6 A hnon hA
  intro A' e hne he hA' hr
  rcases ZpdNonnil.r3_classification A' e he hne hA' hr with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Unconditional exact-one classification when some nonzero idempotent has
corner dimension two or three (the `r = 2` and `r = 3` branches). -/
theorem nonNilpotent_classification_of_exists_dimC_two_or_three (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A)
    (hex : ∃ e : ZpdNonnil.AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3)) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  obtain ⟨e, hne, he, h23⟩ := hex
  rcases h23 with h2 | h3
  · exact existsUnique_nonnilModel8_of_finrank_C_two A e he hne hA h2
  · rcases ZpdNonnil.r3_classification A e he hne hA h3 with h | h | h | h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 1) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 2) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 3) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 4) h

end ZpdNonnilFinal
