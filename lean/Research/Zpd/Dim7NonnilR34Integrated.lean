import Research.Zpd.Dim7NonnilClassification
import Research.Zpd.Dim7NonnilR3Assembly
import Research.Zpd.R4Iso

/-!
# `thm:nonnilpotent` with the `r = 3` and `r = 4` branches discharged

The `r = 2` branch is canonical, `r = 3` comes from `ZpdNonnil.r3_classification`,
and `r = 4` comes from `ZpdNonnil.r4_isIso_trichotomy` (which also covers the
degenerate idempotent case yielding `R3a`).  Only the `r = 6` branch remains
an explicit hypothesis.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7

namespace ZpdNonnilFinal

variable {K : Type*} [Field K]

/-- Conditional exact-one classification with only `r = 6` remaining. -/
theorem nonNilpotent_classification_of_R6
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  refine nonNilpotent_classification_of_branches ?_ ?_ hR6 A hnon hA
  · intro A' e hne he hA' hr
    rcases ZpdNonnil.r3_classification A' e he hne hA' hr with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro A' e hne he hA' hr
    rcases ZpdNonnil.r4_isIso_trichotomy A' e he hne hA' hr with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

/-- Unconditional exact-one classification when some nonzero idempotent has
corner dimension two, three, or four. -/
theorem nonNilpotent_classification_of_exists_dimC_le_four (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A)
    (hex : ∃ e : ZpdNonnil.AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4)) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  obtain ⟨e, hne, he, h234⟩ := hex
  rcases h234 with h2 | h3 | h4
  · exact existsUnique_nonnilModel8_of_finrank_C_two A e he hne hA h2
  · rcases ZpdNonnil.r3_classification A e he hne hA h3 with h | h | h | h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 1) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 2) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 3) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 4) h
  · rcases ZpdNonnil.r4_isIso_trichotomy A e he hne hA h4 with h | h | h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 5) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 6) h
    · exact existsUnique_nonnilModel8_iso_of_iso (i := 1) h

end ZpdNonnilFinal
