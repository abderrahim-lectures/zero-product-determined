import Research.Zpd.Dim7NonnilDimensions
import Research.Zpd.Dim7ModelSeparationR
import Research.Zpd.Dim7NonnilAssembly

/-!
# Non-nilpotent classification: exact-one model theorem

This module combines the pairwise non-isomorphism of the eight non-nilpotent
models with the canonical Peirce reduction and the `r = 2` branch.  It leaves
the remaining `r = 3, 4, 6` branches as explicit hypotheses, so that any
completed branch reduction can be plugged in directly to obtain the
unconditional `∃!` statement.

The order of the `Fin 8` model family is
`R2, R3a, R3b, R3c, R3d, R4i, R4p, R6`.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7
open ZpdDim7ModelSep

namespace ZpdNonnilFinal

variable {K : Type*} [Field K]

/-- The eight non-nilpotent models of Theorem `thm:nonnilpotent`, indexed by
`Fin 8`. -/
def nonnilModel8 : Fin 8 → Alg7 K := model8 (K := K)

@[simp] lemma nonnilModel8_zero : nonnilModel8 (K := K) 0 = R2 := rfl
@[simp] lemma nonnilModel8_one : nonnilModel8 (K := K) 1 = R3a := rfl
@[simp] lemma nonnilModel8_two : nonnilModel8 (K := K) 2 = R3b := rfl
@[simp] lemma nonnilModel8_three : nonnilModel8 (K := K) 3 = R3c := rfl
@[simp] lemma nonnilModel8_four : nonnilModel8 (K := K) 4 = R3d := rfl
@[simp] lemma nonnilModel8_five : nonnilModel8 (K := K) 5 = R4i := rfl
@[simp] lemma nonnilModel8_six : nonnilModel8 (K := K) 6 = R4p := rfl
@[simp] lemma nonnilModel8_seven : nonnilModel8 (K := K) 7 = R6 := rfl

/-- The eight models are pairwise non-isomorphic over every field. -/
theorem nonnilModel8_pairwise_not_isIso (i j : Fin 8) (hij : i ≠ j) :
    ¬ IsIso (nonnilModel8 (K := K) i) (nonnilModel8 (K := K) j) :=
  model8_pairwise_not_isIso i j hij

/-- If an algebra is isomorphic to some model among the eight, the index is
unique. -/
theorem existsUnique_nonnilModel8_iso_of_exists {A : Alg7 K}
    (h : ∃ i : Fin 8, IsIso A (nonnilModel8 (K := K) i)) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) :=
  existsUnique_model8_iso_of_exists h

/-- Any two model indices realized by the same algebra coincide. -/
theorem eq_of_isIso_nonnilModel8 {A : Alg7 K} {i j : Fin 8}
    (hi : IsIso A (nonnilModel8 (K := K) i))
    (hj : IsIso A (nonnilModel8 (K := K) j)) : i = j := by
  by_contra hij
  exact nonnilModel8_pairwise_not_isIso i j hij (isIso_trans (isIso_symm hi) hj)

/-- Exact-one form when the algebra is already known to be isomorphic to a
fixed model. -/
theorem existsUnique_nonnilModel8_iso_of_iso {A : Alg7 K} {i : Fin 8}
    (hi : IsIso A (nonnilModel8 (K := K) i)) :
    ∃! j : Fin 8, IsIso A (nonnilModel8 (K := K) j) :=
  existsUnique_nonnilModel8_iso_of_exists ⟨i, hi⟩

/-- The `r = 2` branch alone gives the exact-one statement. -/
theorem existsUnique_nonnilModel8_of_finrank_C_two (A : Alg7 K)
    (e : ZpdNonnil.AlgCarrier A) (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  refine existsUnique_nonnilModel8_iso_of_iso (i := 0) ?_
  simpa only [nonnilModel8_zero] using
    (ZpdNonnil.isIso_R2_of_finrank_C_two A e he hne hA hr)

/-- Exact-one form from the raw eight-way disjunction of model
isomorphisms. -/
theorem existsUnique_nonnilModel8_of_disjunction {A : Alg7 K}
    (h : IsIso A (nonnilModel8 (K := K) 0) ∨
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 2) ∨
      IsIso A (nonnilModel8 (K := K) 3) ∨
      IsIso A (nonnilModel8 (K := K) 4) ∨
      IsIso A (nonnilModel8 (K := K) 5) ∨
      IsIso A (nonnilModel8 (K := K) 6) ∨
      IsIso A (nonnilModel8 (K := K) 7)) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  rcases h with h | h | h | h | h | h | h | h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h
  · exact existsUnique_nonnilModel8_iso_of_iso h

/-- Conditional existence of a non-nilpotent model from the three remaining
Peirce dimension branches `r = 3`, `r = 4`, `r = 6`. -/
theorem nonNilpotent_exists_model8_of_branches
    (hR3 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 2) ∨
      IsIso A (nonnilModel8 (K := K) 3) ∨
      IsIso A (nonnilModel8 (K := K) 4))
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
    ∃ i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  obtain ⟨e, hne, he, hc⟩ :=
    ZpdNonnil.dimC_cases_nonNilpotent A hnon hA
  rcases hc with h2 | h3 | h4 | h6
  · refine ⟨0, ?_⟩
    simpa only [nonnilModel8_zero] using
      (ZpdNonnil.isIso_R2_of_finrank_C_two A e he hne hA h2)
  · rcases hR3 A e hne he hA h3 with h | h | h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rcases hR4 A e hne he hA h4 with h | h | h
    · exact ⟨1, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
  · exact ⟨7, hR6 A e hne he hA h6⟩

/-- Conditional Theorem `thm:nonnilpotent` in exact-one form: from the
`r = 3`, `r = 4`, and `r = 6` branch reductions, every non-nilpotent
algebra in the decomposition class is isomorphic to exactly one of the
eight models. -/
theorem nonNilpotent_classification_of_branches
    (hR3 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 2) ∨
      IsIso A (nonnilModel8 (K := K) 3) ∨
      IsIso A (nonnilModel8 (K := K) 4))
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
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) :=
  existsUnique_nonnilModel8_iso_of_exists
    (nonNilpotent_exists_model8_of_branches hR3 hR4 hR6 A hnon hA)

end ZpdNonnilFinal

namespace ZpdNonnilFinal

variable {K : Type*} [Field K]

/-- Conditional existence from component-level branch reductions matching the
canonical dimension splits (`dimC_eq_three_dims`, `dimC_eq_four_dims`,
`dimC_eq_six_corner_dims`). -/
theorem nonNilpotent_exists_model8_of_components
    (hR3ad : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 4))
    (hR3b : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 2))
    (hR3c : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 3))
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
    ∃ i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  refine nonNilpotent_exists_model8_of_branches ?_ hR4 hR6 A hnon hA
  intro A' e hne he hA' h3
  rcases ZpdNonnil.dimC_eq_three_dims A' e he hne hA' h3 with
    ⟨hS, hX, hY⟩ | ⟨hS, hX, hY⟩ | ⟨hS, hX, hY⟩
  · rcases hR3ad A' e hne he hA' hS hX hY h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl (hR3b A' e hne he hA' hS hX hY h3))
  · exact Or.inr (Or.inr (Or.inl (hR3c A' e hne he hA' hS hX hY h3)))

/-- Conditional Theorem `thm:nonnilpotent` from component-level branch
reductions. -/
theorem nonNilpotent_classification_of_components
    (hR3ad : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 1) ∨
      IsIso A (nonnilModel8 (K := K) 4))
    (hR3b : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 2))
    (hR3c : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.S (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.X (K := K) e) = 2 →
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 3 →
      IsIso A (nonnilModel8 (K := K) 3))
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
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) :=
  existsUnique_nonnilModel8_iso_of_exists
    (nonNilpotent_exists_model8_of_components hR3ad hR3b hR3c hR4 hR6 A hnon hA)

end ZpdNonnilFinal
