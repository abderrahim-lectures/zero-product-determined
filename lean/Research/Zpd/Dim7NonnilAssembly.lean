import Research.Zpd.Dim7NonnilR2
import Research.Zpd.Dim7NonnilCases
import Research.Zpd.Dim7Idempotent
import Research.Zpd.Dim7ModelMain

/-!
# Assembled non-nilpotent reductions for the seven-dimensional classification

This module combines the compiled idempotent-lifting theorem, the Peirce
imension restrictions, and the explicit `R2` case.  The dimension of the
Peirce corner `C` depends on the chosen idempotent, so that idempotent is
kept explicit in every statement.
-/

open Zpd.Dim7

namespace ZpdNonnil

variable {K : Type*} [Field K]

/-- A non-nilpotent `Alg7` has a nonzero idempotent in the carrier used by
`ZpdPeirce`. -/
lemma exists_nonzero_idempotent_carrier (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) :
    ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e := by
  obtain ⟨e, hne, he⟩ :=
    ZpdDim7Idem.Alg7Idempotent.exists_nonzero_idempotent_of_not_nilpotent A hnon
  refine ⟨show AlgCarrier A from e, ?_, ?_⟩
  · exact hne
  · change A.mul e e = e
    exact he

/-- For a non-nilpotent algebra in the decomposition class, some nonzero
idempotent has Peirce corner dimension two, three, four, or six.  Dimension
five is excluded by `finrank_C_ne_five`. -/
theorem dimC_cases_nonNilpotent (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 6) := by
  obtain ⟨e, hne, he⟩ := exists_nonzero_idempotent_carrier A hnon
  refine ⟨e, hne, he, ?_⟩
  have hc := dimC_cases A e he hne hA
  have h5 := finrank_C_ne_five A e he hne hA
  rcases hc with h2 | h3 | h4 | h5' | h6
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact absurd h5' h5
  · exact Or.inr (Or.inr (Or.inr h6))

/-- The `dim C = 2` branch has the exact affine rank-avoidance value `41`. -/
theorem mAlg_eq_41_of_finrank_C_two (A : Alg7 K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    mAlg A = 41 :=
  ZpdDim7ModelMain.mAlg_eq_41_of_iso_R2
    (isIso_R2_of_finrank_C_two A e he hne hA hr)

/-- First assembled classification fragment: either the algebra is the `R2`
class (with value `41`), or a nonzero idempotent has corner dimension three,
four, or six. -/
theorem nonNilpotent_R2_or_higher_C (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    (∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∧
      IsIso A (R2 (K := K)) ∧ mAlg A = 41) ∨
    (∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 6)) := by
  obtain ⟨e, hne, he, hc⟩ := dimC_cases_nonNilpotent A hnon hA
  rcases hc with h2 | h3 | h4 | h6
  · left
    have hiso : IsIso A (R2 (K := K)) :=
      isIso_R2_of_finrank_C_two A e he hne hA h2
    exact ⟨e, hne, he, h2, hiso, mAlg_eq_41_of_finrank_C_two A e he hne hA h2⟩
  · right
    exact ⟨e, hne, he, Or.inl h3⟩
  · right
    exact ⟨e, hne, he, Or.inr (Or.inl h4)⟩
  · right
    exact ⟨e, hne, he, Or.inr (Or.inr h6)⟩

end ZpdNonnil
