import Research.Zpd.Dim7GenModels
import Research.Zpd.Dim7OfBasis

/-!
# Generic assembly for `K`-valued seven-dimensional tables

This module packages the model-value transport already proved in
`Dim7GenModels` into the same conditional classification assembly as
`Dim7Assembly`, but for the `K`-valued encoding `Alg7Gen`.  It does not by
itself prove the classification hypothesis; it makes the final arbitrary-field
dependence explicit for any later proof of that hypothesis.
-/

open Zpd.Dim7
open Zpd.Dim7Gen

namespace Zpd.Dim7Gen

variable {K : Type*} [Field K]

/-- The classification disjunction for `K`-valued tables: every algebra in the
decomposition class is isomorphic to one of the thirteen explicit models. -/
def IsModel13Gen (A : Alg7Gen K) : Prop :=
  IsIso A (mR2 (K := K)) ∨ IsIso A (mR3a (K := K)) ∨
  IsIso A (mR3b (K := K)) ∨ IsIso A (mR3c (K := K)) ∨
  IsIso A (mR3d (K := K)) ∨ IsIso A (mR4i (K := K)) ∨
  IsIso A (mR4p (K := K)) ∨ IsIso A (mR6 (K := K)) ∨
  IsIso A (mNall (K := K)) ∨ IsIso A (mNmn (K := K)) ∨
  IsIso A (mNml (K := K)) ∨ IsIso A (mNnl (K := K)) ∨
  IsIso A (mNdist (K := K))

/-- Under the classification disjunction, `thm:main` holds for every
`K`-valued table in the decomposition class. -/
theorem thm_mainGen_of_classification
    (hclass : ∀ A : Alg7Gen K, InDecompClass A → IsModel13Gen (K := K) A)
    {A : Alg7Gen K} (hA : InDecompClass A) :
    ((IsIso A (mR2 (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3b (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3c (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3d (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNall (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNmn (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNml (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNnl (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNdist (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3a (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR4i (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR4p (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR6 (K := K)) → mAlgGen A = 40)) ∧
      (mAlgGen A = 41 ∨ mAlgGen A = 40) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun h => mAlgGen_eq_41_of_iso_R2 h
  · exact fun h => mAlgGen_eq_41_of_iso_R3b h
  · exact fun h => mAlgGen_eq_41_of_iso_R3c h
  · exact fun h => mAlgGen_eq_41_of_iso_R3d h
  · exact fun h => mAlgGen_eq_41_of_iso_Nall h
  · exact fun h => mAlgGen_eq_41_of_iso_Nmn h
  · exact fun h => mAlgGen_eq_41_of_iso_Nml h
  · exact fun h => mAlgGen_eq_41_of_iso_Nnl h
  · exact fun h => mAlgGen_eq_41_of_iso_Ndist h
  · exact fun h => mAlgGen_eq_40_of_iso_R3a h
  · exact fun h => mAlgGen_eq_40_of_iso_R4i h
  · exact fun h => mAlgGen_eq_40_of_iso_R4p h
  · exact fun h => mAlgGen_eq_40_of_iso_R6 h
  · rcases hclass A hA with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (mAlgGen_eq_41_of_iso_R2 h)
    · exact Or.inr (mAlgGen_eq_40_of_iso_R3a h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_R3b h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_R3c h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_R3d h)
    · exact Or.inr (mAlgGen_eq_40_of_iso_R4i h)
    · exact Or.inr (mAlgGen_eq_40_of_iso_R4p h)
    · exact Or.inr (mAlgGen_eq_40_of_iso_R6 h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_Nall h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_Nmn h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_Nml h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_Nnl h)
    · exact Or.inl (mAlgGen_eq_41_of_iso_Ndist h)

/-- The conditional arbitrary-based-algebra form of `thm:main`: once the
K-valued classification is supplied, every seven-dimensional algebra with a
chosen basis and in the decomposition class has value 41 or 40. -/
theorem thm_mainGen_ofBasis_of_classification
    (hclass : ∀ G : Alg7Gen K, InDecompClass G → IsModel13Gen (K := K) G)
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClass (ofBasis (K := K) b)) :
    mAlgGen (ofBasis (K := K) b) = 41 ∨ mAlgGen (ofBasis (K := K) b) = 40 :=
  (thm_mainGen_of_classification hclass hA).2

end Zpd.Dim7Gen
