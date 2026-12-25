import Research.Zpd.Dim7NilGen

/-! # Nilpotent classification for arbitrary based algebras -/

open Zpd.Dim7

namespace Zpd.Dim7Gen

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Compose an ambient-to-coordinate isomorphism with an isomorphism of
`K`-valued table algebras. -/
lemma isIsoToCoord_trans_isIso {G M : Alg7Gen K}
    (hA : IsIsoToCoord A G) (h : IsIso G M) :
    IsIsoToCoord A M := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := h
  refine ⟨e.trans f, ?_⟩
  intro x y
  change f (e (x * y)) = Alg7Gen.mul M (f (e x)) (f (e y))
  rw [he x y, hf (e x) (e y)]

end Zpd.Dim7Gen

namespace ZpdDim7ClassificationGen

open Zpd.Dim7Gen

variable {K : Type*} [Field K]

/-- Nilpotence in the decomposition class forces `mAlgGen = 41`, without any
non-nilpotent classification hypothesis. -/
theorem mAlgGen_eq_41_of_nilpotent (G : Zpd.Dim7.Alg7Gen K)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg G)
    (hG : Zpd.Dim7Gen.InDecompClass G) : Zpd.Dim7Gen.mAlgGen G = 41 := by
  rcases thm_nilpotent G hnil hG with h | h | h | h | h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nall h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nmn h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nml h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Nnl h
  · exact Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_Ndist h

/-- Every nilpotent seven-dimensional based algebra in the decomposition class
is isomorphic, as an ambient algebra, to one of the five explicit models. -/
theorem thm_nilpotent_ofBasis {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hA : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b)) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNall (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNml (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNdist (K := K)) := by
  have hb := Zpd.Dim7Gen.isIsoToCoord_ofBasis b
  rcases thm_nilpotent (Zpd.Dim7Gen.ofBasis (K := K) b) hnil hA with h | h | h | h | h
  · exact Or.inl (Zpd.Dim7Gen.isIsoToCoord_trans_isIso hb h)
  · exact Or.inr (Or.inl (Zpd.Dim7Gen.isIsoToCoord_trans_isIso hb h))
  · exact Or.inr (Or.inr (Or.inl (Zpd.Dim7Gen.isIsoToCoord_trans_isIso hb h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Zpd.Dim7Gen.isIsoToCoord_trans_isIso hb h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Zpd.Dim7Gen.isIsoToCoord_trans_isIso hb h))))

/-- Basis-free packaging: a finite seven-dimensional algebra can be classified
in the coordinates of its canonical finite basis. -/
theorem thm_nilpotent_of_finrank_seven {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [Module.Finite K A]
    (hdim : Module.finrank K A = 7)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg
      (Zpd.Dim7Gen.ofBasis (K := K) (Module.finBasisOfFinrankEq K A hdim)))
    (hA : Zpd.Dim7Gen.InDecompClass
      (Zpd.Dim7Gen.ofBasis (K := K) (Module.finBasisOfFinrankEq K A hdim))) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNall (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNml (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mNdist (K := K)) :=
  thm_nilpotent_ofBasis (Module.finBasisOfFinrankEq K A hdim) hnil hA

/-- Insert the proved nilpotent five-way classification into the thirteen-model
package used by the generic main-theorem assembly. -/
theorem isModel13Gen_of_nilpotent (G : Zpd.Dim7.Alg7Gen K)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg G)
    (hG : Zpd.Dim7Gen.InDecompClass G) : Zpd.Dim7Gen.IsModel13Gen G := by
  rcases thm_nilpotent G hnil hG with h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))

/-- The full generic classification is now needed only for non-nilpotent
algebras; the nilpotent alternative is discharged by `thm_nilpotent`. -/
theorem isModel13Gen_of_nonnil_classification
    (hnon : ∀ G : Zpd.Dim7.Alg7Gen K, Zpd.Dim7Gen.InDecompClass G →
      Zpd.Dim7Gen.IsNonNilpotentAlg G → Zpd.Dim7Gen.IsModel13Gen G)
    {G : Zpd.Dim7.Alg7Gen K} (hG : Zpd.Dim7Gen.InDecompClass G) :
    Zpd.Dim7Gen.IsModel13Gen G := by
  by_cases hnil : Zpd.Dim7Gen.IsNilpotentAlg G
  · exact isModel13Gen_of_nilpotent G hnil hG
  · exact hnon G hG hnil

end ZpdDim7ClassificationGen
