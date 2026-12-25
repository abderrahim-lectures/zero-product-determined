/-!
# Generic nilpotent classification for `Alg7Gen`

This file ports `ZpdDim7Classification.thm_nilpotent` to the `K`-valued
`Alg7Gen` encoding: every nilpotent algebra in the decomposition class is
isomorphic to one of the five nilpotent models.
-/

import Research.Zpd.NilFromAGen
import Research.Zpd.Dim7GenAssembly

set_option maxHeartbeats 4000000


namespace ZpdDim7ClassificationGen

open Zpd.Dim7

variable {K : Type*} [Field K]

lemma four_le_finrank_AnnL {A : Alg7Gen K} (h : Zpd.Dim7Gen.InDecompClass A) :
    4 ≤ Module.finrank K (Zpd.Dim7Gen.AnnL A) := by
  rcases h.2 with ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hX
  rw [Zpd.Dim7Gen.finrank_V7, hX1] at hsum
  have hX0dim : Module.finrank K X0 = 4 := by linarith
  calc 4 = Module.finrank K X0 := hX0dim.symm
    _ ≤ Module.finrank K (Zpd.Dim7Gen.AnnL A) := Submodule.finrank_mono hX0

lemma four_le_finrank_AnnR {A : Alg7Gen K} (h : Zpd.Dim7Gen.InDecompClass A) :
    4 ≤ Module.finrank K (Zpd.Dim7Gen.AnnR A) := by
  rcases h.2 with ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hY
  rw [Zpd.Dim7Gen.finrank_V7, hY1] at hsum
  have hY0dim : Module.finrank K Y0 = 4 := by linarith
  calc 4 = Module.finrank K Y0 := hY0dim.symm
    _ ≤ Module.finrank K (Zpd.Dim7Gen.AnnR A) := Submodule.finrank_mono hY0

/-- The five-form nilpotent classification for arbitrary `K`-valued tables. -/
theorem thm_nilpotent (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA : Zpd.Dim7Gen.InDecompClass A) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)) := by
  have hA2 : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5 := hA.1
  have hL : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4 :=
    le_antisymm (ZpdNilClassGen.finrank_AnnL_le_four A hnil hA2)
      (four_le_finrank_AnnL hA)
  have hR : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4 :=
    le_antisymm (ZpdNilClassGen.finrank_AnnR_le_four A hnil hA2)
      (four_le_finrank_AnnR hA)
  exact ZpdNilFromAGen.isIso_disjunction_of_nilpotent A hnil hA2 hL hR

end ZpdDim7ClassificationGen

