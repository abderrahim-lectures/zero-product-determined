import Research.Zpd.Dim7Gen

/-!
# Additional isomorphism transport for `K`-valued seven-dimensional tables

This module extends `Dim7Gen` with transport of cubes, two-sided
annihilators and membership in the decomposition class along `IsIso`.
-/

open Zpd.Dim7

namespace Zpd.Dim7Gen

variable {K : Type*} [Field K]

/-- Cubes are mapped by an algebra isomorphism. -/
lemma A3_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    A3 B = (A3 A).map e.toLinearMap :=
  apow_map e he 2

/-- Two-sided annihilators are mapped by an algebra isomorphism. -/
lemma AnnA_map {A B : Alg7Gen K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnA B = (AnnA A).map e.toLinearMap := by
  rw [AnnA, AnnA, AnnL_map e he, AnnR_map e he,
    Submodule.map_inf e.toLinearMap e.injective]

lemma finrank_A3_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    Module.finrank K (A3 A) = Module.finrank K (A3 B) := by
  rcases h with ⟨e, he⟩
  rw [A3_map e he, LinearEquiv.finrank_map_eq e (A3 A)]

lemma finrank_AnnA_eq_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    Module.finrank K (AnnA A) = Module.finrank K (AnnA B) := by
  rcases h with ⟨e, he⟩
  rw [AnnA_map e he, LinearEquiv.finrank_map_eq e (AnnA A)]

/-- Membership in the decomposition class is invariant under isomorphism. -/
lemma InDecompClass.of_iso {A B : Alg7Gen K} (h : IsIso A B)
    (hA : InDecompClass A) : InDecompClass B := by
  rcases hA with ⟨hA2, X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  rcases h with ⟨e, he⟩
  have hB2 : Module.finrank K (A2 B) = 5 := by
    rw [← finrank_A2_eq_of_iso (A := A) (B := B) ⟨e, he⟩]
    exact hA2
  refine ⟨hB2, X1.map e.toLinearMap, X0.map e.toLinearMap,
    Y1.map e.toLinearMap, Y0.map e.toLinearMap,
    Submodule.isCompl_map e hX, Submodule.isCompl_map e hY, ?_, ?_, ?_, ?_⟩
  · rw [AnnL_map e he]
    exact Submodule.map_mono hX0
  · rw [AnnR_map e he]
    exact Submodule.map_mono hY0
  · rw [LinearEquiv.finrank_map_eq e X1]
    exact hX1
  · rw [LinearEquiv.finrank_map_eq e Y1]
    exact hY1

lemma inDecompClass_iff_of_iso {A B : Alg7Gen K} (h : IsIso A B) :
    InDecompClass A ↔ InDecompClass B :=
  ⟨InDecompClass.of_iso h, InDecompClass.of_iso (isIso_symm h)⟩

end Zpd.Dim7Gen
