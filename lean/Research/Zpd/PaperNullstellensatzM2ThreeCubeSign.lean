import Research.Zpd.PaperNullstellensatzM2CubeBlockSign

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubeReduction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign

variable {F : Type*} [Field F]

/-- Two scalars have the same magnitude up to the only available field signs. -/
def SameAbs (a b : F) : Prop := b = a ∨ b = -a

/-- The four sign patterns of a three-term scalar relation. -/
def ThreeSignPattern (a b c : F) : Prop :=
  a + b + c = 0 ∨ a + b - c = 0 ∨ a - b + c = 0 ∨ a - b - c = 0

lemma threeSignPattern_of_eq_zero {a b c x y z : F}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    (h : a * x + b * y + c * z = 0) : ThreeSignPattern a b c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (Or.inl (by linear_combination h))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination -h)))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination -h)))
  · exact Or.inr (Or.inl (by linear_combination -h))
  · exact Or.inl (by linear_combination -h)

lemma eq_zero_or_three_mul_eq_zero_of_sameAbs_pattern {a b c : F}
    (hab : SameAbs a b) (hac : SameAbs a c)
    (h : ThreeSignPattern a b c) : a = 0 ∨ (3 : F) * a = 0 := by
  rcases hab with hb | hb <;> rcases hac with hc | hc
  all_goals subst b
  all_goals subst c
  all_goals rcases h with h | h | h | h
  all_goals first
    | (left; linear_combination h)
    | (left; linear_combination -h)
    | (right; linear_combination h)

lemma three_signed_ne_zero {a b c x y z : F}
    (ha : a ≠ 0) (hab : SameAbs a b) (hac : SameAbs a c) (h3 : (3 : F) ≠ 0)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    a * x + b * y + c * z ≠ 0 := by
  intro hzero
  have hpattern := threeSignPattern_of_eq_zero hx hy hz hzero
  rcases eq_zero_or_three_mul_eq_zero_of_sameAbs_pattern hab hac hpattern with ha0 | h3a
  · exact ha ha0
  · rcases mul_eq_zero.mp h3a with h30 | ha0
    · exact h3 h30
    · exact ha ha0


/-- Characteristic three realizes the exceptional three-sign cancellation,
showing that the nonvanishing hypothesis is sharp. -/
lemma three_signed_eq_zero_of_three_eq_zero {a x : F} (h3 : (3 : F) = 0) :
    a * x + a * x + a * x = 0 := by
  have hfactor : a * x + a * x + a * x = (3 : F) * (a * x) := by
    ring
  rw [hfactor, h3, zero_mul]

/-- Cube block sums with sign-equivalent coefficients cannot cancel at a block
where all three are nonzero, except in characteristic three. -/
lemma partSum_threeCube_ne_zero_of_sameAbs {m : ℕ}
    {l₁ l₂ l₃ : List (Edge m)} (hl₁ : DisjointEdges l₁)
    (hl₂ : DisjointEdges l₂) (hl₃ : DisjointEdges l₃)
    (w₁ w₂ w₃ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) {a b c : F} (ha : a ≠ 0)
    (hab : SameAbs a b) (hac : SameAbs a c) (h3 : (3 : F) ≠ 0)
    (h₁ : partSum (cubeVec (F := F) l₁ w₁) U σ ≠ 0)
    (h₂ : partSum (cubeVec (F := F) l₂ w₂) U σ ≠ 0)
    (h₃ : partSum (cubeVec (F := F) l₃ w₃) U σ ≠ 0) :
    partSum (a • cubeVec (F := F) l₁ w₁ + b • cubeVec (F := F) l₂ w₂ +
      c • cubeVec (F := F) l₃ w₃) U σ ≠ 0 := by
  have hx : partSum (cubeVec (F := F) l₁ w₁) U σ = 1 ∨
      partSum (cubeVec (F := F) l₁ w₁) U σ = -1 :=
    (partSum_cubeVec_eq_zero_or_one_or_neg hl₁ w₁ σ U).resolve_left h₁
  have hy : partSum (cubeVec (F := F) l₂ w₂) U σ = 1 ∨
      partSum (cubeVec (F := F) l₂ w₂) U σ = -1 :=
    (partSum_cubeVec_eq_zero_or_one_or_neg hl₂ w₂ σ U).resolve_left h₂
  have hz : partSum (cubeVec (F := F) l₃ w₃) U σ = 1 ∨
      partSum (cubeVec (F := F) l₃ w₃) U σ = -1 :=
    (partSum_cubeVec_eq_zero_or_one_or_neg hl₃ w₃ σ U).resolve_left h₃
  rw [partSum_add, partSum_add, partSum_smul, partSum_smul, partSum_smul]
  exact three_signed_ne_zero ha hab hac h3 hx hy hz

/-- The combined cube vector detects any common block with three nonzero
sign-equivalent contributions, outside characteristic three. -/
theorem detected_threeCube_of_sameAbs {m : ℕ}
    {l₁ l₂ l₃ : List (Edge m)} (hl₁ : DisjointEdges l₁)
    (hl₂ : DisjointEdges l₂) (hl₃ : DisjointEdges l₃)
    (w₁ w₂ w₃ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) {a b c : F} (ha : a ≠ 0)
    (hab : SameAbs a b) (hac : SameAbs a c) (h3 : (3 : F) ≠ 0)
    (h₁ : partSum (cubeVec (F := F) l₁ w₁) U σ ≠ 0)
    (h₂ : partSum (cubeVec (F := F) l₂ w₂) U σ ≠ 0)
    (h₃ : partSum (cubeVec (F := F) l₃ w₃) U σ ≠ 0) :
    Detected (a • cubeVec (F := F) l₁ w₁ + b • cubeVec (F := F) l₂ w₂ +
      c • cubeVec (F := F) l₃ w₃) U := by
  refine ⟨σ, ?_⟩
  exact partSum_threeCube_ne_zero_of_sameAbs hl₁ hl₂ hl₃ w₁ w₂ w₃ U σ
    ha hab hac h3 h₁ h₂ h₃


end Zpd.PaperM2.ThreeCubeReduction
