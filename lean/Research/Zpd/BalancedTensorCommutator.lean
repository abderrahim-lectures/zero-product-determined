import Research.Zpd.BalancedTensorAux

/-!
# Tensor-centrality and commutator identities (P43/P45)

This file augments `Research.Zpd.BalancedTensorAbstract` and
`Research.Zpd.BalancedTensorAux` with the remaining P43/P45 identities in the
tensor square of a solution ring `R` of the balanced tensor identity
`(a * b) ⊗ c = a ⊗ (b * c)`:

* `opposite_tensor_identity`: the swapped identity `(b * a) ⊗ c = a ⊗ (c * b)`;
* `cyclic_commutator_tensor`: `a ⊗ (b*c - c*b) = (c*a - a*c) ⊗ b`;
* `mul_tmul_eq_rotate`, `mul_swap_tmul_eq` and `triple_tensor_permutations`:
  product/single-factor tensors agree under permutations;
* `thm_tensor_commutator_vanishing_both`: `a ⊗ i = 0 = i ⊗ a` for every
  `i` in the commutator ideal `I(R)`;
* `tensor_commutator_map_zero` and `torsion_commutator_map_zero`: the
  canonical linear maps `R ⊗ I(R) → R ⊗ R` and `T(R) ⊗ I(R) → R ⊗ R` vanish;
* `A_tensor_I_subsingleton`: `(R/T(R)) ⊗ I(R)` is a subsingleton;
* `cor_torsion_free_abstract_strong`: strengthened torsion-free corollary.

All declarations live in `Zpd.BalancedTensorRing`.
-/

open scoped TensorProduct

namespace Zpd.BalancedTensorRing

universe u

section CommutatorIdentities

variable {R : Type u} [NonUnitalRing R]

/-- The opposite-ring form of the balanced identity (P43 Theorem 2.2):
`(b * a) ⊗ c = a ⊗ (c * b)`. -/
theorem opposite_tensor_identity (hbal : BalancedTensorIdentity R) (a b c : R) :
    (b * a) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (c * b) := by
  calc
    (b * a) ⊗ₜ[ℤ] c = b ⊗ₜ[ℤ] (a * c) := hbal b a c
    _ = (a * c) ⊗ₜ[ℤ] b :=
      (lem_tensor_central hbal (mul_mem_prodAddSubgroup a c) b).symm
    _ = a ⊗ₜ[ℤ] (c * b) := hbal a c b

/-- The commutator defect is cyclic (P43 Consequence 2.3):
`a ⊗ (b*c - c*b) = (c*a - a*c) ⊗ b`. -/
theorem cyclic_commutator_tensor (hbal : BalancedTensorIdentity R) (a b c : R) :
    a ⊗ₜ[ℤ] (b * c - c * b) = (c * a - a * c) ⊗ₜ[ℤ] b := by
  calc
    a ⊗ₜ[ℤ] (b * c - c * b) =
        a ⊗ₜ[ℤ] (b * c) - a ⊗ₜ[ℤ] (c * b) :=
      TensorProduct.tmul_sub a (b * c) (c * b)
    _ = (a * b) ⊗ₜ[ℤ] c - (a * c) ⊗ₜ[ℤ] b := by
      rw [← hbal a b c, ← hbal a c b]
    _ = (c * a) ⊗ₜ[ℤ] b - (a * c) ⊗ₜ[ℤ] b := by
      have hrot : (a * b) ⊗ₜ[ℤ] c = (c * a) ⊗ₜ[ℤ] b := by
        calc
          (a * b) ⊗ₜ[ℤ] c = c ⊗ₜ[ℤ] (a * b) := tmul_comm_of_mul hbal a b c
          _ = (c * a) ⊗ₜ[ℤ] b := (hbal c a b).symm
      rw [hrot]
    _ = (c * a - a * c) ⊗ₜ[ℤ] b :=
      (TensorProduct.sub_tmul (c * a) (a * c) b).symm

/-- Rotation of a product tensor: `(x * y) ⊗ z = (z * x) ⊗ y`. -/
theorem mul_tmul_eq_rotate (hbal : BalancedTensorIdentity R) (x y z : R) :
    (x * y) ⊗ₜ[ℤ] z = (z * x) ⊗ₜ[ℤ] y := by
  calc
    (x * y) ⊗ₜ[ℤ] z = z ⊗ₜ[ℤ] (x * y) := tmul_comm_of_mul hbal x y z
    _ = (z * x) ⊗ₜ[ℤ] y := (hbal z x y).symm

/-- Theorem `thm:tensor-commutator-vanishing` in both orders: for a solution
ring and every `a : R`, `i ∈ I(R)`, both `a ⊗ i` and `i ⊗ a` vanish in
`R ⊗_ℤ R`. -/
theorem thm_tensor_commutator_vanishing_both (hbal : BalancedTensorIdentity R) :
    ∀ (a : R) (i : commutatorSubmodule R),
      a ⊗ₜ[ℤ] (i : R) = 0 ∧ (i : R) ⊗ₜ[ℤ] a = 0 := by
  intro a i
  have hi : (i : R) ∈ commutatorIdeal R := mem_commutatorSubmodule.mp i.property
  refine ⟨?_, ?_⟩
  · exact thm_tensor_commutator_vanishing hbal a i
  · calc
      (i : R) ⊗ₜ[ℤ] a = a ⊗ₜ[ℤ] (i : R) :=
        tmul_comm_of_mem_commutatorIdeal hbal hi a
      _ = 0 := thm_tensor_commutator_vanishing hbal a i

/-- The commutator defect vanishes in both orders:
`a ⊗ (bc - cb) = 0 = (bc - cb) ⊗ a` for every solution ring. -/
theorem tensor_commutator_defect_zero_both (hbal : BalancedTensorIdentity R)
    (a b c : R) :
    a ⊗ₜ[ℤ] (b * c - c * b) = 0 ∧ (b * c - c * b) ⊗ₜ[ℤ] a = 0 := by
  refine ⟨?_, ?_⟩
  · exact tensor_commutator_defect_zero hbal a b c
  · exact (thm_tensor_commutator_vanishing_both hbal a
      ⟨b * c - c * b, mem_commutatorSubmodule.mpr
        (commutator_sub_mem_commutatorIdeal b c)⟩).2

/-- Swapping the two factors of a product in the tensor square does not change
it: `(x * y) ⊗ z = (y * x) ⊗ z`. -/
theorem mul_swap_tmul_eq (hbal : BalancedTensorIdentity R) (x y z : R) :
    (x * y) ⊗ₜ[ℤ] z = (y * x) ⊗ₜ[ℤ] z := by
  have hmem : x * y - y * x ∈ commutatorIdeal R :=
    commutator_sub_mem_commutatorIdeal x y
  let i : commutatorSubmodule R :=
    ⟨x * y - y * x, mem_commutatorSubmodule.mpr hmem⟩
  have hzero : (x * y - y * x) ⊗ₜ[ℤ] z = 0 :=
    (thm_tensor_commutator_vanishing_both hbal z i).2
  rw [TensorProduct.sub_tmul] at hzero
  exact sub_eq_zero.mp hzero

/-- All six ways of tensoring a product of two of `a, b, c` with the third
element coincide (the permuted triple tensors of P45 section 5, in their six
product/single-factor forms), stated as equalities with the common value
`(a * b) ⊗ c`. -/
theorem triple_tensor_permutations (hbal : BalancedTensorIdentity R) (a b c : R) :
    (a * b) ⊗ₜ[ℤ] c = (b * a) ⊗ₜ[ℤ] c ∧
    (a * b) ⊗ₜ[ℤ] c = (a * c) ⊗ₜ[ℤ] b ∧
    (a * b) ⊗ₜ[ℤ] c = (c * a) ⊗ₜ[ℤ] b ∧
    (a * b) ⊗ₜ[ℤ] c = (b * c) ⊗ₜ[ℤ] a ∧
    (a * b) ⊗ₜ[ℤ] c = (c * b) ⊗ₜ[ℤ] a := by
  have hswap : (a * b) ⊗ₜ[ℤ] c = (b * a) ⊗ₜ[ℤ] c :=
    mul_swap_tmul_eq hbal a b c
  have hrot : (a * b) ⊗ₜ[ℤ] c = (c * a) ⊗ₜ[ℤ] b :=
    mul_tmul_eq_rotate hbal a b c
  have hac : (a * b) ⊗ₜ[ℤ] c = (a * c) ⊗ₜ[ℤ] b := by
    calc
      (a * b) ⊗ₜ[ℤ] c = (c * a) ⊗ₜ[ℤ] b := hrot
      _ = (a * c) ⊗ₜ[ℤ] b := (mul_swap_tmul_eq hbal a c b).symm
  have hbc : (a * b) ⊗ₜ[ℤ] c = (b * c) ⊗ₜ[ℤ] a := by
    calc
      (a * b) ⊗ₜ[ℤ] c = (c * a) ⊗ₜ[ℤ] b := hrot
      _ = (b * c) ⊗ₜ[ℤ] a := mul_tmul_eq_rotate hbal c a b
  have hcb : (a * b) ⊗ₜ[ℤ] c = (c * b) ⊗ₜ[ℤ] a := by
    calc
      (a * b) ⊗ₜ[ℤ] c = (b * c) ⊗ₜ[ℤ] a := hbc
      _ = (c * b) ⊗ₜ[ℤ] a := mul_swap_tmul_eq hbal b c a
  exact ⟨hswap, hac, hrot, hbc, hcb⟩

/-- The canonical linear map `R ⊗ I(R) → R ⊗ R` induced by the inclusion
`I(R) ↪ R` is zero. -/
theorem tensor_commutator_map_zero (hbal : BalancedTensorIdentity R) :
    LinearMap.lTensor R (commutatorSubmodule R).subtype = 0 := by
  refine LinearMap.ext ?_
  intro z
  change (LinearMap.lTensor R (commutatorSubmodule R).subtype) z = 0
  refine TensorProduct.inductionOn z ?_ ?_
  · intro a i
    rw [LinearMap.lTensor_tmul]
    exact thm_tensor_commutator_vanishing hbal a i
  · intro z₁ z₂ h₁ h₂
    rw [map_add, h₁, h₂, add_zero]

/-- The canonical linear map `T(R) ⊗ I(R) → R ⊗ R` is zero. -/
theorem torsion_commutator_map_zero (hbal : BalancedTensorIdentity R) :
    TensorProduct.map (torsionSubmodule R).subtype
      (commutatorSubmodule R).subtype = 0 := by
  refine LinearMap.ext ?_
  intro z
  change (TensorProduct.map (torsionSubmodule R).subtype
    (commutatorSubmodule R).subtype) z = 0
  refine TensorProduct.inductionOn z ?_ ?_
  · intro t j
    rw [TensorProduct.map_tmul]
    have ht : (t : R) ∈ torsionIdeal R :=
      (mem_torsionIdeal _).mpr (mem_torsionSubmodule.mp t.property)
    have hj : (j : R) ∈ commutatorIdeal R :=
      mem_commutatorSubmodule.mp j.property
    exact (lem_torsion_commutator_image hbal ht hj).1
  · intro z₁ z₂ h₁ h₂
    rw [map_add, h₁, h₂, add_zero]

/-- `A ⊗ I = 0` in the strong form: `(R/T(R)) ⊗ I(R)` is a subsingleton. -/
theorem A_tensor_I_subsingleton (hbal : BalancedTensorIdentity R) :
    Subsingleton ((R ⧸ torsionSubmodule R) ⊗[ℤ] commutatorSubmodule R) := by
  refine ⟨fun z w => ?_⟩
  have hz : z = 0 := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro x j
      obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
      exact A_tensor_I_zero hbal a' j
    · intro z₁ z₂ h₁ h₂
      rw [h₁, h₂, add_zero]
  have hw : w = 0 := by
    refine TensorProduct.inductionOn w ?_ ?_
    · intro x j
      obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
      exact A_tensor_I_zero hbal a' j
    · intro z₁ z₂ h₁ h₂
      rw [h₁, h₂, add_zero]
  rw [hz, hw]

/-- In a torsion-free solution, the commutator submodule is a subsingleton. -/
theorem commutatorSubmodule_subsingleton_of_torsionFree [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) : Subsingleton (commutatorSubmodule R) := by
  refine ⟨fun i j => ?_⟩
  apply Subtype.ext
  rw [commutatorSubmodule_val_eq_zero_of_torsionFree hbal i,
    commutatorSubmodule_val_eq_zero_of_torsionFree hbal j]

/-- Strengthened Corollary `cor:torsion-free-abstract`: in a torsion-free
solution ring the commutator ideal is trivial, its commutator submodule is a
subsingleton, tensors with it vanish in both orders, and the canonical map
`R ⊗ I(R) → R ⊗ R` is zero. -/
theorem cor_torsion_free_abstract_strong [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) :
    commutatorIdeal R = ⊥ ∧
      Subsingleton (commutatorSubmodule R) ∧
      (∀ (a : R) (i : commutatorSubmodule R), a ⊗ₜ[ℤ] (i : R) = 0) ∧
      (∀ (a : R) (i : commutatorSubmodule R), (i : R) ⊗ₜ[ℤ] a = 0) ∧
      LinearMap.lTensor R (commutatorSubmodule R).subtype = 0 := by
  obtain ⟨hbot, h1, h2⟩ := cor_torsion_free_abstract hbal
  exact ⟨hbot, commutatorSubmodule_subsingleton_of_torsionFree hbal, h1, h2,
    tensor_commutator_map_zero hbal⟩

end CommutatorIdentities

end Zpd.BalancedTensorRing
