import Research.Zpd.PaperNullstellensatzM2ResidualRelationCertificate

/-!
# Translated and double-coset certificates for staircase blocks

The canonical residual-relation module computes a block-symmetrized coefficient
only at the anchor word.  This module computes it at every word and then gives
the corresponding exact convolution formula for two, possibly nonnested,
block symmetrizers.  The formulas are characteristic-free and keep every
translated-coset summand explicit.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DoubleCosetCertificate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.ResidualRelationCertificate

universe u
variable {F : Type u} [Field F]

/-- Staircase blocks at equivalent anchors have exactly the same words. -/
theorem blockWords_eq_of_sameBlock {m : ℕ} {U : Finset (Fin m)}
    {σ ρ : Equiv.Perm (Fin m)} (h : SameBlock U σ ρ) :
    blockWords U σ = blockWords U ρ := by
  -- Membership is the canonical equivalence relation on staircase blocks.
  ext τ
  simp only [blockWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hτ
    exact sameBlock_trans (sameBlock_symm h) hτ
  · intro hτ
    exact sameBlock_trans h hτ

/-- The right-stabilizer subgroup is independent of the anchor within one
staircase block.  The proof uses right cosets, avoiding any new assertion
that right multiplication preserves arbitrary incident comparisons. -/
theorem blockSubgroup_eq_of_sameBlock {m : ℕ} {U : Finset (Fin m)}
    {σ ρ : Equiv.Perm (Fin m)} (h : SameBlock U σ ρ) :
    blockSubgroup U σ = blockSubgroup U ρ := by
  have hblocks : blockWords U σ = blockWords U ρ := blockWords_eq_of_sameBlock h
  have hσblock : σ ∈ blockWords U ρ := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ σ, sameBlock_symm h⟩
  have hshift : ρ⁻¹ * σ ∈ blockSubgroup U ρ :=
    (mem_blockWords_iff U ρ σ).mp hσblock
  ext π
  constructor
  · intro hπ
    have hπblock : σ * π ∈ blockWords U σ := by
      apply (mem_blockWords_iff U σ (σ * π)).mpr
      have hcancel : σ⁻¹ * (σ * π) = π := by
        group
      rw [hcancel]
      exact hπ
    rw [hblocks] at hπblock
    have hmul := (mem_blockWords_iff U ρ (σ * π)).mp hπblock
    have hfactor : ρ⁻¹ * (σ * π) = (ρ⁻¹ * σ) * π := by
      group
    rw [hfactor] at hmul
    exact (mul_mem_cancel_left hshift).mp hmul
  · intro hπ
    have hmul : (ρ⁻¹ * σ) * π ∈ blockSubgroup U ρ :=
      (blockSubgroup U ρ).mul_mem hshift hπ
    have hπblock : σ * π ∈ blockWords U ρ := by
      apply (mem_blockWords_iff U ρ (σ * π)).mpr
      have hfactor : ρ⁻¹ * (σ * π) = (ρ⁻¹ * σ) * π := by
        group
      rw [hfactor]
      exact hmul
    rw [← hblocks] at hπblock
    have hresult := (mem_blockWords_iff U σ (σ * π)).mp hπblock
    have hcancel : σ⁻¹ * (σ * π) = π := by
      group
    rwa [hcancel] at hresult

/-- The staircase symmetrizer itself is independent of the anchor within a
block. -/
theorem blockSymmetrizer_eq_of_sameBlock {m : ℕ} {U : Finset (Fin m)}
    {σ ρ : Equiv.Perm (Fin m)} (h : SameBlock U σ ρ) :
    blockSymmetrizer F U σ = blockSymmetrizer F U ρ := by
  -- Only the subgroup index changes in the defining finite sum.
  unfold blockSymmetrizer
  rw [blockSubgroup_eq_of_sameBlock h]

/-- Right multiplication of an arbitrary symmetric-group algebra element by a
staircase symmetrizer is a sum over translated coefficients. -/
theorem coeff_mul_blockSymmetrizer_at_element {m : ℕ}
    (x : MonoidAlgebra F (Equiv.Perm (Fin m))) (U : Finset (Fin m))
    (σ ρ : Equiv.Perm (Fin m)) :
    (x * blockSymmetrizer F U σ).coeff ρ =
      ∑ π : blockSubgroup U σ, x.coeff (ρ * (π : Equiv.Perm (Fin m))⁻¹) := by
  -- Reindex the inverse subgroup sum before expanding the coefficient.
  rw [blockSymmetrizer_eq_sum_noninv, Finset.mul_sum, MonoidAlgebra.coeff_sum]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro π _hπ
  -- A single right multiplier contributes at the uniquely translated word.
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]

/-- Right multiplication by a staircase symmetrizer, evaluated at an arbitrary
word, is the sum over the translated block subgroup.  At `ρ = σ` this recovers
the canonical staircase block sum. -/
theorem coeff_mul_blockSymmetrizer_at {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ ρ : Equiv.Perm (Fin m)) :
    ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff ρ =
      ∑ π : blockSubgroup U σ, γ (ρ * (π : Equiv.Perm (Fin m))⁻¹) := by
  -- Reindex the inverse subgroup sum before expanding the coefficient.
  rw [blockSymmetrizer_eq_sum_noninv, Finset.mul_sum, MonoidAlgebra.coeff_sum]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro π _hπ
  -- A single right multiplier contributes at the uniquely translated word.
  rw [MonoidAlgebra.coeff_mul_single_apply, coeff_toPermAlgebra, mul_one]

/-- On the block itself, the translated-coset formula is the ordinary
staircase block sum at the evaluation word. -/
theorem coeff_mul_blockSymmetrizer_at_of_sameBlock {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    {σ ρ : Equiv.Perm (Fin m)} (h : SameBlock U σ ρ) :
    ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff ρ = partSum γ U ρ := by
  -- Move the symmetrizer anchor to the evaluation word, then use the
  -- canonical anchor-coefficient theorem.
  rw [blockSymmetrizer_eq_of_sameBlock h]
  exact coeff_mul_blockSymmetrizer F γ U ρ

/-- **Double-coset convolution certificate.**  Two arbitrary staircase block
symmetrizers give the displayed double sum of translated coefficients.  No
inclusion between `U` and `V` is assumed. -/
theorem coeff_mul_blockSymmetrizer_mul_blockSymmetrizer_at {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U V : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) :
    (((toPermAlgebra γ) * blockSymmetrizer F U σ) *
        blockSymmetrizer F V τ).coeff ρ =
      ∑ η : blockSubgroup V τ, ∑ π : blockSubgroup U σ,
        γ (ρ * (η : Equiv.Perm (Fin m))⁻¹ * (π : Equiv.Perm (Fin m))⁻¹) := by
  -- Expand both subgroup sums and collect the two finite coefficient sums.
  rw [blockSymmetrizer_eq_sum_noninv U σ, blockSymmetrizer_eq_sum_noninv V τ]
  simp only [Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.coeff_sum]
  rw [sum_apply]
  -- Multiplication expands with the right subgroup sum outermost.
  apply Finset.sum_congr rfl
  intro η _hη
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro π _hπ
  -- The two basis multipliers compose, so their inverse translations appear
  -- in the reverse order in the coefficient formula.
  rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_mul_single_apply, coeff_toPermAlgebra, mul_one]
  have hgroup : ((π : Equiv.Perm (Fin m)) * (η : Equiv.Perm (Fin m)))⁻¹ =
      (η : Equiv.Perm (Fin m))⁻¹ * (π : Equiv.Perm (Fin m))⁻¹ := by
    group
  rw [hgroup, mul_assoc]

/-- The product of two staircase symmetrizers has an exact representation-fiber
multiplicity at every group element.  The natural-number cardinality is cast
into the coefficient field, so no characteristic restriction is hidden. -/
theorem coeff_blockSymmetrizer_mul_blockSymmetrizer {m : ℕ}
    (U V : Finset (Fin m)) (σ τ ξ : Equiv.Perm (Fin m)) :
    (blockSymmetrizer F U σ * blockSymmetrizer F V τ).coeff ξ =
      (Fintype.card {p : blockSubgroup U σ × blockSubgroup V τ //
        ξ = (p.1 : Equiv.Perm (Fin m)) * (p.2 : Equiv.Perm (Fin m))} : F) := by
  -- Expand the two subgroup sums into basis elements and evaluate their
  -- coefficients as indicators of the representation equation.
  rw [blockSymmetrizer_eq_sum_noninv U σ, blockSymmetrizer_eq_sum_noninv V τ]
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    one_mul, MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  -- Count the same representation fiber as a finite subtype, first as a
  -- filtered product and then as the displayed iterated sum.
  rw [Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Representation fibers are nonempty exactly on Mathlib's identity double
coset of the two staircase subgroups.  This natural-number support statement
is independent of any cancellation after casting into the field. -/
theorem card_representationFiber_pos_iff_mem_doubleCoset {m : ℕ}
    (U V : Finset (Fin m)) (σ τ ξ : Equiv.Perm (Fin m)) :
    0 < Fintype.card {p : blockSubgroup U σ × blockSubgroup V τ //
      ξ = (p.1 : Equiv.Perm (Fin m)) * (p.2 : Equiv.Perm (Fin m))} ↔
      ξ ∈ DoubleCoset.doubleCoset 1
        (blockSubgroup U σ : Set (Equiv.Perm (Fin m)))
        (blockSubgroup V τ : Set (Equiv.Perm (Fin m))) := by
  -- A positive finite cardinality is precisely a exhibited representation.
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨h, k⟩, hξ⟩
    apply DoubleCoset.mem_doubleCoset.mpr
    refine ⟨h, h.property, k, k.property, ?_⟩
    calc
      ξ = (h : Equiv.Perm (Fin m)) * (k : Equiv.Perm (Fin m)) := hξ
      _ = (h : Equiv.Perm (Fin m)) * 1 * (k : Equiv.Perm (Fin m)) := by
        group
  · intro hξ
    obtain ⟨h, hh, k, hk, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hξ
    refine ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, ?_⟩
    calc
      ξ = h * 1 * k := hEq
      _ = h * k := by
        group

/-- The double-coset convolution is affine in the coefficient vector.  In
particular, a residual convolution is the target convolution minus the scaled
source convolution, with no anchor or nesting restriction. -/
theorem coeff_residual_mul_blockSymmetrizer_mul_blockSymmetrizer_at {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (lam : F) (U V : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) :
    (((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ) *
        blockSymmetrizer F V τ).coeff ρ =
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
        blockSymmetrizer F V τ).coeff ρ -
      lam * (((toPermAlgebra α) * blockSymmetrizer F U σ) *
        blockSymmetrizer F V τ).coeff ρ := by
  -- Expand all three convolutions and distribute subtraction and scalar
  -- multiplication through the two finite sums.
  rw [coeff_mul_blockSymmetrizer_mul_blockSymmetrizer_at,
    coeff_mul_blockSymmetrizer_mul_blockSymmetrizer_at,
    coeff_mul_blockSymmetrizer_mul_blockSymmetrizer_at]
  simp_rw [Zpd.PaperM2.PartitionKernel.residual, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Nonnested double-coset relation certificate.**  Suppose every translated
word needed in the second symmetrization either returns to the original
`U`-block or has both translated coefficients zero.  Then the local scalar
supplied by `PartitionProp` at `U` propagates through the second, arbitrary
block symmetrizer.  In particular this applies to union-seven pairs whenever
the displayed finite term certificate holds; no nesting is assumed. -/
theorem exists_smul_doubleCoset_coeff_of_partitionProp_of_termCertificate
    {m d : ℕ} {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    (V : Finset (Fin m)) (σ τ ρ : Equiv.Perm (Fin m))
    (hcert : ∀ η : blockSubgroup V τ,
      let w := ρ * (η : Equiv.Perm (Fin m))⁻¹
      SameBlock U σ w ∨
        (((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w = 0 ∧
          ((toPermAlgebra β) * blockSymmetrizer F U σ).coeff w = 0)) :
    ∃ lam : F,
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
          blockSymmetrizer F V τ).coeff ρ =
        lam * (((toPermAlgebra α) * blockSymmetrizer F U σ) *
          blockSymmetrizer F V τ).coeff ρ := by
  obtain ⟨lam, hlam⟩ := hP U hU
  refine ⟨lam, ?_⟩
  -- Only the right subgroup sum is needed; its terms are exactly the words
  -- covered by the finite certificate.
  rw [coeff_mul_blockSymmetrizer_at_element,
    coeff_mul_blockSymmetrizer_at_element, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _hη
  rcases hcert η with hsame | ⟨hαzero, hβzero⟩
  · calc
      ((toPermAlgebra β) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) =
          partSum β U (ρ * (η : Equiv.Perm (Fin m))⁻¹) :=
        coeff_mul_blockSymmetrizer_at_of_sameBlock β U hsame
      _ = lam * partSum α U (ρ * (η : Equiv.Perm (Fin m))⁻¹) := hlam _
      _ = lam * ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) := by
        rw [coeff_mul_blockSymmetrizer_at_of_sameBlock α U hsame]
  · rw [hβzero, hαzero, mul_zero]

end Zpd.PaperM2.DoubleCosetCertificate
