import Research.Zpd.PaperNullstellensatzM2PartitionRelationSpace
import Research.Zpd.PaperNullstellensatzM2BlockSubgroup
import Research.Zpd.PaperNullstellensatzM2ResidualGap

/-!
# Linear scalar functionals and subgroup-sum certificates

At a detected staircase block, the local proportionality scalar is unique.
We make it a linear functional on the whole target submodule, rather than a
family of arbitrarily chosen witnesses.  Residuals then have the expected
affine scalar formula.

Independently, we write a staircase symmetrizer as the ordinary sum over its
finite block subgroup.  Subgroup absorption gives exact square and nested
product formulas.  These formulas are valid in every characteristic and keep
the subgroup-cardinality factor explicit.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ResidualRelationCertificate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.PartitionRelationSpace
open Zpd.PaperM2.GroupAlgebra

universe u

variable {m d : ℕ} {F : Type u} [Field F]

/-- Evaluation of one staircase block sum is linear in the coefficient
vector. -/
noncomputable def blockEvaluation (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : (Equiv.Perm (Fin m) → F) →ₗ[F] F where
  toFun β := partSum β U σ
  map_add' β γ := partSum_add_relation β γ U σ
  map_smul' a β := by
    rw [partSum_smul_relation]
    rfl

/-- The ratio to a fixed reference block sum, viewed as a linear functional.
At a nonzero reference block this is the unique local partition scalar on
every member of the target submodule. -/
noncomputable def detectedScalar (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    (Equiv.Perm (Fin m) → F) →ₗ[F] F where
  toFun β := partSum β U σ * (partSum α U σ)⁻¹
  map_add' β γ := by
    rw [partSum_add_relation, add_mul]
  map_smul' a β := by
    rw [partSum_smul_relation, smul_eq_mul]
    change a * partSum β U σ * (partSum α U σ)⁻¹ =
      a * (partSum β U σ * (partSum α U σ)⁻¹)
    rw [mul_assoc]

/-- Restrict the detected-scalar functional to all targets satisfying the
partition relation with `α`. -/
noncomputable def localScalarOnTargets (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partitionTargetSubmodule α d →ₗ[F] F :=
  (detectedScalar α U σ).comp (partitionTargetSubmodule α d).subtype

/-- On a detected allowed block, the functional value reconstructs every
block sum of the target.  In particular its value is independent of the
chosen nonzero reference word. -/
theorem partSum_eq_localScalarOnTargets
    {α : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    (hU : U.card < d) {σ : Equiv.Perm (Fin m)}
    (hσ : partSum α U σ ≠ 0) (β : partitionTargetSubmodule α d)
    (τ : Equiv.Perm (Fin m)) :
    partSum (β : Equiv.Perm (Fin m) → F) U τ =
      localScalarOnTargets α U σ β * partSum α U τ := by
  obtain ⟨lam, hlam⟩ := β.property U hU
  have hratio : partSum (β : Equiv.Perm (Fin m) → F) U σ *
      (partSum α U σ)⁻¹ = lam := by
    calc
      partSum (β : Equiv.Perm (Fin m) → F) U σ * (partSum α U σ)⁻¹ =
          (lam * partSum α U σ) * (partSum α U σ)⁻¹ := by rw [hlam σ]
      _ = lam := by rw [mul_assoc, mul_inv_cancel₀ hσ, mul_one]
  change partSum (β : Equiv.Perm (Fin m) → F) U τ =
    (partSum (β : Equiv.Perm (Fin m) → F) U σ * (partSum α U σ)⁻¹) *
      partSum α U τ
  rw [hratio]
  exact hlam τ

/-- The source itself has local scalar one. -/
theorem localScalarOnTargets_self
    {α : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α U σ ≠ 0) :
    localScalarOnTargets (d := d) α U σ
      ⟨α, partitionTargetSubmodule_self (d := d) α⟩ = 1 := by
  change partSum α U σ * (partSum α U σ)⁻¹ = 1
  exact mul_inv_cancel₀ hσ

/-- Package a residual as an element of the target submodule. -/
noncomputable def residualTarget {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) (lam : F) : partitionTargetSubmodule α d :=
  ⟨residual α β lam, by
    intro U hU
    obtain ⟨lamU, hlamU⟩ := hP U hU
    refine ⟨lamU - lam, ?_⟩
    intro σ
    rw [partSum_residual, hlamU σ, sub_mul]⟩

/-- The local scalar is shifted exactly by the residual subtraction. -/
theorem localScalarOnTargets_residual
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (lam : F) {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α U σ ≠ 0) :
    localScalarOnTargets α U σ (residualTarget hP lam) =
      localScalarOnTargets α U σ ⟨β, hP⟩ - lam := by
  change detectedScalar α U σ (residual α β lam) = detectedScalar α U σ β - lam
  unfold detectedScalar
  change partSum (residual α β lam) U σ * (partSum α U σ)⁻¹ =
    partSum β U σ * (partSum α U σ)⁻¹ - lam
  rw [partSum_residual, sub_mul, mul_assoc, mul_inv_cancel₀ hσ, mul_one]

/-- A residual target is undetected on an allowed set precisely when its
local scalar there is zero. -/
theorem detected_residualTarget_iff_localScalar_ne_zero
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (lam : F) {U : Finset (Fin m)} (hU : U.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α U σ ≠ 0) :
    Detected (residual α β lam) U ↔
      localScalarOnTargets α U σ (residualTarget hP lam) ≠ 0 := by
  constructor
  · intro hdet hz
    obtain ⟨τ, hτ⟩ := hdet
    apply hτ
    have hblock := partSum_eq_localScalarOnTargets hU hσ
      (residualTarget hP lam) τ
    change partSum (residual α β lam) U τ =
      localScalarOnTargets α U σ (residualTarget hP lam) * partSum α U τ at hblock
    rw [hblock, hz, zero_mul]
  · intro hne
    obtain ⟨lamU, hlamU⟩ := hP U hU
    have hβscalar : localScalarOnTargets α U σ ⟨β, hP⟩ = lamU := by
      apply mul_right_cancel₀ hσ
      have hblock := partSum_eq_localScalarOnTargets hU hσ ⟨β, hP⟩ σ
      exact hblock.symm.trans (hlamU σ)
    have hshift := localScalarOnTargets_residual hP lam hσ
    rw [hβscalar] at hshift
    have hfactor : lamU - lam ≠ 0 := by
      rw [← hshift]
      exact hne
    refine ⟨σ, ?_⟩
    rw [partSum_residual, hlamU σ, ← sub_mul]
    exact mul_ne_zero hfactor hσ

/-- Coarsening identifies the detected-scalar functionals themselves, not
merely arbitrarily chosen local witnesses. -/
theorem localScalarOnTargets_eq_of_subset
    {α : Equiv.Perm (Fin m) → F} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (hU : U.card < d) (hV : V.card < d)
    {σ ρ : Equiv.Perm (Fin m)}
    (hσ : partSum α U σ ≠ 0) (hρ : partSum α V ρ ≠ 0)
    (β : partitionTargetSubmodule α d) :
    localScalarOnTargets α U σ β = localScalarOnTargets α V ρ β := by
  have hscalarU := partSum_eq_localScalarOnTargets hU hσ β
  have hscalarV := partSum_eq_localScalarOnTargets hV hρ β
  exact lam_eq_of_subset hUV hscalarU hscalarV σ hσ

end Zpd.PaperM2.ResidualRelationCertificate

namespace Zpd.PaperM2.ResidualRelationCertificate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra

universe u

variable {F : Type u} [Field F]

/-- The inverse signs in the canonical block symmetrizer can be removed by
reindexing the finite subgroup sum by inversion. -/
theorem blockSymmetrizer_eq_sum_noninv {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    blockSymmetrizer F U σ =
      ∑ π : blockSubgroup U σ, MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) := by
  unfold blockSymmetrizer
  apply Finset.sum_bij (fun π _hπ => π⁻¹)
  · intro π _hπ
    exact Finset.mem_univ _
  · intro π _hπ ρ _hρ heq
    exact inv_injective heq
  · intro π _hπ
    refine ⟨π⁻¹, Finset.mem_univ _, ?_⟩
    exact inv_inv π
  · intro π _hπ
    simp only [Subgroup.coe_inv]

/-- Left multiplication by a member of a finite subgroup leaves its ordinary
subgroup sum unchanged. -/
theorem single_mem_mul_blockSymmetrizer {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (π : blockSubgroup U σ) :
    MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) *
        blockSymmetrizer F U σ = blockSymmetrizer F U σ := by
  rw [blockSymmetrizer_eq_sum_noninv, Finset.mul_sum]
  apply Finset.sum_bij (fun ρ _hρ => π * ρ)
  · intro ρ _hρ
    exact Finset.mem_univ _
  · intro ρ _hρ η _hη heq
    exact mul_left_cancel heq
  · intro ρ _hρ
    refine ⟨π⁻¹ * ρ, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    group
  · intro ρ _hρ
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl

/-- Right multiplication by a member of a finite subgroup leaves its ordinary
subgroup sum unchanged. -/
theorem blockSymmetrizer_mul_single_mem {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (π : blockSubgroup U σ) :
    blockSymmetrizer F U σ *
        MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) =
      blockSymmetrizer F U σ := by
  rw [blockSymmetrizer_eq_sum_noninv, Finset.sum_mul]
  apply Finset.sum_bij (fun ρ _hρ => ρ * π)
  · intro ρ _hρ
    exact Finset.mem_univ _
  · intro ρ _hρ η _hη heq
    exact mul_right_cancel heq
  · intro ρ _hρ
    refine ⟨ρ * π⁻¹, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    group
  · intro ρ _hρ
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl

/-- The square of a staircase symmetrizer is its subgroup cardinality times
itself.  No nonvanishing assumption on that cardinality is made. -/
theorem blockSymmetrizer_sq {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    blockSymmetrizer F U σ * blockSymmetrizer F U σ =
      (Fintype.card (blockSubgroup U σ) : F) • blockSymmetrizer F U σ := by
  have hsum := blockSymmetrizer_eq_sum_noninv (F := F) U σ
  calc
    blockSymmetrizer F U σ * blockSymmetrizer F U σ =
        (∑ π : blockSubgroup U σ,
          MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F)) *
            blockSymmetrizer F U σ := by rw [← hsum]
    _ = ∑ π : blockSubgroup U σ,
        MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) *
          blockSymmetrizer F U σ := by rw [Finset.sum_mul]
    _ = ∑ _π : blockSubgroup U σ, blockSymmetrizer F U σ := by
      apply Finset.sum_congr rfl
      intro π _hπ
      exact single_mem_mul_blockSymmetrizer U σ π
    _ = (Fintype.card (blockSubgroup U σ) : F) • blockSymmetrizer F U σ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- Finer staircase blocks have smaller block subgroups. -/
theorem blockSubgroup_mono {m : ℕ} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (σ : Equiv.Perm (Fin m)) :
    blockSubgroup V σ ≤ blockSubgroup U σ := by
  intro π hπ
  exact fun a b hab => hπ a b (hab.imp (fun ha => hUV ha) (fun hb => hUV hb))

/-- Nested symmetrizers satisfy the exact absorption formula. -/
theorem blockSymmetrizer_mul_of_subset {m : ℕ} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (σ : Equiv.Perm (Fin m)) :
    blockSymmetrizer F U σ * blockSymmetrizer F V σ =
      (Fintype.card (blockSubgroup V σ) : F) • blockSymmetrizer F U σ := by
  have hsum := blockSymmetrizer_eq_sum_noninv (F := F) V σ
  calc
    blockSymmetrizer F U σ * blockSymmetrizer F V σ =
        blockSymmetrizer F U σ * ∑ π : blockSubgroup V σ,
          MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) := by rw [← hsum]
    _ = ∑ π : blockSubgroup V σ, blockSymmetrizer F U σ *
        MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) := by
      rw [Finset.mul_sum]
    _ = ∑ _π : blockSubgroup V σ, blockSymmetrizer F U σ := by
      apply Finset.sum_congr rfl
      intro π _hπ
      let πU : blockSubgroup U σ := ⟨π, blockSubgroup_mono hUV σ π.property⟩
      exact blockSymmetrizer_mul_single_mem U σ πU
    _ = (Fintype.card (blockSubgroup V σ) : F) • blockSymmetrizer F U σ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- The same nested absorption holds in the opposite multiplication order. -/
theorem blockSymmetrizer_mul_of_subset_right {m : ℕ} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (σ : Equiv.Perm (Fin m)) :
    blockSymmetrizer F V σ * blockSymmetrizer F U σ =
      (Fintype.card (blockSubgroup V σ) : F) • blockSymmetrizer F U σ := by
  have hsum := blockSymmetrizer_eq_sum_noninv (F := F) V σ
  calc
    blockSymmetrizer F V σ * blockSymmetrizer F U σ =
        (∑ π : blockSubgroup V σ,
          MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F)) *
            blockSymmetrizer F U σ := by rw [← hsum]
    _ = ∑ π : blockSubgroup V σ,
        MonoidAlgebra.single (π : Equiv.Perm (Fin m)) (1 : F) *
          blockSymmetrizer F U σ := by rw [Finset.sum_mul]
    _ = ∑ _π : blockSubgroup V σ, blockSymmetrizer F U σ := by
      apply Finset.sum_congr rfl
      intro π _hπ
      let πU : blockSubgroup U σ := ⟨π, blockSubgroup_mono hUV σ π.property⟩
      exact single_mem_mul_blockSymmetrizer U σ πU
    _ = (Fintype.card (blockSubgroup V σ) : F) • blockSymmetrizer F U σ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- The subgroup-normalized staircase symmetrizer.  It is idempotent whenever
the subgroup cardinality is nonzero in the coefficient field. -/
noncomputable def normalizedBlockSymmetrizer {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  (Fintype.card (blockSubgroup U σ) : F)⁻¹ • blockSymmetrizer F U σ

/-- Idempotence of the normalized symmetrizer, with the exact characteristic
hypothesis needed to invert the subgroup cardinality. -/
theorem normalizedBlockSymmetrizer_idempotent {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m))
    (hcard : (Fintype.card (blockSubgroup U σ) : F) ≠ 0) :
    IsIdempotentElem (normalizedBlockSymmetrizer (F := F) U σ) := by
  unfold IsIdempotentElem normalizedBlockSymmetrizer
  rw [smul_mul_smul_comm, blockSymmetrizer_sq, smul_smul]
  have hfactor : (Fintype.card (blockSubgroup U σ) : F)⁻¹ *
      (Fintype.card (blockSubgroup U σ) : F)⁻¹ *
        (Fintype.card (blockSubgroup U σ) : F) =
      (Fintype.card (blockSubgroup U σ) : F)⁻¹ := by
    calc
      (Fintype.card (blockSubgroup U σ) : F)⁻¹ *
          (Fintype.card (blockSubgroup U σ) : F)⁻¹ *
            (Fintype.card (blockSubgroup U σ) : F) =
          (Fintype.card (blockSubgroup U σ) : F)⁻¹ *
            ((Fintype.card (blockSubgroup U σ) : F)⁻¹ *
              (Fintype.card (blockSubgroup U σ) : F)) := by rw [mul_assoc]
      _ = (Fintype.card (blockSubgroup U σ) : F)⁻¹ * 1 := by
        rw [inv_mul_cancel₀ hcard]
      _ = (Fintype.card (blockSubgroup U σ) : F)⁻¹ := mul_one _
  rw [hfactor]

/-- Right multiplication by a normalized staircase symmetrizer, as a linear
projection on the symmetric-group algebra. -/
noncomputable def blockProjection {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    Module.End F (MonoidAlgebra F (Equiv.Perm (Fin m))) :=
  LinearMap.mulRight F (normalizedBlockSymmetrizer (F := F) U σ)

/-- The right symmetrizer map is an idempotent linear projection whenever its
normalizing subgroup cardinality is invertible. -/
theorem blockProjection_idempotent {m : ℕ} (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m))
    (hcard : (Fintype.card (blockSubgroup U σ) : F) ≠ 0) :
    IsIdempotentElem (blockProjection (F := F) U σ) := by
  unfold IsIdempotentElem
  apply LinearMap.ext
  intro x
  change (x * normalizedBlockSymmetrizer (F := F) U σ) *
    normalizedBlockSymmetrizer (F := F) U σ =
      x * normalizedBlockSymmetrizer (F := F) U σ
  rw [mul_assoc, normalizedBlockSymmetrizer_idempotent U σ hcard]

/-- At the anchor word, the normalized projection coefficient is exactly the
canonical staircase block sum divided by the subgroup cardinality. -/
theorem blockProjection_coeff_toPermAlgebra {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    (blockProjection (F := F) U σ (toPermAlgebra γ)).coeff σ =
      (Fintype.card (blockSubgroup U σ) : F)⁻¹ * partSum γ U σ := by
  change (toPermAlgebra γ * normalizedBlockSymmetrizer (F := F) U σ).coeff σ = _
  rw [normalizedBlockSymmetrizer, mul_smul_comm, MonoidAlgebra.coeff_smul,
    smul_apply, Zpd.PaperM2.GroupAlgebra.coeff_mul_blockSymmetrizer F γ U σ]
  rfl

/-- At a detecting word, zero residual local scalar is equivalent to
vanishing of the residual's normalized projection coefficient at that same
anchor.  No assertion is made about translated-coset coefficients. -/
theorem residual_blockProjection_coeff_eq_zero
    {m d : ℕ} {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) (lam : F)
    {U : Finset (Fin m)} (hU : U.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α U σ ≠ 0)
    (hz : localScalarOnTargets α U σ (residualTarget hP lam) = 0) :
    (blockProjection (F := F) U σ
      (toPermAlgebra (residual α β lam))).coeff σ = 0 := by
  rw [blockProjection_coeff_toPermAlgebra]
  have hblock := partSum_eq_localScalarOnTargets hU hσ
    (residualTarget hP lam) σ
  change partSum (residual α β lam) U σ =
    localScalarOnTargets α U σ (residualTarget hP lam) * partSum α U σ at hblock
  rw [hblock, hz, zero_mul, mul_zero]

end Zpd.PaperM2.ResidualRelationCertificate
