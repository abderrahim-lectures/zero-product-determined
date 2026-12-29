import Research.Zpd.PaperNullstellensatzM2DoubleCosetCertificate
import Research.Zpd.PaperNullstellensatzM2Q6ResidualDetection
import Research.Zpd.PaperNullstellensatzM2SeparatorTransport

/-!
# Transported staircase blocks and the q=6 finite certificate

A right block-symmetrized coefficient at an arbitrary word is an ordinary
staircase block sum after transporting the retained labels.  This module makes
that label transport explicit and uses it to reduce the nonnested finite
return-or-joint-zero certificate to pointwise block-sum vanishing.  The q=6
tripartite detection formula controls which transported label sets can be
detected, but does not by itself prove that a particular block sum vanishes.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedCertificate

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.DoubleCosetCertificate

universe u
variable {F : Type u} [Field F]

/-- Right multiplication by a staircase symmetrizer, evaluated at `w`, is the
ordinary staircase block sum at `w` for the labels transported by `w * σ⁻¹`.
At `w = σ` the transported label set is the original one. -/
theorem coeff_mul_blockSymmetrizer_at_eq_partSum_image {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ w : Equiv.Perm (Fin m)) :
    ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff w =
      partSum γ (U.image (w * σ⁻¹)) w := by
  rw [coeff_mul_blockSymmetrizer_at]
  unfold partSum
  let ρ : Equiv.Perm (Fin m) := w * σ⁻¹
  have hρσ : ρ * σ = w := by
    dsimp [ρ]
    group
  refine Finset.sum_bij
    (s := (Finset.univ : Finset (blockSubgroup U σ)))
    (t := Finset.univ.filter (fun τ => SameBlock (U.image (w * σ⁻¹)) w τ))
    (f := fun π : blockSubgroup U σ => γ (w * (π : Equiv.Perm (Fin m))⁻¹))
    (g := fun τ : Equiv.Perm (Fin m) => γ τ)
    (fun π _hπ => w * (π : Equiv.Perm (Fin m))⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hπinv : (π : Equiv.Perm (Fin m))⁻¹ ∈ blockSubgroup U σ :=
      (blockSubgroup U σ).inv_mem π.property
    have hblock : SameBlock U σ (σ * (π : Equiv.Perm (Fin m))⁻¹) :=
      (mem_blockSubgroup_iff U σ _).mp hπinv
    have hrelabel := Zpd.PaperM2.SeparatorTransport.sameBlock_relabel ρ hblock
    rw [hρσ] at hrelabel
    have hword : ρ * (σ * (π : Equiv.Perm (Fin m))⁻¹) =
        w * (π : Equiv.Perm (Fin m))⁻¹ := by
      rw [← mul_assoc, hρσ]
    rwa [hword] at hrelabel
  · intro π _hπ κ _hκ heq
    apply Subtype.ext
    have hinv : (π : Equiv.Perm (Fin m))⁻¹ = (κ : Equiv.Perm (Fin m))⁻¹ := by
      calc
        (π : Equiv.Perm (Fin m))⁻¹ = w⁻¹ * (w * (π : Equiv.Perm (Fin m))⁻¹) := by
          group
        _ = w⁻¹ * (w * (κ : Equiv.Perm (Fin m))⁻¹) := by rw [heq]
        _ = (κ : Equiv.Perm (Fin m))⁻¹ := by group
    exact inv_injective hinv
  · intro τ hτ
    obtain ⟨_hτuniv, hτblock⟩ := Finset.mem_filter.mp hτ
    let π : Equiv.Perm (Fin m) := τ⁻¹ * w
    have hword : σ * (π : Equiv.Perm (Fin m))⁻¹ = ρ⁻¹ * τ := by
      dsimp [π, ρ]
      group
    have hbase : SameBlock U σ (ρ⁻¹ * τ) := by
      apply (Zpd.PaperM2.SeparatorTransport.sameBlock_relabel_iff ρ σ (ρ⁻¹ * τ) U).mp
      have hfirst : ρ * σ = w := hρσ
      have hsecond : ρ * (ρ⁻¹ * τ) = τ := by group
      rw [hfirst, hsecond]
      exact hτblock
    have hπinv : (π : Equiv.Perm (Fin m))⁻¹ ∈ blockSubgroup U σ := by
      apply (mem_blockSubgroup_iff U σ _).mpr
      rwa [hword]
    have hπ : π ∈ blockSubgroup U σ := by
      have hinv := (blockSubgroup U σ).inv_mem hπinv
      rw [inv_inv] at hinv
      exact hinv
    refine ⟨⟨π, hπ⟩, Finset.mem_univ _, ?_⟩
    dsimp [π]
    group
  · intro π _hπ
    rfl

/-- At the anchor word, transported-block evaluation specializes to the
canonical staircase block sum. -/
theorem coeff_mul_blockSymmetrizer_at_anchor_eq_partSum {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff σ = partSum γ U σ := by
  have h := coeff_mul_blockSymmetrizer_at_eq_partSum_image γ U σ σ
  have hid : σ * σ⁻¹ = (1 : Equiv.Perm (Fin m)) := by group
  rw [hid] at h
  change ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff σ =
    partSum γ (U.image (1 : Equiv.Perm (Fin m))) σ at h
  rw [show (1 : Equiv.Perm (Fin m)) = Equiv.refl (Fin m) from rfl,
    Equiv.coe_refl, Finset.image_id] at h
  exact h

/-- **Exact pointwise form of the nonnested certificate.**  Under
`PartitionProp`, the joint-zero requirement on every nonreturning translated
word is equivalent to vanishing of the source block sum for the transported
label set.  The target block sum then vanishes by the local partition scalar.
No q=6 hypothesis or additional existence premise is used. -/
theorem doubleCoset_termCertificate_iff_return_or_sourcePartSum_zero
    {m d : ℕ} {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    (V : Finset (Fin m)) (σ τ ρ : Equiv.Perm (Fin m)) :
    (∀ η : blockSubgroup V τ,
      SameBlock U σ (ρ * (η : Equiv.Perm (Fin m))⁻¹) ∨
        (((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
            (ρ * (η : Equiv.Perm (Fin m))⁻¹) = 0 ∧
          ((toPermAlgebra β) * blockSymmetrizer F U σ).coeff
            (ρ * (η : Equiv.Perm (Fin m))⁻¹) = 0)) ↔
    (∀ η : blockSubgroup V τ,
      SameBlock U σ (ρ * (η : Equiv.Perm (Fin m))⁻¹) ∨
        partSum α (U.image
          ((ρ * (η : Equiv.Perm (Fin m))⁻¹) * σ⁻¹))
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) = 0) := by
  constructor
  · intro hcert η
    rcases hcert η with hsame | ⟨hαzero, _hβzero⟩
    · exact Or.inl hsame
    · refine Or.inr ?_
      rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image] at hαzero
      exact hαzero
  · intro hcert η
    let w : Equiv.Perm (Fin m) := ρ * (η : Equiv.Perm (Fin m))⁻¹
    have hcertη : SameBlock U σ w ∨ partSum α (U.image (w * σ⁻¹)) w = 0 := by
      exact hcert η
    rcases hcertη with hsame | hαzero
    · exact Or.inl hsame
    · refine Or.inr ⟨?_, ?_⟩
      · rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
        exact hαzero
      · have hcard : (U.image (w * σ⁻¹)).card < d := by
          rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
          exact hU
        obtain ⟨lam, hlam⟩ := hP (U.image (w * σ⁻¹)) hcard
        have hβzero : partSum β (U.image (w * σ⁻¹)) w = 0 := by
          rw [hlam w, hαzero, mul_zero]
        rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
        exact hβzero

/-- A label-level sufficient certificate in the q=6 tripartite configuration.
If every nonreturning transported label set contains none of the three
source-minimal four-sets, then its source block sum vanishes, and the local
partition relation gives joint vanishing.  Excluding only the two residual-
minimal sets would not suffice: the source block can still be nonzero there. -/
theorem doubleCoset_termCertificate_of_tripartite_qSix_of_return_or_not_contains
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T A : Finset (Fin 12)}
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = A ∨ E = (T ∪ A)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (V : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hcert : ∀ η : blockSubgroup V τ,
      SameBlock U σ (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ∨
        ¬(T ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∨
          A ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∨
          (T ∪ A)ᶜ ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))) :
    ∀ η : blockSubgroup V τ,
      SameBlock U σ (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ∨
        (((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
            (ρ * (η : Equiv.Perm (Fin 12))⁻¹) = 0 ∧
          ((toPermAlgebra β) * blockSymmetrizer F U σ).coeff
            (ρ * (η : Equiv.Perm (Fin 12))⁻¹) = 0) := by
  apply (doubleCoset_termCertificate_iff_return_or_sourcePartSum_zero
    hP hU V σ τ ρ).mpr
  intro η
  rcases hcert η with hsame | hnot
  · exact Or.inl hsame
  · refine Or.inr ?_
    by_contra hnonzero
    have hdet : Detected α
        (U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)) := by
      exact ⟨ρ * (η : Equiv.Perm (Fin 12))⁻¹, hnonzero⟩
    obtain ⟨E, hEsub, hEmin⟩ := exists_minimalDetected_subset hdet
    rcases hunique E hEmin with hET | hEA | hER
    · exact hnot (Or.inl (hET ▸ hEsub))
    · exact hnot (Or.inr (Or.inl (hEA ▸ hEsub)))
    · exact hnot (Or.inr (Or.inr (hER ▸ hEsub)))

/-- The four-set in the explicit q=6 residual-detection obstruction. -/
def q6ObstructionU : Finset (Fin 12) := {4, 5, 6, 7}

/-- Three labels fixing the complementary seven-set union in the obstruction. -/
def q6ObstructionV : Finset (Fin 12) := {0, 1, 2}

/-- The nonreturning word in the explicit residual-detection obstruction. -/
def q6ObstructionW : Equiv.Perm (Fin 12) := Equiv.swap 4 5

/-- **Label geometry alone cannot realize the residual certificate.**  The
union has seven labels, the word belongs to the second block subgroup, it
leaves the first block, and nevertheless transport preserves the residual-
minimal four-set `q6ObstructionU`.  Consequently a nonreturning term can have
a detected transported label set, so pointwise block-sum data is indispensable. -/
theorem q6_return_or_not_contains_obstruction :
    (q6ObstructionU ∪ q6ObstructionV).card = 7 ∧
      q6ObstructionW ∈ blockSubgroup q6ObstructionV 1 ∧
      ¬ SameBlock q6ObstructionU 1 q6ObstructionW ∧
      q6ObstructionU.image (q6ObstructionW * (1 : Equiv.Perm (Fin 12))⁻¹) =
        q6ObstructionU := by
  have hcard : (q6ObstructionU ∪ q6ObstructionV).card = 7 := by
    exact of_decide_eq_true rfl
  have hVblock : SameBlock q6ObstructionV 1 q6ObstructionW := by
    unfold SameBlock before q6ObstructionV q6ObstructionW
    exact of_decide_eq_true rfl
  have hUnot : ¬ SameBlock q6ObstructionU 1 q6ObstructionW := by
    unfold SameBlock before q6ObstructionU q6ObstructionW
    exact of_decide_eq_true rfl
  have himage : q6ObstructionU.image
      (q6ObstructionW * (1 : Equiv.Perm (Fin 12))⁻¹) = q6ObstructionU := by
    exact of_decide_eq_true rfl
  refine ⟨hcard, ?_, hUnot, himage⟩
  rw [mem_blockSubgroup_iff]
  have hone : (1 : Equiv.Perm (Fin 12)) * q6ObstructionW = q6ObstructionW := by
    group
  rw [hone]
  exact hVblock


end Zpd.PaperM2.Q6TransportedCertificate
