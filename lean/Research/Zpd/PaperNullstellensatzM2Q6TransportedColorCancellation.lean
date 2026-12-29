import Research.Zpd.PaperNullstellensatzM2Q6TransportedUniqueColor
import Research.Zpd.PaperNullstellensatzM2Q6TripartiteColorGeometry
import Research.Zpd.PaperNullstellensatzM2SourceLeftTransport
import Research.Zpd.PaperNullstellensatzM2SeparatorTransport

/-!
# Exact geometric cancellation on transported `q = 6` double cosets

P148 characterizes nonzero transported residual coefficients, but its aggregate
formula uses an existentially chosen color assignment. This module instead
defines the two remaining color subsums by the actual transported label
geometry. Every source summand is retained. On an allowed block the residual
summand is exactly the corresponding scalar gap times its source summand (or
zero), so the full residual is the displayed combination of the two geometric
subsums.

We also prove simultaneous source-left transport of all these objects. The
second staircase subgroup is unchanged by left relabelling, and each summand is
relabelled without reindexing. Thus an arbitrary evaluation word can be moved
to the identity without losing the exact residual equation. No noncancellation
of the two color subsums is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedColorCancellation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.Q6AggregateColor
open Zpd.PaperM2.Q6ResidualDetection
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedUniqueColor
open Zpd.PaperM2.SourceLeftTransport
open Zpd.PaperM2.SeparatorTransport

universe u
variable {F : Type u} [Field F]

/-- Left relabelling leaves the staircase subgroup literally unchanged. The
anchor and retained labels are relabelled, while the right multiplier is not;
`sameBlock_relabel_iff` therefore applies directly to the defining block
relation. -/
theorem blockSubgroup_relabel {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    blockSubgroup (U.image ψ) (ψ * σ) = blockSubgroup U σ := by
  ext π
  rw [mem_blockSubgroup_iff, mem_blockSubgroup_iff]
  have hword : (ψ * σ) * π = ψ * (σ * π) := by group
  rw [hword]
  exact sameBlock_relabel_iff ψ σ (σ * π) U

/-- Block sums for source-left translated coefficients are obtained by applying
the inverse relabelling to the retained labels and the evaluation word. -/
theorem partSum_leftTranslate {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    partSum (leftTranslate ψ γ) U σ =
      partSum γ (U.image ψ.symm) (ψ.symm * σ) := by
  -- Reindex the inverse-relabelled block by left multiplication by `ψ`.
  unfold partSum
  have hset :
      (Finset.univ.filter (fun τ => SameBlock U σ τ)) =
        (Finset.univ.filter (fun τ =>
          SameBlock (U.image ψ.symm) (ψ.symm * σ) τ)).map
            (Equiv.mulLeft ψ).toEmbedding := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    constructor
    · intro hξ
      exact sameBlock_relabel ψ.symm hξ
    · intro hξ
      have hrel := sameBlock_relabel ψ hξ
      change SameBlock ((U.image ψ.symm).image ψ)
        (ψ * (ψ.symm * σ)) (ψ * (ψ.symm * ξ)) at hrel
      have hlabels : (U.image ψ.symm).image ψ = U := by
        simpa only [Equiv.symm_symm] using image_image_symm ψ.symm U
      rw [hlabels, mul_symm_relabel, mul_symm_relabel] at hrel
      exact hrel
  rw [hset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro τ _hτ
  unfold leftTranslate
  change γ (ψ⁻¹ * (ψ * τ)) = γ τ
  have hcancel : ψ⁻¹ * (ψ * τ) = τ := by group
  rw [hcancel]

/-- The source subsum selected by one retained color set `S`. The predicate is
evaluated on the actual transported block of each second-subgroup summand; no
arbitrary color function or return condition is used. -/
noncomputable def transportedColorSubsum {m : ℕ}
    (α : Equiv.Perm (Fin m) → F) (S U B : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) : F :=
  ∑ η : blockSubgroup B τ,
    if S ⊆ U.image ((ρ * (η : Equiv.Perm (Fin m))⁻¹) * σ⁻¹) then
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (η : Equiv.Perm (Fin m))⁻¹)
    else 0

/-- The two geometric color subsums transport by simultaneous left
relabelling. The subgroup indices are unchanged by `blockSubgroup_relabel`;
their source coefficients and transported label sets are relabelled together. -/
theorem transportedColorSubsum_relabel {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (α : Equiv.Perm (Fin m) → F) (S U B : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) :
    transportedColorSubsum (leftTranslate ψ α) (S.image ψ) (U.image ψ)
        (B.image ψ) (ψ * σ) (ψ * τ) (ψ * ρ) =
      transportedColorSubsum α S U B σ τ ρ := by
  unfold transportedColorSubsum
  rw [blockSubgroup_relabel]
  apply Finset.sum_congr rfl
  intro η _hη
  let w : Equiv.Perm (Fin m) := ρ * (η : Equiv.Perm (Fin m))⁻¹
  have hword : (ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹ = ψ * w := by
    dsimp only [w]
    group
  -- The conjugating factor cancels only after composing with the relabelling
  -- of `U`; this is the exact transported-block identity.
  have hcomp : (((ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹) * (ψ * σ)⁻¹) * ψ =
      ψ * (w * σ⁻¹) := by
    dsimp only [w]
    group
  have hblock : (U.image ψ).image
      (((ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹) * (ψ * σ)⁻¹) =
        (U.image (w * σ⁻¹)).image ψ := by
    rw [Finset.image_image, Finset.image_image]
    exact congrArg (fun ξ : Equiv.Perm (Fin m) => U.image ξ) hcomp
  have hsubset : S.image ψ ⊆ (U.image ψ).image
      (((ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹) * (ψ * σ)⁻¹) ↔
      S ⊆ U.image (w * σ⁻¹) := by
    rw [hblock]
    constructor
    · intro h x hx
      have himage : ψ x ∈ (U.image (w * σ⁻¹)).image ψ :=
        h (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp himage
      have hxy : x = y := ψ.injective heq.symm
      rwa [hxy]
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y, h hy, rfl⟩
  by_cases hs : S ⊆ U.image (w * σ⁻¹)
  · have hs' : S.image ψ ⊆ (U.image ψ).image
        (((ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹) * (ψ * σ)⁻¹) :=
      hsubset.mpr hs
    rw [ite_eq_left hs', ite_eq_left hs]
    rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image,
      coeff_mul_blockSymmetrizer_at_eq_partSum_image, hblock, hword]
    have hpart := partSum_leftTranslate ψ α
      ((U.image (w * σ⁻¹)).image ψ) (ψ * w)
    have hlabels : ((U.image (w * σ⁻¹)).image ψ).image ψ.symm =
        U.image (w * σ⁻¹) := image_image_symm ψ _
    rw [hlabels, symm_mul_relabel] at hpart
    exact hpart
  · have hs' : ¬ S.image ψ ⊆ (U.image ψ).image
        (((ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹) * (ψ * σ)⁻¹) :=
      fun h => hs (hsubset.mp h)
    rw [ite_eq_right hs', ite_eq_right hs]

/-- **Exact pointwise residual-color formula.** On an allowed transported
block, the residual coefficient is the sum of its `V` and `R` source terms,
weighted by their respective scalar gaps. Exclusivity of the two indicators
follows from cardinality; a block containing `T` or neither minimal color has
zero residual. -/
theorem residual_coeff_eq_colorIndicators_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (σ w : Equiv.Perm (Fin 12)) :
    ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w =
      (lamV - lamT) *
        (if V ⊆ U.image (w * σ⁻¹) then
          ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w else 0) +
      (lamR - lamT) *
        (if (T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹) then
          ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w else 0) := by
  let W : Finset (Fin 12) := U.image (w * σ⁻¹)
  have hWcard : W.card < 8 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have hlocal := partSum_tripartite_color_or_zero hP hTmin hVmin hRmin
    hT hV hR hunique hWcard w
  simp_rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  change partSum (residual α β lamT) W w =
    (lamV - lamT) * (if V ⊆ W then partSum α W w else 0) +
      (lamR - lamT) * (if (T ∪ V)ᶜ ⊆ W then partSum α W w else 0)
  rw [partSum_residual]
  rcases hlocal with hcolorT | hcolorV | hcolorR | ⟨hnone, hαzero, hβzero⟩
  · have hVnot : ¬ V ⊆ W := by
      intro hVW
      exact not_two_four_subsets_of_card_lt_eight hTcard hVcard hTV hWcard
        ⟨hcolorT.1, hVW⟩
    have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := by
      intro hRW
      exact not_two_four_subsets_of_card_lt_eight hTcard hRcard hTR hWcard
        ⟨hcolorT.1, hRW⟩
    rw [hcolorT.2, ite_eq_right hVnot, ite_eq_right hRnot, mul_zero, mul_zero, add_zero]
    ring
  · have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := by
      intro hRW
      exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
        ⟨hcolorV.1, hRW⟩
    rw [hcolorV.2, ite_eq_left hcolorV.1, ite_eq_right hRnot]
    ring
  · have hVnot : ¬ V ⊆ W := by
      intro hVW
      exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
        ⟨hVW, hcolorR.1⟩
    rw [hcolorR.2, ite_eq_left hcolorR.1, ite_eq_right hVnot]
    ring
  · have hVnot : ¬ V ⊆ W := fun h => hnone (Or.inr (Or.inl h))
    have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := fun h => hnone (Or.inr (Or.inr h))
    rw [hαzero, hβzero, ite_eq_right hVnot, ite_eq_right hRnot]
    ring

/-- A source coefficient after one right block symmetrizer transports by
simultaneous left relabelling of the coefficient vector, labels, anchor and
evaluation word. -/
theorem coeff_mul_blockSymmetrizer_leftTranslate {m : ℕ}
    (ψ : Equiv.Perm (Fin m)) (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ w : Equiv.Perm (Fin m)) :
    ((toPermAlgebra (leftTranslate ψ α)) * blockSymmetrizer F (U.image ψ)
        (ψ * σ)).coeff (ψ * w) =
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w := by
  have hcomp : (((ψ * w) * (ψ * σ)⁻¹) * ψ) = ψ * (w * σ⁻¹) := by group
  have hblock : (U.image ψ).image ((ψ * w) * (ψ * σ)⁻¹) =
      (U.image (w * σ⁻¹)).image ψ := by
    rw [Finset.image_image, Finset.image_image]
    exact congrArg (fun ξ : Equiv.Perm (Fin m) => U.image ξ) hcomp
  rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image,
    coeff_mul_blockSymmetrizer_at_eq_partSum_image, hblock]
  have hpart := partSum_leftTranslate ψ α ((U.image (w * σ⁻¹)).image ψ) (ψ * w)
  have hlabels : ((U.image (w * σ⁻¹)).image ψ).image ψ.symm =
      U.image (w * σ⁻¹) := image_image_symm ψ _
  rw [hlabels, symm_mul_relabel] at hpart
  exact hpart

/-- Source-left translation commutes with subtracting a scalar multiple of the
source. This is a pointwise function equality, with no partition hypothesis. -/
theorem leftTranslate_residual {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (α β : Equiv.Perm (Fin m) → F) (lam : F) :
    leftTranslate ψ (residual α β lam) =
      residual (leftTranslate ψ α) (leftTranslate ψ β) lam := by
  funext σ
  rfl

/-- A full double-coset coefficient transports by simultaneous left
relabelling. The second subgroup sum needs no reindexing, by
`blockSubgroup_relabel`. -/
theorem coeff_doubleCoset_leftTranslate {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (γ : Equiv.Perm (Fin m) → F) (U B : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) :
    (((toPermAlgebra (leftTranslate ψ γ)) * blockSymmetrizer F (U.image ψ)
        (ψ * σ)) * blockSymmetrizer F (B.image ψ) (ψ * τ)).coeff (ψ * ρ) =
      (((toPermAlgebra γ) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ := by
  rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element,
    Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element,
    blockSubgroup_relabel]
  apply Finset.sum_congr rfl
  intro η _hη
  have hword : (ψ * ρ) * (η : Equiv.Perm (Fin m))⁻¹ =
      ψ * (ρ * (η : Equiv.Perm (Fin m))⁻¹) := by group
  rw [hword]
  exact coeff_mul_blockSymmetrizer_leftTranslate ψ γ U σ
    (ρ * (η : Equiv.Perm (Fin m))⁻¹)

/-- Every double-coset coefficient can be evaluated at the identity after
source-left translation by the inverse evaluation word. -/
theorem doubleCoset_coeff_eq_identity_leftTranslate {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U B : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m)) :
    (((toPermAlgebra γ) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      (((toPermAlgebra (leftTranslate ρ⁻¹ γ)) *
        blockSymmetrizer F (U.image (ρ⁻¹ : Equiv.Perm (Fin m))) (ρ⁻¹ * σ)) *
          blockSymmetrizer F (B.image (ρ⁻¹ : Equiv.Perm (Fin m))) (ρ⁻¹ * τ)).coeff 1 := by
  have h := coeff_doubleCoset_leftTranslate ρ⁻¹ γ U B σ τ ρ
  have heval : ρ⁻¹ * ρ = (1 : Equiv.Perm (Fin m)) := by group
  rw [heval] at h
  exact h.symm

/-- **Canonical aggregate residual formula.** The full residual double-coset
coefficient is the scalar-gap combination of the two explicitly geometric
`V`- and `R`-subsums. In particular, cancellation is exactly a relation between
these two retained sums, not an unspecified assignment of colors. -/
theorem residual_doubleCoset_eq_geometricColorSubsums_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)) :
    (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      (lamV - lamT) * transportedColorSubsum α V U B σ τ ρ +
      (lamR - lamT) * transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ := by
  rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element]
  unfold transportedColorSubsum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _hη
  exact residual_coeff_eq_colorIndicators_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hTV hTR hVR hT hV hR hunique hU σ
      (ρ * (η : Equiv.Perm (Fin 12))⁻¹)

/-- Vanishing of the aggregate residual is equivalent to the displayed exact
scalar-gap relation between the geometric `V` and `R` subsums. -/
theorem colorSubsum_relation_of_residual_doubleCoset_eq_zero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ = 0) :
    (lamV - lamT) * transportedColorSubsum α V U B σ τ ρ +
      (lamR - lamT) * transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ = 0 := by
  have hformula := residual_doubleCoset_eq_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ
  exact hformula.symm.trans hzero

/-- If the geometric `R`-subsum vanishes, a nonzero `V`-subsum survives the
whole double-coset summation. This is the one-color case of aggregate
noncancellation; no claim is made when both color subsums are nonzero. -/
theorem residual_doubleCoset_ne_zero_of_RSubsum_eq_zero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hRzero : transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ = 0)
    (hVne : transportedColorSubsum α V U B σ τ ρ ≠ 0) :
    (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0 := by
  rw [residual_doubleCoset_eq_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ, hRzero, mul_zero, add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr hne.symm) hVne

/-- The symmetric one-color criterion: if the geometric `V`-subsum vanishes, a
nonzero `R`-subsum cannot cancel by itself. -/
theorem residual_doubleCoset_ne_zero_of_VSubsum_eq_zero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hVzero : transportedColorSubsum α V U B σ τ ρ = 0)
    (hRne : transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ ≠ 0) :
    (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0 := by
  rw [residual_doubleCoset_eq_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ, hVzero, mul_zero, zero_add]
  exact mul_ne_zero (sub_ne_zero.mpr hRneT) hRne

/-- **Identity-word residual normal form.** The arbitrary-`ρ` aggregate
relation is equivalent to the same relation at `1`, after inverse source-left
transport. Both geometric color subsums are transported explicitly; no term is
lost and no source-vanishing conclusion is drawn. -/
theorem residual_doubleCoset_eq_identity_geometricColorSubsums_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)) :
    (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      (lamV - lamT) * transportedColorSubsum (leftTranslate ρ⁻¹ α)
        (V.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (U.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (B.image (ρ⁻¹ : Equiv.Perm (Fin 12)))
        (ρ⁻¹ * σ) (ρ⁻¹ * τ) 1 +
      (lamR - lamT) * transportedColorSubsum (leftTranslate ρ⁻¹ α)
        ((T ∪ V)ᶜ.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (U.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (B.image (ρ⁻¹ : Equiv.Perm (Fin 12)))
        (ρ⁻¹ * σ) (ρ⁻¹ * τ) 1 := by
  rw [residual_doubleCoset_eq_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ]
  have hVtransport := transportedColorSubsum_relabel ρ⁻¹ α V U B σ τ ρ
  have hRtransport := transportedColorSubsum_relabel ρ⁻¹ α (T ∪ V)ᶜ U B σ τ ρ
  have heval : ρ⁻¹ * ρ = (1 : Equiv.Perm (Fin 12)) := by group
  rw [heval] at hVtransport hRtransport
  rw [hVtransport, hRtransport]

/-- Detection on source-left translated coefficients is detection on the
inverse-relabelled label set. This uses the canonical `Detected` definition
directly: a single nonzero block-sum witness is transported in both directions. -/
theorem detected_leftTranslate_iff {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m)) :
    Detected (leftTranslate ψ α) U ↔ Detected α (U.image ψ.symm) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨ψ.symm * σ, ?_⟩
    rw [← partSum_leftTranslate ψ α U σ]
    exact hσ
  · rintro ⟨τ, hτ⟩
    refine ⟨ψ * τ, ?_⟩
    rw [partSum_leftTranslate]
    have hcancel : ψ.symm * (ψ * τ) = τ := symm_mul_relabel ψ τ
    rw [hcancel]
    exact hτ

/-- The partition relation is invariant under simultaneous source-left
translation. The scalar on `U` is the original scalar on its inverse image. -/
theorem partitionProp_leftTranslate {m d : ℕ} (ψ : Equiv.Perm (Fin m))
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) :
    PartitionProp (leftTranslate ψ α) (leftTranslate ψ β) d := by
  intro U hU
  have hUcard : (U.image ψ.symm).card < d := by
    rw [Finset.card_image_of_injective _ ψ.symm.injective]
    exact hU
  obtain ⟨lam, hlam⟩ := hP (U.image ψ.symm) hUcard
  refine ⟨lam, ?_⟩
  intro σ
  rw [partSum_leftTranslate, partSum_leftTranslate]
  exact hlam (ψ.symm * σ)

omit [Field F] in
/-- Inverse source-left translation cancels source-left translation. -/
theorem leftTranslate_symm_leftTranslate {m : ℕ} (ψ : Equiv.Perm (Fin m))
    (α : Equiv.Perm (Fin m) → F) :
    leftTranslate ψ.symm (leftTranslate ψ α) = α := by
  funext σ
  unfold leftTranslate
  have hcancel : ψ⁻¹ * ((ψ.symm)⁻¹ * σ) = σ := by
    rw [Equiv.Perm.inv_def]
    group
  rw [hcancel]

/-- Inclusion-minimal detected sets transport by relabelling. Strict subsets
are mapped by the inverse permutation and compared using
`Finset.image_ssubset_image`; no additional detection equivalence is assumed. -/
theorem minimalDetected_leftTranslate_image {m : ℕ} (ψ : Equiv.Perm (Fin m))
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hT : MinimalDetected α T) :
    MinimalDetected (leftTranslate ψ α) (T.image ψ) := by
  refine ⟨(detected_leftTranslate_iff ψ α (T.image ψ)).mpr ?_, ?_⟩
  · rw [image_image_symm]
    exact hT.1
  · intro E hE hEdet
    have hEstrict : E.image ψ.symm ⊂ T := by
      have himage := (Finset.image_ssubset_image (s := E) (t := T.image ψ)
        (f := ψ.symm) ψ.symm.injective).mpr hE
      rw [image_image_symm] at himage
      exact himage
    exact hT.2 (E.image ψ.symm) hEstrict
      ((detected_leftTranslate_iff ψ α E).mp hEdet)

/-- **Transport of the full q=6 tripartite interface.** Every hypothesis used
by the root-color and transported-cancellation theorems is preserved by
simultaneous source-left translation and relabelling of `T`, `V` and the
complementary third set. The three scalar values are unchanged. -/
theorem tripartite_leftTranslate_qSix
    {α β : Equiv.Perm (Fin 12) → F} (ψ : Equiv.Perm (Fin 12))
    (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) :
    PartitionProp (leftTranslate ψ α) (leftTranslate ψ β) 8 ∧
      MinimalDetected (leftTranslate ψ α) (T.image ψ) ∧
      MinimalDetected (leftTranslate ψ α) (V.image ψ) ∧
      MinimalDetected (leftTranslate ψ α) ((T.image ψ ∪ V.image ψ)ᶜ) ∧
      (T.image ψ).card = 4 ∧ (V.image ψ).card = 4 ∧
      ((T.image ψ ∪ V.image ψ)ᶜ).card = 4 ∧
      Disjoint (T.image ψ) (V.image ψ) ∧
      Disjoint (T.image ψ) ((T.image ψ ∪ V.image ψ)ᶜ) ∧
      Disjoint (V.image ψ) ((T.image ψ ∪ V.image ψ)ᶜ) ∧
      (∀ σ, partSum (leftTranslate ψ β) (T.image ψ) σ =
        lamT * partSum (leftTranslate ψ α) (T.image ψ) σ) ∧
      (∀ σ, partSum (leftTranslate ψ β) (V.image ψ) σ =
        lamV * partSum (leftTranslate ψ α) (V.image ψ) σ) ∧
      (∀ σ, partSum (leftTranslate ψ β) ((T.image ψ ∪ V.image ψ)ᶜ) σ =
        lamR * partSum (leftTranslate ψ α) ((T.image ψ ∪ V.image ψ)ᶜ) σ) ∧
      (∀ E : Finset (Fin 12), MinimalDetected (leftTranslate ψ α) E →
        E = T.image ψ ∨ E = V.image ψ ∨ E = (T.image ψ ∪ V.image ψ)ᶜ) := by
  have hRimage : ((T ∪ V)ᶜ).image ψ = (T.image ψ ∪ V.image ψ)ᶜ := by
    rw [image_compl_relabel, Finset.image_union]
  have hP' := partitionProp_leftTranslate ψ hP
  have hTmin' := minimalDetected_leftTranslate_image ψ hTmin
  have hVmin' := minimalDetected_leftTranslate_image ψ hVmin
  have hRmin' : MinimalDetected (leftTranslate ψ α) ((T.image ψ ∪ V.image ψ)ᶜ) := by
    rw [← hRimage]
    exact minimalDetected_leftTranslate_image ψ hRmin
  have hTcard' : (T.image ψ).card = 4 := by
    rw [Finset.card_image_of_injective _ ψ.injective]
    exact hTcard
  have hVcard' : (V.image ψ).card = 4 := by
    rw [Finset.card_image_of_injective _ ψ.injective]
    exact hVcard
  have hRcard' : ((T.image ψ ∪ V.image ψ)ᶜ).card = 4 := by
    rw [← hRimage, Finset.card_image_of_injective _ ψ.injective]
    exact hRcard
  have hT' : ∀ σ, partSum (leftTranslate ψ β) (T.image ψ) σ =
      lamT * partSum (leftTranslate ψ α) (T.image ψ) σ := by
    intro σ
    rw [partSum_leftTranslate, partSum_leftTranslate, image_image_symm]
    exact hT (ψ.symm * σ)
  have hV' : ∀ σ, partSum (leftTranslate ψ β) (V.image ψ) σ =
      lamV * partSum (leftTranslate ψ α) (V.image ψ) σ := by
    intro σ
    rw [partSum_leftTranslate, partSum_leftTranslate, image_image_symm]
    exact hV (ψ.symm * σ)
  have hR' : ∀ σ, partSum (leftTranslate ψ β) ((T.image ψ ∪ V.image ψ)ᶜ) σ =
      lamR * partSum (leftTranslate ψ α) ((T.image ψ ∪ V.image ψ)ᶜ) σ := by
    rw [← hRimage]
    intro σ
    rw [partSum_leftTranslate, partSum_leftTranslate, image_image_symm]
    exact hR (ψ.symm * σ)
  have hunique' : ∀ E : Finset (Fin 12), MinimalDetected (leftTranslate ψ α) E →
      E = T.image ψ ∨ E = V.image ψ ∨ E = (T.image ψ ∪ V.image ψ)ᶜ := by
    intro E hE
    have hEmin := minimalDetected_leftTranslate_image ψ.symm hE
    rw [leftTranslate_symm_leftTranslate] at hEmin
    have hEimage : (E.image ψ.symm).image ψ = E := by
      simpa only [Equiv.symm_symm] using image_image_symm ψ.symm E
    rcases hunique (E.image ψ.symm) hEmin with hET | hEV | hER
    · left
      calc
        E = (E.image ψ.symm).image ψ := hEimage.symm
        _ = T.image ψ := congrArg (fun S : Finset (Fin 12) => S.image ψ) hET
    · right; left
      calc
        E = (E.image ψ.symm).image ψ := hEimage.symm
        _ = V.image ψ := congrArg (fun S : Finset (Fin 12) => S.image ψ) hEV
    · right; right
      calc
        E = (E.image ψ.symm).image ψ := hEimage.symm
        _ = ((T ∪ V)ᶜ).image ψ :=
          congrArg (fun S : Finset (Fin 12) => S.image ψ) hER
        _ = (T.image ψ ∪ V.image ψ)ᶜ := hRimage
  have hTR' : Disjoint (T.image ψ) ((T.image ψ ∪ V.image ψ)ᶜ) := by
    rw [← hRimage]
    exact (Finset.disjoint_image ψ.injective).mpr hTR
  have hVR' : Disjoint (V.image ψ) ((T.image ψ ∪ V.image ψ)ᶜ) := by
    rw [← hRimage]
    exact (Finset.disjoint_image ψ.injective).mpr hVR
  exact ⟨hP', hTmin', hVmin', hRmin', hTcard', hVcard', hRcard',
    (Finset.disjoint_image ψ.injective).mpr hTV, hTR', hVR', hT', hV', hR', hunique'⟩

/-- **Residual and root geometry at one common normalized word.** If the
evaluation word is source-supported with the root ratio, inverse source-left
transport puts its exact P148 root-gap normal form at the identity. The same
transport puts the aggregate residual's two-color equation at the identity.
Thus the remaining cancellation question can be studied against the literal
`(1,2,2,2,1)` root geometry, with no loss of double-coset terms. -/
theorem residual_identity_and_rootGeometry_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hα : α ρ ≠ 0) (hratio : β ρ = lamT * α ρ) :
    ((((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      (lamV - lamT) * transportedColorSubsum (leftTranslate ρ⁻¹ α)
        (V.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (U.image (ρ⁻¹ : Equiv.Perm (Fin 12)))
        (B.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (ρ⁻¹ * σ) (ρ⁻¹ * τ) 1 +
      (lamR - lamT) * transportedColorSubsum (leftTranslate ρ⁻¹ α)
        ((T.image (ρ⁻¹ : Equiv.Perm (Fin 12)) ∪
          V.image (ρ⁻¹ : Equiv.Perm (Fin 12)))ᶜ)
        (U.image (ρ⁻¹ : Equiv.Perm (Fin 12))) (B.image (ρ⁻¹ : Equiv.Perm (Fin 12)))
        (ρ⁻¹ * σ) (ρ⁻¹ * τ) 1) ∧
    (∀ j : Fin ((T.image (ρ⁻¹ : Equiv.Perm (Fin 12))).card + 1),
      gapVector (T.image (ρ⁻¹ : Equiv.Perm (Fin 12))) 1 j =
        (![1, 2, 2, 2, 1] : Fin 5 → ℕ) (Fin.cast (by
          rw [Finset.card_image_of_injective _ (ρ⁻¹ : Equiv.Perm (Fin 12)).injective,
            hTcard]) j)) ∧
    Isolates ((T.image (ρ⁻¹ : Equiv.Perm (Fin 12)))ᶜ) 1 ∧
    oddGapCount (T.image (ρ⁻¹ : Equiv.Perm (Fin 12))) 1 = 2 ∧
    runCoverBound 1 (T.image (ρ⁻¹ : Equiv.Perm (Fin 12))) = 7 := by
  obtain ⟨hP', hTmin', hVmin', hRmin', hTcard', hVcard', hRcard',
    hTV', hTR', hVR', hT', hV', hR', hunique'⟩ :=
      tripartite_leftTranslate_qSix ρ⁻¹ hP hTmin hVmin hRmin
        hTcard hVcard hRcard hTV hTR hVR hT hV hR hunique
  have hone : (ρ⁻¹)⁻¹ * (1 : Equiv.Perm (Fin 12)) = ρ := by group
  have hα' : leftTranslate ρ⁻¹ α 1 ≠ 0 := by
    change α ((ρ⁻¹)⁻¹ * 1) ≠ 0
    rw [hone]
    exact hα
  have hratio' : leftTranslate ρ⁻¹ β 1 = lamT * leftTranslate ρ⁻¹ α 1 := by
    change β ((ρ⁻¹)⁻¹ * 1) = lamT * α ((ρ⁻¹)⁻¹ * 1)
    rw [hone]
    exact hratio
  have hRimage : ((T ∪ V)ᶜ).image (ρ⁻¹ : Equiv.Perm (Fin 12)) =
      (T.image (ρ⁻¹ : Equiv.Perm (Fin 12)) ∪
        V.image (ρ⁻¹ : Equiv.Perm (Fin 12)))ᶜ := by
    rw [image_compl_relabel, Finset.image_union]
  have hroot := Zpd.PaperM2.Q6TripartiteColorGeometry.gapVector_and_isolates_compl_of_ratio_qSix
    hP' hTmin' hVmin' hRmin'
      hTcard' hVcard' hRcard' hTV' hTR' hVR' hT' hV' hR'
      hne hRneT hRneV hunique' hα' hratio'
  have hformula := residual_doubleCoset_eq_identity_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ
  rw [hRimage] at hformula
  exact ⟨hformula, hroot⟩

end Zpd.PaperM2.Q6TransportedColorCancellation
