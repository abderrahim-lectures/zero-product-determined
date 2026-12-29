import Research.Zpd.PaperNullstellensatzM2Q6TransportedCertificate

/-!
# Aggregate tripartite colors for transported double cosets

The pointwise return-or-joint-zero certificate is false in general.  This
module keeps every transported summand, but classifies its allowed label block
by the three source-minimal sets.  A detected block inherits the scalar of any
such minimal subset; an undetected block contributes zero to both coefficient
vectors.  Consequently an arbitrary double-coset target coefficient is a sum
of source coefficients weighted by only the three tripartite scalars.

No return condition, source-vanishing condition, or cancellation between
colors is assumed.  The final relation is an aggregate identity, not a single
scalar synchronization theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6AggregateColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.DoubleCosetCertificate
open Zpd.PaperM2.Q6TransportedCertificate

universe u
variable {F : Type u} [Field F]

/-- In a tripartite unique-minimal configuration, source detection on any
label set is exactly containment of one of the three minimal sets. -/
theorem detected_source_iff_contains_tripartite {m : ℕ}
    {α : Equiv.Perm (Fin m) → F} {T V R : Finset (Fin m)}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α R)
    (hunique : ∀ E : Finset (Fin m), MinimalDetected α E →
      E = T ∨ E = V ∨ E = R)
    (W : Finset (Fin m)) :
    Detected α W ↔ T ⊆ W ∨ V ⊆ W ∨ R ⊆ W := by
  constructor
  · intro hWdet
    obtain ⟨E, hEW, hEmin⟩ := exists_minimalDetected_subset hWdet
    rcases hunique E hEmin with hET | hEV | hER
    · exact Or.inl (hET ▸ hEW)
    · exact Or.inr (Or.inl (hEV ▸ hEW))
    · exact Or.inr (Or.inr (hER ▸ hEW))
  · intro hcontains
    rcases hcontains with hTW | hVW | hRW
    · exact Detected.mono hTW hTmin.1
    · exact Detected.mono hVW hVmin.1
    · exact Detected.mono hRW hRmin.1

/-- Every block sum on an undetected label set vanishes, directly from the
canonical existential definition of `Detected`. -/
theorem partSum_eq_zero_of_not_detected {m : ℕ}
    {α : Equiv.Perm (Fin m) → F} {W : Finset (Fin m)}
    (hnot : ¬ Detected α W) (σ : Equiv.Perm (Fin m)) :
    partSum α W σ = 0 := by
  by_contra hne
  exact hnot ⟨σ, hne⟩

/-- An allowed transported block has one of four exact local forms.  In the
three detected forms its partition scalar is the scalar of the contained
minimal set.  In the remaining form neither tripartite set is contained and
both block sums vanish. -/
theorem partSum_tripartite_color_or_zero {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T V R W : Finset (Fin m)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α R)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β R σ = lamR * partSum α R σ)
    (hunique : ∀ E : Finset (Fin m), MinimalDetected α E →
      E = T ∨ E = V ∨ E = R)
    (hWcard : W.card < d) (σ : Equiv.Perm (Fin m)) :
    (T ⊆ W ∧ partSum β W σ = lamT * partSum α W σ) ∨
    (V ⊆ W ∧ partSum β W σ = lamV * partSum α W σ) ∨
    (R ⊆ W ∧ partSum β W σ = lamR * partSum α W σ) ∨
    (¬ (T ⊆ W ∨ V ⊆ W ∨ R ⊆ W) ∧
      partSum α W σ = 0 ∧ partSum β W σ = 0) := by
  obtain ⟨lamW, hW⟩ := hP W hWcard
  by_cases hWdet : Detected α W
  · have hcontains := (detected_source_iff_contains_tripartite
      hTmin hVmin hRmin hunique W).mp hWdet
    rcases hcontains with hTW | hVW | hRW
    · left
      refine ⟨hTW, ?_⟩
      obtain ⟨τ, hτ⟩ := hTmin.1
      have hlam : lamT = lamW := lam_eq_of_subset hTW hT hW τ hτ
      rw [hW σ, ← hlam]
    · right; left
      refine ⟨hVW, ?_⟩
      obtain ⟨τ, hτ⟩ := hVmin.1
      have hlam : lamV = lamW := lam_eq_of_subset hVW hV hW τ hτ
      rw [hW σ, ← hlam]
    · right; right; left
      refine ⟨hRW, ?_⟩
      obtain ⟨τ, hτ⟩ := hRmin.1
      have hlam : lamR = lamW := lam_eq_of_subset hRW hR hW τ hτ
      rw [hW σ, ← hlam]
  · right; right; right
    have hnotContains : ¬ (T ⊆ W ∨ V ⊆ W ∨ R ⊆ W) := by
      intro hcontains
      exact hWdet ((detected_source_iff_contains_tripartite
        hTmin hVmin hRmin hunique W).mpr hcontains)
    have hαzero : partSum α W σ = 0 := partSum_eq_zero_of_not_detected hWdet σ
    have hβzero : partSum β W σ = 0 := by
      rw [hW σ, hαzero, mul_zero]
    exact ⟨hnotContains, hαzero, hβzero⟩

/-- **Aggregate three-color double-coset relation.**  Every target summand is
one of the three scalar multiples of its corresponding source summand, or
both summands vanish.  Choosing that color for each index gives the displayed
identity for the complete double-coset coefficient.  The source terms are not
discarded and no cross-color cancellation is asserted. -/
theorem exists_tripartite_colorWeights_doubleCoset_coeff {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T V R : Finset (Fin m)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α R)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β R σ = lamR * partSum α R σ)
    (hunique : ∀ E : Finset (Fin m), MinimalDetected α E →
      E = T ∨ E = V ∨ E = R)
    {U : Finset (Fin m)} (hU : U.card < d)
    (B : Finset (Fin m)) (σ τ ρ : Equiv.Perm (Fin m)) :
    ∃ κ : blockSubgroup B τ → F,
      (∀ η, κ η = lamT ∨ κ η = lamV ∨ κ η = lamR) ∧
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ =
        ∑ η : blockSubgroup B τ, κ η *
          ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
            (ρ * (η : Equiv.Perm (Fin m))⁻¹) := by
  have hterm : ∀ η : blockSubgroup B τ, ∃ c : F,
      (c = lamT ∨ c = lamV ∨ c = lamR) ∧
      ((toPermAlgebra β) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) = c *
        ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) := by
    intro η
    let w : Equiv.Perm (Fin m) := ρ * (η : Equiv.Perm (Fin m))⁻¹
    let W : Finset (Fin m) := U.image (w * σ⁻¹)
    have hWcard : W.card < d := by
      dsimp only [W]
      rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
      exact hU
    have hlocal := partSum_tripartite_color_or_zero hP hTmin hVmin hRmin
      hT hV hR hunique hWcard w
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image α U σ w,
      ← coeff_mul_blockSymmetrizer_at_eq_partSum_image β U σ w] at hlocal
    rcases hlocal with hcolorT | hcolorV | hcolorR | ⟨_hnone, hαzero, hβzero⟩
    · exact ⟨lamT, Or.inl rfl, hcolorT.2⟩
    · exact ⟨lamV, Or.inr (Or.inl rfl), hcolorV.2⟩
    · exact ⟨lamR, Or.inr (Or.inr rfl), hcolorR.2⟩
    · refine ⟨lamT, Or.inl rfl, ?_⟩
      rw [hβzero, hαzero, mul_zero]
  choose κ hκcolor hκ using hterm
  refine ⟨κ, hκcolor, ?_⟩
  rw [coeff_mul_blockSymmetrizer_at_element]
  apply Finset.sum_congr rfl
  intro η _hη
  exact hκ η

/-- A finite sum whose weights take three pairwise-distinct values splits
into three exact source subsums.  The summands assigned to an undetected block
may be put in any color because their source coefficient is zero. -/
theorem sum_eq_threeColor_subsums {ι : Type*} [Fintype ι]
    (a : ι → F) {lamT lamV lamR : F}
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (κ : ι → F) (hκ : ∀ i, κ i = lamT ∨ κ i = lamV ∨ κ i = lamR) :
    ∃ AT AV AR : F,
      (∑ i, a i) = AT + AV + AR ∧
      (∑ i, κ i * a i) = lamT * AT + lamV * AV + lamR * AR := by
  let AT : F := ∑ i, if κ i = lamT then a i else 0
  let AV : F := ∑ i, if κ i = lamV then a i else 0
  let AR : F := ∑ i, if κ i = lamR then a i else 0
  refine ⟨AT, AV, AR, ?_, ?_⟩
  · dsimp only [AT, AV, AR]
    calc
      (∑ i, a i) = ∑ i, ((if κ i = lamT then a i else 0) +
          (if κ i = lamV then a i else 0) +
          (if κ i = lamR then a i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rcases hκ i with hcolorT | hcolorV | hcolorR
        · rw [hcolorT, ite_eq_left rfl, ite_eq_right hne,
            ite_eq_right (Ne.symm hRneT), add_zero, add_zero]
        · rw [hcolorV, ite_eq_right (Ne.symm hne), ite_eq_left rfl,
            ite_eq_right (Ne.symm hRneV), zero_add, add_zero]
        · rw [hcolorR, ite_eq_right hRneT, ite_eq_right hRneV,
            ite_eq_left rfl, zero_add, zero_add]
      _ = (∑ i, if κ i = lamT then a i else 0) +
          (∑ i, if κ i = lamV then a i else 0) +
          (∑ i, if κ i = lamR then a i else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  · dsimp only [AT, AV, AR]
    calc
      (∑ i, κ i * a i) = ∑ i,
          (lamT * (if κ i = lamT then a i else 0) +
            lamV * (if κ i = lamV then a i else 0) +
            lamR * (if κ i = lamR then a i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rcases hκ i with hcolorT | hcolorV | hcolorR
        · rw [hcolorT, ite_eq_left rfl, ite_eq_right hne,
            ite_eq_right (Ne.symm hRneT), mul_zero, mul_zero, add_zero, add_zero]
        · rw [hcolorV, ite_eq_right (Ne.symm hne), ite_eq_left rfl,
            ite_eq_right (Ne.symm hRneV), mul_zero, mul_zero, zero_add, add_zero]
        · rw [hcolorR, ite_eq_right hRneT, ite_eq_right hRneV,
            ite_eq_left rfl, mul_zero, mul_zero, zero_add, zero_add]
      _ = (∑ i, lamT * (if κ i = lamT then a i else 0)) +
          (∑ i, lamV * (if κ i = lamV then a i else 0)) +
          (∑ i, lamR * (if κ i = lamR then a i else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = lamT * (∑ i, if κ i = lamT then a i else 0) +
          lamV * (∑ i, if κ i = lamV then a i else 0) +
          lamR * (∑ i, if κ i = lamR then a i else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- **Explicit three-subsum form of the aggregate relation.**  The complete
source double-coset coefficient splits into three subsums, and the target
coefficient is obtained by multiplying those same subsums by their respective
tripartite scalars.  This is unconditional under the unique-minimal hypotheses;
in particular it does not require the refuted pointwise certificate. -/
theorem exists_tripartite_colorDecomposition_doubleCoset_coeff {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T V R : Finset (Fin m)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α R)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β R σ = lamR * partSum α R σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin m), MinimalDetected α E →
      E = T ∨ E = V ∨ E = R)
    {U : Finset (Fin m)} (hU : U.card < d)
    (B : Finset (Fin m)) (σ τ ρ : Equiv.Perm (Fin m)) :
    ∃ AT AV AR : F,
      (((toPermAlgebra α) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ = AT + AV + AR ∧
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ =
        lamT * AT + lamV * AV + lamR * AR := by
  obtain ⟨κ, hκcolor, hβsum⟩ := exists_tripartite_colorWeights_doubleCoset_coeff
    hP hTmin hVmin hRmin hT hV hR hunique hU B σ τ ρ
  let a : blockSubgroup B τ → F := fun η =>
    ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
      (ρ * (η : Equiv.Perm (Fin m))⁻¹)
  obtain ⟨AT, AV, AR, hαsum, hweighted⟩ := sum_eq_threeColor_subsums
    a hne hRneT hRneV κ hκcolor
  have hαconv : (((toPermAlgebra α) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ = ∑ η, a η := by
    exact coeff_mul_blockSymmetrizer_at_element
      ((toPermAlgebra α) * blockSymmetrizer F U σ) B τ ρ
  refine ⟨AT, AV, AR, hαconv.trans hαsum, ?_⟩
  exact hβsum.trans hweighted

/-- The literal `(8,12)` tripartite interface.  This is the q=6 aggregate
relation with the third minimal set written canonically as `(T ∪ V)ᶜ`. -/
theorem exists_tripartite_colorDecomposition_doubleCoset_coeff_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)) :
    ∃ AT AV AR : F,
      (((toPermAlgebra α) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ = AT + AV + AR ∧
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ =
        lamT * AT + lamV * AV + lamR * AR := by
  exact exists_tripartite_colorDecomposition_doubleCoset_coeff
    hP hTmin hVmin hRmin hT hV hR hne hRneT hRneV hunique hU B σ τ ρ

/-- Subtracting the first tripartite scalar eliminates its aggregate subsum.
The residual double-coset coefficient is therefore an exact combination of
only the other two color subsums.  Their possible mutual cancellation is kept
explicit; this theorem does not assert that either subsum vanishes. -/
theorem exists_residual_colorSubsums_doubleCoset_coeff_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)) :
    ∃ AV AR : F,
      (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ =
        (lamV - lamT) * AV + (lamR - lamT) * AR := by
  obtain ⟨AT, AV, AR, hαsum, hβsum⟩ :=
    exists_tripartite_colorDecomposition_doubleCoset_coeff_qSix
      hP hTmin hVmin hRmin hT hV hR hne hRneT hRneV hunique hU B σ τ ρ
  refine ⟨AV, AR, ?_⟩
  calc
    (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      (((toPermAlgebra β) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ - lamT *
        (((toPermAlgebra α) * blockSymmetrizer F U σ) *
          blockSymmetrizer F B τ).coeff ρ :=
      coeff_residual_mul_blockSymmetrizer_mul_blockSymmetrizer_at
        α β lamT U B σ τ ρ
    _ = (lamT * AT + lamV * AV + lamR * AR) -
        lamT * (AT + AV + AR) := by rw [hαsum, hβsum]
    _ = (lamV - lamT) * AV + (lamR - lamT) * AR := by ring

/-- **Global q=6 aggregate dichotomy.**  Under only the canonical uniform
minimal-four premise, either the pair is globally proportional or the unique
tripartite branch carries the three-subsum decomposition for every allowed
first block, every second block, and every evaluation word.  Thus the aggregate
relation does not assume the existence of a tripartite configuration as an
extra final premise. -/
theorem exists_smul_or_doubleCosetColorDecomposition_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4) :
    (∃ lam : F, β = lam • α) ∨
      ∃ (T V : Finset (Fin 12)) (lamT lamV lamR : F),
        MinimalDetected α T ∧ MinimalDetected α V ∧
        MinimalDetected α (T ∪ V)ᶜ ∧
        (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
        (∀ σ, partSum β V σ = lamV * partSum α V σ) ∧
        (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
        lamT ≠ lamV ∧ lamR ≠ lamT ∧ lamR ≠ lamV ∧
        (∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) ∧
        ∀ (U : Finset (Fin 12)), U.card < 8 →
          ∀ (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)),
            ∃ AT AV AR : F,
              (((toPermAlgebra α) * blockSymmetrizer F U σ) *
                  blockSymmetrizer F B τ).coeff ρ = AT + AV + AR ∧
              (((toPermAlgebra β) * blockSymmetrizer F U σ) *
                  blockSymmetrizer F B τ).coeff ρ =
                lamT * AT + lamV * AV + lamR * AR := by
  rcases Zpd.PaperM2.Q6EqualityGeometry.exists_smul_or_unique_tripartite_qSix
    hP honly with hsmul | htri
  · exact Or.inl hsmul
  · obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique⟩ := htri
    right
    refine ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hT, hV, hR, hne, hRneT, hRneV, hunique, ?_⟩
    intro U hU B σ τ ρ
    exact exists_tripartite_colorDecomposition_doubleCoset_coeff_qSix
      hP hTmin hVmin hRmin hT hV hR hne hRneT hRneV hunique hU B σ τ ρ

end Zpd.PaperM2.Q6AggregateColor
