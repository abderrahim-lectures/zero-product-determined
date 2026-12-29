import Research.Zpd.PaperNullstellensatzM2TargetFourStratum

/-!
# The uniform minimal-four equality case at `q = 6`

At `(d,m) = (8,12)`, two unequal-scalar minimal detected four-sets must be
disjoint. This module sharpens that equality case without assuming any new
connectivity or existence property. Residual-minimal complements are
source-minimal by the canonical target-to-source theorem. Under the uniform
four-set hypothesis, applying this observation at both scalars forces the
complement of their union to be a third minimal detected four-set with a third
scalar. The scalar-gap inequality then proves that these three sets are the
only minimal detected sets.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6EqualityGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u
variable {F : Type u} [Field F]

/-- A source-minimal allowed set remains minimal detected after subtracting a
different local scalar. This is the general-dimension form of the canonical
residual-minimality argument. -/
theorem minimalDetected_residual_of_scalar_ne_general {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T : Finset (Fin m)} (hTmin : MinimalDetected α T) (hTcard : T.card < d)
    {lam lamT : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) (hne : lamT ≠ lam) :
    MinimalDetected (residual α β lam) T := by
  have hTres : Detected (residual α β lam) T :=
    (detected_residual_iff_scalar_ne hTmin.1 hT).mpr hne
  refine ⟨hTres, ?_⟩
  intro S hSsub hSdet
  have hScard : S.card < d := by
    have hlt := Finset.card_lt_card hSsub
    exact lt_trans hlt hTcard
  exact hTmin.2 S hSsub (detected_alpha_of_detected_residual hP hScard hSdet)

/-- Two detected four-sets with different local scalars in the `(8,12)` boundary
are disjoint. This is the intersection form of the canonical residual gap. -/
lemma disjoint_of_scalar_ne_four_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} (hTdet : Detected α T) (hVdet : Detected α V)
    (hTcard : T.card = 4) (hVcard : V.card = 4) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV) : Disjoint T V := by
  have hgap := card_inter_add_le_of_scalars_ne hP hTdet hVdet hT hV hne
  rw [hTcard, hVcard] at hgap
  have hle : (T ∩ V).card ≤ 0 :=
    Nat.le_of_add_le_add_left (a := 8) (c := 0) hgap
  have hinter : (T ∩ V).card = 0 := Nat.eq_zero_of_le_zero hle
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)

/-- If every source-minimal detected set has four labels, a disjoint
unequal-scalar pair `T,V` forces the complementary four-set `(T ∪ V)ᶜ` to be
source-minimal detected with scalar different from that of `T`.

The new step is to refine the residual-detected complement of `V`, rather than
to use the unavailable partition relation on its eight-label complement. -/
theorem exists_complement_minimal_four_scalar_ne_left_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4)
    {T V : Finset (Fin 12)} (hTmin : MinimalDetected α T)
    (hVmin : MinimalDetected α V) (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hdisj : Disjoint T V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV) :
    ∃ lamR : F, MinimalDetected α (T ∪ V)ᶜ ∧ (T ∪ V)ᶜ.card = 4 ∧
      (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
      lamR ≠ lamT ∧ Disjoint T (T ∪ V)ᶜ ∧ Disjoint V (T ∪ V)ᶜ := by
  have hVallowed : V.card < 8 := by
    rw [hVcard]
    exact of_decide_eq_true rfl
  have hVres : MinimalDetected (residual α β lamT) V :=
    minimalDetected_residual_of_scalar_ne_general hP hVmin hVallowed hV hne.symm
  have hVCres : Detected (residual α β lamT) Vᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hVres
  obtain ⟨W, hWVC, hWmin⟩ := exists_minimalDetected_subset hVCres
  have hWle : W.card ≤ 6 :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
      (q := 6) hWmin
  have hWallowed : W.card < 8 :=
    lt_of_le_of_lt hWle (of_decide_eq_true rfl)
  have hPres : PartitionProp α (residual α β lamT) 8 :=
    partitionProp_residual hP lamT
  have hWminα : MinimalDetected α W :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hWallowed hWmin
  have hWcard : W.card = 4 := honly W hWminα
  obtain ⟨lamW, hW⟩ := hP W hWallowed
  have hWne : lamW ≠ lamT :=
    (detected_residual_iff_scalar_ne hWminα.1 hW).mp hWmin.1
  have hTW : Disjoint T W := disjoint_of_scalar_ne_four_qSix
    hP hTmin.1 hWminα.1 hTcard hWcard hT hW hWne.symm
  have hVW : Disjoint V W := by
    apply Finset.disjoint_left.mpr
    intro x hxV hxW
    exact (Finset.mem_compl.mp (hWVC hxW)) hxV
  have hunionCard : (T ∪ V).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hVcard]
  have hRcard : (T ∪ V)ᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hunionCard]
  have hWR : W ⊆ (T ∪ V)ᶜ := by
    intro x hxW
    apply Finset.mem_compl.mpr
    intro hxunion
    rcases Finset.mem_union.mp hxunion with hxT | hxV
    · exact Finset.disjoint_left.mp hTW hxT hxW
    · exact Finset.disjoint_left.mp hVW hxV hxW
  have hWeq : W = (T ∪ V)ᶜ := by
    apply Finset.eq_of_subset_of_card_le hWR
    rw [hWcard, hRcard]
  subst W
  exact ⟨lamW, hWminα, hRcard, hW, hWne, hTW, hVW⟩

/-- **Tripartite equality reduction.** In the uniform minimal-four case at
`(d,m) = (8,12)`, two disjoint unequal-scalar classes force exactly three
minimal detected sets. They are the displayed three disjoint four-sets, and
their three local scalars are pairwise distinct. -/
theorem eq_three_minimalDetected_of_two_scalar_four_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4)
    {T V : Finset (Fin 12)} (hTmin : MinimalDetected α T)
    (hVmin : MinimalDetected α V) (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hdisj : Disjoint T V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV) :
    ∃ lamR : F, MinimalDetected α (T ∪ V)ᶜ ∧ (T ∪ V)ᶜ.card = 4 ∧
      (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
      lamR ≠ lamT ∧ lamR ≠ lamV ∧ Disjoint T (T ∪ V)ᶜ ∧
      Disjoint V (T ∪ V)ᶜ ∧
      ∀ E : Finset (Fin 12), MinimalDetected α E →
        E = T ∨ E = V ∨ E = (T ∪ V)ᶜ := by
  obtain ⟨lamR, hRmin, hRcard, hR, hRneT, hTR, hVR⟩ :=
    exists_complement_minimal_four_scalar_ne_left_qSix
      hP honly hTmin hVmin hTcard hVcard hdisj hT hV hne
  obtain ⟨lamR', hRmin', hRcard', hR', hRneV', hVR', hTR'⟩ :=
    exists_complement_minimal_four_scalar_ne_left_qSix
      hP honly hVmin hTmin hVcard hTcard hdisj.symm hV hT hne.symm
  have hR'eq : (V ∪ T)ᶜ = (T ∪ V)ᶜ := by
    rw [Finset.union_comm]
  rw [hR'eq] at hRmin' hRcard' hR' hVR' hTR'
  have hlamR' : lamR' = lamR := by
    obtain ⟨σ, hσ⟩ := hRmin.1
    have heq : lamR' * partSum α (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ := by
      rw [← hR' σ, ← hR σ]
    exact mul_right_cancel₀ hσ heq
  have hRneV : lamR ≠ lamV := by
    rw [← hlamR']
    exact hRneV'
  refine ⟨lamR, hRmin, hRcard, hR, hRneT, hRneV, hTR, hVR, ?_⟩
  intro E hEmin
  have hEcard : E.card = 4 := honly E hEmin
  have hEallowed : E.card < 8 := by
    rw [hEcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamE, hE⟩ := hP E hEallowed
  by_cases hETscalar : lamE = lamT
  · have hEVscalar : lamE ≠ lamV := by
      rw [hETscalar]
      exact hne
    have hERscalar : lamE ≠ lamR := by
      rw [hETscalar]
      exact Ne.symm hRneT
    have hEV : Disjoint E V := disjoint_of_scalar_ne_four_qSix
      hP hEmin.1 hVmin.1 hEcard hVcard hE hV hEVscalar
    have hER : Disjoint E (T ∪ V)ᶜ := disjoint_of_scalar_ne_four_qSix
      hP hEmin.1 hRmin.1 hEcard hRcard hE hR hERscalar
    have hET : E ⊆ T := by
      intro x hxE
      have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp hEV hxE hxV
      have hxR : x ∉ (T ∪ V)ᶜ := fun hxR => Finset.disjoint_left.mp hER hxE hxR
      have hxunion : x ∈ T ∪ V := by
        by_contra hxnot
        exact hxR (Finset.mem_compl.mpr hxnot)
      exact (Finset.mem_union.mp hxunion).resolve_right hxV
    left
    apply Finset.eq_of_subset_of_card_le hET
    rw [hEcard, hTcard]
  · have hET : Disjoint E T := disjoint_of_scalar_ne_four_qSix
      hP hEmin.1 hTmin.1 hEcard hTcard hE hT hETscalar
    by_cases hEVscalar : lamE = lamV
    · have hERscalar : lamE ≠ lamR := by
        rw [hEVscalar]
        exact Ne.symm hRneV
      have hER : Disjoint E (T ∪ V)ᶜ := disjoint_of_scalar_ne_four_qSix
        hP hEmin.1 hRmin.1 hEcard hRcard hE hR hERscalar
      have hEV : E ⊆ V := by
        intro x hxE
        have hxT : x ∉ T := fun hxT => Finset.disjoint_left.mp hET hxE hxT
        have hxR : x ∉ (T ∪ V)ᶜ := fun hxR => Finset.disjoint_left.mp hER hxE hxR
        have hxunion : x ∈ T ∪ V := by
          by_contra hxnot
          exact hxR (Finset.mem_compl.mpr hxnot)
        exact (Finset.mem_union.mp hxunion).resolve_left hxT
      right; left
      apply Finset.eq_of_subset_of_card_le hEV
      rw [hEcard, hVcard]
    · have hEV : Disjoint E V := disjoint_of_scalar_ne_four_qSix
        hP hEmin.1 hVmin.1 hEcard hVcard hE hV hEVscalar
      by_cases hERscalar : lamE = lamR
      · have hER : E ⊆ (T ∪ V)ᶜ := by
          intro x hxE
          apply Finset.mem_compl.mpr
          intro hxunion
          rcases Finset.mem_union.mp hxunion with hxT | hxV
          · exact Finset.disjoint_left.mp hET hxE hxT
          · exact Finset.disjoint_left.mp hEV hxE hxV
        right; right
        apply Finset.eq_of_subset_of_card_le hER
        rw [hEcard, hRcard]
      · have hER : Disjoint E (T ∪ V)ᶜ := disjoint_of_scalar_ne_four_qSix
          hP hEmin.1 hRmin.1 hEcard hRcard hE hR hERscalar
        have hempty : E = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hxE
          have hxT : x ∉ T := fun hxT => Finset.disjoint_left.mp hET hxE hxT
          have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp hEV hxE hxV
          have hxR : x ∉ (T ∪ V)ᶜ := fun hxR => Finset.disjoint_left.mp hER hxE hxR
          have hxunion : x ∈ T ∪ V := by
            by_contra hxnot
            exact hxR (Finset.mem_compl.mpr hxnot)
          exact (Finset.mem_union.mp hxunion).elim hxT hxV
        have hzero : E.card = 0 := by rw [hempty, Finset.card_empty]
        have hfalse : 4 = 0 := hEcard.symm.trans hzero
        exact (of_decide_eq_false rfl hfalse).elim

/-- Unconditional global form of the equality reduction.  Every uniform
minimal-four `(8,12)` partition pair is either globally proportional or has a
unique tripartite three-scalar configuration.  No tripartite-exclusion
hypothesis is assumed. -/
theorem exists_smul_or_unique_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4) :
    (∃ lam : F, β = lam • α) ∨
      ∃ (T V : Finset (Fin 12)) (lamT lamV lamR : F),
        MinimalDetected α T ∧ MinimalDetected α V ∧
        MinimalDetected α (T ∪ V)ᶜ ∧
        T.card = 4 ∧ V.card = 4 ∧ (T ∪ V)ᶜ.card = 4 ∧
        Disjoint T V ∧ Disjoint T (T ∪ V)ᶜ ∧ Disjoint V (T ∪ V)ᶜ ∧
        (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
        (∀ σ, partSum β V σ = lamV * partSum α V σ) ∧
        (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
        lamT ≠ lamV ∧ lamR ≠ lamT ∧ lamR ≠ lamV ∧
        ∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ := by
  by_cases hjoin : ∀ (T V : Finset (Fin 12)) (lamT lamV : F),
      MinimalDetected α T → MinimalDetected α V →
      T.card = 4 → V.card = 4 → Disjoint T V →
      (∀ σ, partSum β T σ = lamT * partSum α T σ) →
      (∀ σ, partSum β V σ = lamV * partSum α V σ) → lamT = lamV
  · left
    have hcover : SingletonCover 12 (min (8 - 1) 12) :=
      singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl)
    have hu : min (8 - 1) 12 < 8 := of_decide_eq_true rfl
    by_cases hsome : ∃ T : Finset (Fin 12), MinimalDetected α T
    · obtain ⟨T, hTmin⟩ := hsome
      have hTcard : T.card = 4 := honly T hTmin
      have hTallowed : T.card < 8 := by
        rw [hTcard]
        exact of_decide_eq_true rfl
      obtain ⟨lamT, hT⟩ := hP T hTallowed
      apply exists_smul_of_uniformDetectedScalar hcover hu hP lamT
      intro U hUcard hUdet
      obtain ⟨E, hEU, hEmin⟩ := exists_minimalDetected_subset hUdet
      have hEcard : E.card = 4 := honly E hEmin
      have hEallowed : E.card < 8 := by
        rw [hEcard]
        exact of_decide_eq_true rfl
      obtain ⟨lamE, hE⟩ := hP E hEallowed
      obtain ⟨lamU, hU⟩ := hP U hUcard
      have hETscalar : lamE = lamT := by
        by_cases hET : Disjoint E T
        · exact hjoin E T lamE lamT hEmin hTmin hEcard hTcard hET hE hT
        · by_contra hne
          exact hET (disjoint_of_scalar_ne_four_qSix
            hP hEmin.1 hTmin.1 hEcard hTcard hE hT hne)
      obtain ⟨σ, hσ⟩ := hEmin.1
      have hEUlam : lamE = lamU := lam_eq_of_subset hEU hE hU σ hσ
      have hUTlam : lamU = lamT := hEUlam.symm.trans hETscalar
      intro τ
      rw [hU τ, hUTlam]
    · apply exists_smul_of_uniformDetectedScalar hcover hu hP 0
      intro U _hUcard hUdet
      obtain ⟨E, _hEU, hEmin⟩ := exists_minimalDetected_subset hUdet
      exact (hsome ⟨E, hEmin⟩).elim
  · right
    push Not at hjoin
    obtain ⟨T, V, lamT, lamV, hTmin, hVmin, hTcard, hVcard,
      hdisj, hT, hV, hne⟩ := hjoin
    obtain ⟨lamR, hRmin, hRcard, hR, hRneT, hRneV, hTR, hVR, hunique⟩ :=
      eq_three_minimalDetected_of_two_scalar_four_qSix
        hP honly hTmin hVmin hTcard hVcard hdisj hT hV hne
    exact ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR, hT, hV, hR,
      hne, hRneT, hRneV, hunique⟩

end Zpd.PaperM2.Q6EqualityGeometry
