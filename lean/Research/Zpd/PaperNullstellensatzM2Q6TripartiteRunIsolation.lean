import Research.Zpd.PaperNullstellensatzM2Q6ResidualDetection
import Research.Zpd.PaperNullstellensatzM2Q6RatioFibers
import Research.Zpd.PaperNullstellensatzM2RunCoverParity

/-!
# Pair-union isolation in the tripartite `q = 6` configuration

The exact run-cover estimate at `(d,m) = (8,12)` has an equality case which is
absent at `(7,10)`.  For a residual supported word, the canonical equality
theorem produces an eight-label isolating set.  Exact residual detection in
the tripartite configuration forces that set to be the union of the subtracted
four-set with one of the other two tripartite four-sets.  The same argument
shows that all gaps of the subtracted set are even at the word.

Every source-support word has one of the three local pointwise scalars.  After
subtracting a *different* tripartite scalar, it is residual-supported.  Hence
every source-support word is isolated by one of the three eight-label unions
of two tripartite blocks.  This is exact coefficient/run information at the
open boundary; it does not extend `PartitionProp` to eight-label sets and does
not by itself synchronize the three local scalars.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TripartiteRunIsolation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u
variable {F : Type u} [Field F]

/-- If a source-supported word has pointwise scalar `a`, then the residual at
any different scalar `b` is nonzero there.  The statement is division-free. -/
lemma residual_apply_ne_zero_of_eq_mul_of_ne {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {σ : Equiv.Perm (Fin m)} {a b : F}
    (hα : α σ ≠ 0) (hratio : β σ = a * α σ) (hab : a ≠ b) :
    residual α β b σ ≠ 0 := by
  change β σ - b * α σ ≠ 0
  rw [hratio, ← sub_mul]
  have hfactor : a - b ≠ 0 := sub_ne_zero.mpr hab
  exact mul_ne_zero hfactor hα

/-- At a residual-supported word in the tripartite configuration, the root
four-set has maximal run cost and zero odd-gap defect.  More precisely, the
word is isolated by the eight-label union of the root with one of the other
two tripartite four-sets. -/
theorem exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hσ : residual α β lamT σ ≠ 0) :
    (Isolates (T ∪ V) σ ∨ Isolates (T ∪ (T ∪ V)ᶜ) σ) ∧
      oddGapCount T σ = 0 := by
  have hbalance : 12 + T.card = 2 * 8 := by
    rw [hTcard]
  have hodd : oddGapCount T σ = 0 :=
    Zpd.PaperM2.PartitionKernel.oddGapCount_eq_zero_of_residual_support_of_two_mul
      hP hTmin.1 hT hσ hbalance
  have hbound : runCoverBound σ T = 8 := by
    apply Nat.le_antisymm
    · have hhi := runCoverBound_le_parity σ T
      rw [hTcard] at hhi
      have hhalf : (12 + 4) / 2 = 8 := of_decide_eq_true rfl
      rw [hhalf] at hhi
      exact hhi
    · exact Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
        hP hTmin.1 hT hσ
  obtain ⟨U, W, lamW, hTU, hUisol, hUcard, hWU, hWcard,
    hWdetα, hWdetRes, hW, hWne, hUunion, hinter⟩ :=
    Zpd.PaperM2.ResidualRunCover.exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
      (q := 6) hP hTmin.1 hT hσ hbound
  have hresdetect : ∀ A : Finset (Fin 12), Detected (residual α β lamT) A ↔
      V ⊆ A ∨ (T ∪ V)ᶜ ⊆ A :=
    Zpd.PaperM2.Q6ResidualDetection.detected_residual_iff_of_tripartite_qSix
      hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique
  refine ⟨?_, hodd⟩
  rcases (hresdetect W).mp hWdetRes with hVW | hRW
  · left
    have hsub : T ∪ V ⊆ U := by
      rw [hUunion]
      intro x hx
      rcases Finset.mem_union.mp hx with hxT | hxV
      · exact Finset.mem_union.mpr (Or.inl hxT)
      · exact Finset.mem_union.mpr (Or.inr (hVW hxV))
    have hcardUnion : (T ∪ V).card = 8 := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard, hVcard]
    have heq : T ∪ V = U := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcardUnion, hUcard]
    rw [heq]
    exact hUisol
  · right
    have hsub : T ∪ (T ∪ V)ᶜ ⊆ U := by
      rw [hUunion]
      intro x hx
      rcases Finset.mem_union.mp hx with hxT | hxR
      · exact Finset.mem_union.mpr (Or.inl hxT)
      · exact Finset.mem_union.mpr (Or.inr (hRW hxR))
    have hcardUnion : (T ∪ (T ∪ V)ᶜ).card = 8 := by
      rw [Finset.card_union_of_disjoint hTR, hTcard, hRcard]
    have heq : T ∪ (T ∪ V)ᶜ = U := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcardUnion, hUcard]
    rw [heq]
    exact hUisol

/-- Every source-support word has the pointwise scalar of one of the three
tripartite blocks.  An allowed seven-set isolates the word and contains exactly
one minimal detected block, whose scalar coarsens to that seven-set. -/
theorem ratio_eq_tripartite_scalar_of_mem_wordSupport
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ wordSupport α) :
    β σ = lamT * α σ ∨ β σ = lamV * α σ ∨ β σ = lamR * α σ := by
  have hασ : α σ ≠ 0 := mem_wordSupport.mp hσ
  have hd : 2 ≤ 8 := of_decide_eq_true rfl
  have hm : 1 ≤ 12 := of_decide_eq_true rfl
  have hsource : 12 < 2 * 8 - 3 := of_decide_eq_true rfl
  obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
  have hUallowed : U.card < 8 := by
    rw [hUcard]
    exact of_decide_eq_true rfl
  have hUdet : Detected α U := detected_of_isolates hUisol hασ
  obtain ⟨E, hEU, hEmin⟩ := exists_minimalDetected_subset hUdet
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hratio : β σ = lamU * α σ := by
    have heq := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at heq
    exact heq
  rcases hunique E hEmin with rfl | rfl | rfl
  · left
    obtain ⟨τ, hτ⟩ := hEmin.1
    have hlam := lam_eq_of_subset hEU hT hU τ hτ
    rw [hratio, hlam]
  · right; left
    obtain ⟨τ, hτ⟩ := hEmin.1
    have hlam := lam_eq_of_subset hEU hV hU τ hτ
    rw [hratio, hlam]
  · right; right
    obtain ⟨τ, hτ⟩ := hEmin.1
    have hlam := lam_eq_of_subset hEU hR hU τ hτ
    rw [hratio, hlam]

/-- **Pair-union isolation on all source support.**  Every source-support
word is isolated by one of the three eight-label unions of two tripartite
blocks.  The proof subtracts a scalar different from the word's pointwise
ratio and applies the exact residual isolation theorem. -/
theorem exists_pairUnion_isolates_of_mem_wordSupport_tripartite_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ wordSupport α) :
    Isolates (T ∪ V) σ ∨ Isolates (T ∪ (T ∪ V)ᶜ) σ ∨
      Isolates (V ∪ (T ∪ V)ᶜ) σ := by
  have hασ : α σ ≠ 0 := mem_wordSupport.mp hσ
  rcases ratio_eq_tripartite_scalar_of_mem_wordSupport hP hT hV hR hunique hσ with
    hratioT | hratioV | hratioR
  · have hres : residual α β lamV σ ≠ 0 :=
      residual_apply_ne_zero_of_eq_mul_of_ne hασ hratioT hne
    have hRmin' : MinimalDetected α (V ∪ T)ᶜ := by
      simpa only [Finset.union_comm] using hRmin
    have hRcard' : (V ∪ T)ᶜ.card = 4 := by
      simpa only [Finset.union_comm] using hRcard
    have hR' : ∀ τ, partSum β (V ∪ T)ᶜ τ = lamR * partSum α (V ∪ T)ᶜ τ := by
      simpa only [Finset.union_comm] using hR
    have hunique' : ∀ E : Finset (Fin 12), MinimalDetected α E →
        E = V ∨ E = T ∨ E = (V ∪ T)ᶜ := by
      intro E hE
      rcases hunique E hE with hET | hEV | hER
      · exact Or.inr (Or.inl hET)
      · exact Or.inl hEV
      · exact Or.inr (Or.inr (by simpa only [Finset.union_comm] using hER))
    have hVR' : Disjoint V (V ∪ T)ᶜ := by
      simpa only [Finset.union_comm V T] using hVR
    have hiso := (exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
      hP hVmin hTmin hRmin' hVcard hTcard hRcard' hdisj.symm hVR'
      hV hT hR' hne.symm hRneV hunique' hres).1
    rcases hiso with hVT | hVRiso
    · left
      simpa only [Finset.union_comm V T] using hVT
    · exact Or.inr (Or.inr (by
        simpa only [Finset.union_comm V T] using hVRiso))
  · have hres : residual α β lamT σ ≠ 0 :=
      residual_apply_ne_zero_of_eq_mul_of_ne hασ hratioV hne.symm
    rcases (exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR
      hT hV hR hne hRneT hunique hres).1 with hTV | hTRiso
    · exact Or.inl hTV
    · exact Or.inr (Or.inl hTRiso)
  · have hres : residual α β lamT σ ≠ 0 :=
      residual_apply_ne_zero_of_eq_mul_of_ne hασ hratioR hRneT
    rcases (exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR
      hT hV hR hne hRneT hunique hres).1 with hTV | hTRiso
    · exact Or.inl hTV
    · exact Or.inr (Or.inl hTRiso)

/-- **Global q=6 dichotomy with pair-union isolation.**  The canonical
uniform-minimal-four alternative is global proportionality.  In its
tripartite alternative, every source-support word is isolated by an
 eight-label union of two of the three minimal detected blocks. -/
theorem exists_smul_or_pairUnionIsolation_qSix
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
        (∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) ∧
        ∀ σ, σ ∈ wordSupport α →
          Isolates (T ∪ V) σ ∨ Isolates (T ∪ (T ∪ V)ᶜ) σ ∨
            Isolates (V ∪ (T ∪ V)ᶜ) σ := by
  rcases Zpd.PaperM2.Q6ResidualDetection.exists_smul_or_tripartite_residualDetection_qSix
    hP honly with hsmul | htri
  · exact Or.inl hsmul
  · obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique, _hresdetect⟩ := htri
    refine Or.inr ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR, hT, hV, hR,
      hne, hRneT, hRneV, hunique, ?_⟩
    intro σ hσ
    exact exists_pairUnion_isolates_of_mem_wordSupport_tripartite_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ

end Zpd.PaperM2.Q6TripartiteRunIsolation
