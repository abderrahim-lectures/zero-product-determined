import Research.Zpd.PaperNullstellensatzM2TopStratum

/-!
# Transversal survival for matching-detected finite sums

For a finite sum of vectors whose individual detected families are matching
covers, detection of the sum always detects a nonzero constituent cover.  The
reverse implication can fail through cancellation.  This module isolates the
exact additional input needed for the reverse implication: it suffices that
every minimum transversal of every nonzero constituent matching remains
detected in the sum.  Upward closure then gives detection of every larger cover.

This is a representation/cancellation interface, not a proof that transversal
survival holds for arbitrary cube expansions.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeSurvival

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration

variable {m : ℕ} {ι : Type*} [Fintype ι] {F : Type*} [Field F]

/-- The matchings belonging to nonzero coefficients in an indexed family. -/
noncomputable def nonzeroExpansionMatchings
    (P : ι → Finset (Finset (Fin m))) (a : ι → F) :
    Finset (Finset (Finset (Fin m))) :=
  (Finset.univ.filter (fun i => a i ≠ 0)).image P

/-- Every cover of a pair matching contains a minimum transversal of the same
cardinality as the matching.  Choose one covered label from each pair; disjointness
makes the choices injective. -/
lemma exists_pairCover_subset_card {P : Finset (Finset (Fin m))} {U : Finset (Fin m)}
    (_hP : PairMatching P) (hU : PairCover P U) :
    ∃ T : Finset (Fin m), T ⊆ U ∧ T.card = P.card ∧ PairCover P T := by
  let x : {p // p ∈ P} → Fin m := fun p => Classical.choose (hU p.val p.property)
  have hx : ∀ p, x p ∈ p.val ∩ U := fun p => Classical.choose_spec (hU p.val p.property)
  have hxinj : Function.Injective x := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hdis := _hP.2 p.val p.property q.val q.property hne
    have hxp : x p ∈ p.val := (Finset.mem_inter.mp (hx p)).1
    have hxq : x p ∈ q.val := by
      rw [hpq]
      exact (Finset.mem_inter.mp (hx q)).1
    exact (Finset.disjoint_left.mp hdis hxp hxq).elim
  let T := Finset.univ.image x
  have hTU : T ⊆ U := by
    intro y hy
    obtain ⟨p, _hp, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_inter.mp (hx p)).2
  have hTcard : T.card = P.card := by
    change (Finset.univ.image x).card = P.card
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ]
    have hc := Fintype.card_subtype (fun p => p ∈ P)
    rw [filter_mem_eq] at hc
    exact hc
  have hcover : PairCover P T := by
    intro p hp
    let p' : {p // p ∈ P} := ⟨p, hp⟩
    refine ⟨x p', Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hx p')).1, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨p', Finset.mem_univ p', rfl⟩
  exact ⟨T, hTU, hTcard, hcover⟩

/-- Detection of a finite sum of matching-detected vectors always supplies a
nonzero constituent whose matching covers the same set.  This direction needs
no non-cancellation hypothesis. -/
theorem exists_nonzero_constituent_cover_of_detected_sum
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F)
    (hγ : ∀ i, MatchingDetected (γ i) (P i))
    (α : Equiv.Perm (Fin m) → F)
    (hα : α = ∑ i, a i • γ i) {U : Finset (Fin m)}
    (hdet : Detected α U) :
    ∃ i, a i ≠ 0 ∧ PairCover (P i) U := by
  obtain ⟨σ, hσ⟩ := hdet
  rw [hα, partSum_sum] at hσ
  simp only [partSum_smul] at hσ
  have hex : ∃ i, a i * partSum (γ i) U σ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hσ
    apply Finset.sum_eq_zero
    intro i _hi
    exact hno i
  obtain ⟨i, hi⟩ := hex
  have hai : a i ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at hi
    exact hi rfl
  have hpart : partSum (γ i) U σ ≠ 0 := by
    intro hp
    rw [hp, mul_zero] at hi
    exact hi rfl
  exact ⟨i, hai, (hγ i U).mp ⟨σ, hpart⟩⟩

/-- **Transversal-survival criterion for exact matching-family detection.**
If every minimum transversal of every nonzero constituent matching is detected
in the sum, then the detected family of the sum is exactly the union of those
constituent cover families.  The forward direction is unconditional; the
reverse direction uses minimum transversals and upward closure. -/
theorem matchingFamilyDetected_sum_of_transversal_survival
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F)
    (hP : ∀ i, PairMatching (P i))
    (hγ : ∀ i, MatchingDetected (γ i) (P i))
    (α : Equiv.Perm (Fin m) → F)
    (hα : α = ∑ i, a i • γ i)
    (hsurvive : ∀ i, a i ≠ 0 → ∀ T : Finset (Fin m),
      T.card = (P i).card → PairCover (P i) T → Detected α T) :
    MatchingFamilyDetected α (nonzeroExpansionMatchings P a) := by
  intro U
  constructor
  · intro hdet
    obtain ⟨i, hai, hcover⟩ :=
      exists_nonzero_constituent_cover_of_detected_sum P γ a hγ α hα hdet
    refine ⟨P i, ?_, hcover⟩
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩
  · rintro ⟨Q, hQ, hcover⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    obtain ⟨T, hTU, hTcard, hTcover⟩ := exists_pairCover_subset_card (hP i) hcover
    exact Detected.mono hTU (hsurvive i hai T hTcard hTcover)

/-- Exact matching-family detection forces every transversal of every
nonzero constituent matching to survive.  This is the necessity direction of
the survival criterion. -/
theorem transversal_survival_of_matchingFamilyDetected_sum
    (P : ι → Finset (Finset (Fin m))) (a : ι → F)
    (α : Equiv.Perm (Fin m) → F)
    (hdet : MatchingFamilyDetected α (nonzeroExpansionMatchings P a)) :
    ∀ i, a i ≠ 0 → ∀ T : Finset (Fin m),
      T.card = (P i).card → PairCover (P i) T → Detected α T := by
  intro i hai T _hTcard hcover
  apply (hdet T).mpr
  refine ⟨P i, ?_, hcover⟩
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩

/-- **Exact cancellation interface.**  For a finite sum of matching-detected
vectors, detection is precisely the union of the nonzero constituent cover
families if and only if all minimum transversals of those constituents survive
in the sum. -/
theorem matchingFamilyDetected_sum_iff_transversal_survival
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F)
    (hP : ∀ i, PairMatching (P i))
    (hγ : ∀ i, MatchingDetected (γ i) (P i))
    (α : Equiv.Perm (Fin m) → F)
    (hα : α = ∑ i, a i • γ i) :
    MatchingFamilyDetected α (nonzeroExpansionMatchings P a) ↔
      ∀ i, a i ≠ 0 → ∀ T : Finset (Fin m),
        T.card = (P i).card → PairCover (P i) T → Detected α T := by
  constructor
  · exact transversal_survival_of_matchingFamilyDetected_sum P a α
  · exact matchingFamilyDetected_sum_of_transversal_survival P γ a hP hγ α hα

/-- A constituent is covering at `T` when its coefficient is nonzero and its
matching covers `T`. -/
def CoversConstituent (P : ι → Finset (Finset (Fin m))) (a : ι → F)
    (T : Finset (Fin m)) (i : ι) : Prop :=
  a i ≠ 0 ∧ PairCover (P i) T

/-- The block-sum functions of the nonzero covering constituents at `T`. -/
noncomputable def coveringBlockSums
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F) (T : Finset (Fin m)) :
    {i // CoversConstituent P a T i} → (Equiv.Perm (Fin m) → F) :=
  fun i σ => partSum (γ i.val) T σ

/-- Linear independence of the covering block-sum functions prevents
cancellation at `T`, so every covering constituent is detected in the sum. -/
theorem detected_of_linearIndependent_coveringBlockSums
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F)
    (hγ : ∀ i, MatchingDetected (γ i) (P i))
    (α : Equiv.Perm (Fin m) → F)
    (hα : α = ∑ i, a i • γ i)
    (hindep : ∀ T : Finset (Fin m),
      LinearIndependent F (coveringBlockSums P γ a T))
    {i : ι} {T : Finset (Fin m)}
    (hai : a i ≠ 0) (hcover : PairCover (P i) T) : Detected α T := by
  let p : ι → Prop := fun j => CoversConstituent P a T j
  let j : {i // p i} := ⟨i, hai, hcover⟩
  by_contra hnot
  have hzero : ∀ σ, partSum α T σ = 0 := by
    intro σ
    by_contra hne
    exact hnot ⟨σ, hne⟩
  have hall (σ : Equiv.Perm (Fin m)) :
      (∑ x, a x * partSum (γ x) T σ) = 0 := by
    have h := hzero σ
    rw [hα, partSum_sum] at h
    simp only [partSum_smul] at h
    exact h
  have hfilter (σ : Equiv.Perm (Fin m)) :
      (∑ x ∈ Finset.univ.filter p, a x * partSum (γ x) T σ) =
        ∑ x, a x * partSum (γ x) T σ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _hxuniv hxnot
    have hnp : ¬p x := by
      intro hp
      exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩)
    by_cases hax : a x = 0
    · rw [hax, zero_mul]
    · have hncover : ¬PairCover (P x) T := by
        intro hc
        exact hnp (show p x from ⟨hax, hc⟩)
      have hnotdet : ¬Detected (γ x) T := by
        intro hd
        exact hncover ((hγ x T).mp hd)
      have hz : partSum (γ x) T σ = 0 := by
        by_contra hne
        exact hnotdet ⟨σ, hne⟩
      rw [hz, mul_zero]
  have hzeroFun :
      (∑ j : {i // p i}, a j.val • coveringBlockSums P γ a T j) = 0 := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coveringBlockSums]
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun x => a x * partSum (γ x) T σ)]
    exact (hfilter σ).trans (hall σ)
  have hcoeff := (Fintype.linearIndependent_iff.mp (hindep T))
    (fun j : {i // p i} => a j.val) hzeroFun
  exact hai (hcoeff j)

/-- If the covering block-sum functions are linearly independent at every
transversal, all minimum transversals survive and the sum has exact
matching-family detection. -/
theorem matchingFamilyDetected_sum_of_linearIndependent_coveringBlockSums
    (P : ι → Finset (Finset (Fin m)))
    (γ : ι → Equiv.Perm (Fin m) → F) (a : ι → F)
    (hP : ∀ i, PairMatching (P i))
    (hγ : ∀ i, MatchingDetected (γ i) (P i))
    (α : Equiv.Perm (Fin m) → F)
    (hα : α = ∑ i, a i • γ i)
    (hindep : ∀ T : Finset (Fin m),
      LinearIndependent F (coveringBlockSums P γ a T)) :
    MatchingFamilyDetected α (nonzeroExpansionMatchings P a) := by
  apply matchingFamilyDetected_sum_of_transversal_survival P γ a hP hγ α hα
  intro i hai T _hTcard hcover
  exact detected_of_linearIndependent_coveringBlockSums P γ a hγ α hα hindep hai hcover

end Zpd.PaperM2.CubeSurvival
