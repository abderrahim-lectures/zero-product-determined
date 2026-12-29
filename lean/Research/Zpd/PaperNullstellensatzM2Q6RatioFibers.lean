import Research.Zpd.PaperNullstellensatzM2Q6EqualityGeometry
import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit

/-!
# Ratio fibers in the tripartite `q = 6` configuration

The unique tripartite equality configuration has only three possible pointwise
ratios on source-support words.  Indeed, an allowed seven-set isolating a word
contains exactly one of the three minimal detected sets, and coarsening
identifies the corresponding local scalars.  Since deleting any ratio fiber
leaves a nonzero residual with at least sixteen words, the source support has
at least 24 words over every field.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6RatioFibers

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportFiberAudit

universe u
variable {F : Type u} [Field F]

/-- Division form of a source ratio fiber, valid in every word length. -/
lemma filter_div_ratio_eq_sourceRatioFiber {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (lam : F) :
    (wordSupport α).filter (fun σ => β σ / α σ = lam) =
      sourceRatioFiber α β lam := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσmem, hratio⟩ := Finset.mem_filter.mp hσ
    have hα : α σ ≠ 0 := mem_wordSupport.mp hσmem
    apply Finset.mem_filter.mpr
    refine ⟨hσmem, ?_⟩
    rw [← hratio]
    exact (div_mul_cancel₀ (β σ) hα).symm
  · intro hσ
    obtain ⟨hσmem, heq⟩ := Finset.mem_filter.mp hσ
    have hα : α σ ≠ 0 := mem_wordSupport.mp hσmem
    apply Finset.mem_filter.mpr
    exact ⟨hσmem, (div_eq_iff hα).mpr heq⟩

/-- A non-proportional uniform-four pair at `q = 6` has at most three
pointwise ratios on source-support words.  No low-margin hypothesis is needed:
the tripartite geometry alone controls every isolated support word. -/
theorem card_ratio_image_le_three_of_uniform_four_qSix_of_not_smul
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ((wordSupport α).image (fun σ => β σ / α σ)).card ≤ 3 := by
  obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
    _hTcard, _hVcard, _hRcard, _hdisj, _hTR, _hVR,
    hT, hV, hR, _hne, _hRneT, _hRneV, hunique⟩ :=
    (Zpd.PaperM2.Q6EqualityGeometry.exists_smul_or_unique_tripartite_qSix
      hP honly).resolve_left hnot
  let S : Finset (Equiv.Perm (Fin 12)) := wordSupport α
  let r : Equiv.Perm (Fin 12) → F := fun σ => β σ / α σ
  change (S.image r).card ≤ 3
  have hd : 2 ≤ 8 := of_decide_eq_true rfl
  have hm : 1 ≤ 12 := of_decide_eq_true rfl
  have hsource : 12 < 2 * 8 - 3 := of_decide_eq_true rfl
  have hratio : ∀ σ ∈ S, r σ = lamT ∨ r σ = lamV ∨ r σ = lamR := by
    intro σ hσ
    have hασ : α σ ≠ 0 := mem_wordSupport.mp hσ
    obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
    have hUallowed : U.card < 8 := by
      rw [hUcard]
      exact of_decide_eq_true rfl
    have hUdet : Detected α U := detected_of_isolates hUisol hασ
    obtain ⟨E, hEU, hEmin⟩ := exists_minimalDetected_subset hUdet
    obtain ⟨lamU, hU⟩ := hP U hUallowed
    have hrU : r σ = lamU := by
      have heq := hU σ
      rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at heq
      exact (div_eq_iff hασ).mpr heq
    rcases hunique E hEmin with rfl | rfl | rfl
    · left
      obtain ⟨τ, hτ⟩ := hEmin.1
      have hlam := lam_eq_of_subset hEU hT hU τ hτ
      exact hrU.trans hlam.symm
    · right; left
      obtain ⟨τ, hτ⟩ := hEmin.1
      have hlam := lam_eq_of_subset hEU hV hU τ hτ
      exact hrU.trans hlam.symm
    · right; right
      obtain ⟨τ, hτ⟩ := hEmin.1
      have hlam := lam_eq_of_subset hEU hR hU τ hτ
      exact hrU.trans hlam.symm
  have himage : S.image r ⊆ {lamT, lamV, lamR} := by
    intro lam hlam
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hlam
    rcases hratio σ hσ with h | h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr h))))
  exact (Finset.card_le_card himage).trans Finset.card_le_three

/-- A non-proportional uniform-four counterexample at `q = 6` has at least 24
source-support words.  This uses only its induced tripartite configuration;
no finite-field cardinality or extra existence premise occurs. -/
theorem twentyFour_le_wordSupport_of_uniform_four_qSix_of_not_smul
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (hK : LowMarginKernel α 4)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    24 ≤ (wordSupport α).card := by
  let S : Finset (Equiv.Perm (Fin 12)) := wordSupport α
  let r : Equiv.Perm (Fin 12) → F := fun σ => β σ / α σ
  have hd : 2 ≤ 8 := of_decide_eq_true rfl
  have hm : 1 ≤ 12 := of_decide_eq_true rfl
  have hsource : 12 < 2 * 8 - 3 := of_decide_eq_true rfl
  have himageCard : (S.image r).card ≤ 3 := by
    exact card_ratio_image_le_three_of_uniform_four_qSix_of_not_smul hP honly hnot
  have hfiber : ∀ lam : F, (S.filter (fun σ => r σ = lam)).card ≤ S.card - 16 := by
    intro lam
    have heq : S.filter (fun σ => r σ = lam) = sourceRatioFiber α β lam := by
      exact filter_div_ratio_eq_sourceRatioFiber lam
    rw [heq]
    have hbound := two_pow_add_card_sourceRatioFiber_le
      (t := 4) hd hsource (of_decide_eq_true rfl) hP hK hnot lam
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rw [hpow] at hbound
    change (sourceRatioFiber α β lam).card ≤ (wordSupport α).card - 16
    have hfinal : (sourceRatioFiber α β lam).card ≤
        (wordSupport α).card - 16 := by
      omega; done
    exact hfinal
  have hcount : S.card ≤ (S.card - 16) * (S.image r).card := by
    apply Finset.card_le_mul_card_image
    intro lam _hlam
    exact hfiber lam
  have hmul : (S.card - 16) * (S.image r).card ≤ (S.card - 16) * 3 :=
    Nat.mul_le_mul_left (S.card - 16) himageCard
  have hmain := hcount.trans hmul
  have hlarge : 17 ≤ S.card := by
    by_contra hsmall
    have hle : S.card ≤ 16 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hsmall)
    apply hnot
    apply Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
      hd hm hsource (of_decide_eq_true rfl) hP hK
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rw [hpow]
    exact hle
  change 24 ≤ S.card
  have hfinal : 24 ≤ S.card := by
    omega; done
  exact hfinal

end Zpd.PaperM2.Q6RatioFibers
