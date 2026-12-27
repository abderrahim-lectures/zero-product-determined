import Research.Zpd.PaperNullstellensatzM2HubMiddle

/-!
# Two-word zero-total vectors have connected middle graphs

For `twoWord σ τ c = c•δ_σ - c•δ_τ`, a staircase partition is detected exactly
when it separates `σ` and `τ`.  Distinct words have a singleton separator, and
the general detected-hub theorem therefore proves middle connectivity throughout
the source range.  The coefficient sum is zero in every characteristic.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {σ τ : Equiv.Perm (Fin m)} {c : F}

/-- The coefficient function supported at one permutation word. -/
noncomputable def singleWord (σ : Equiv.Perm (Fin m)) (c : F) :
    Equiv.Perm (Fin m) → F :=
  fun ρ => if ρ = σ then c else 0

/-- A two-word vector with coefficients `c` and `-c`. -/
noncomputable def twoWord (σ τ : Equiv.Perm (Fin m)) (c : F) :
    Equiv.Perm (Fin m) → F :=
  singleWord σ c + singleWord τ (-c)

/-- Addition of coefficient functions commutes with staircase block sums. -/
lemma partSum_add (α β : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (ρ : Equiv.Perm (Fin m)) :
    partSum (α + β) U ρ = partSum α U ρ + partSum β U ρ := by
  unfold partSum
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib]

/-- The block sum of a single-word vector is its coefficient precisely when the
word lies in the selected block. -/
lemma partSum_singleWord (U : Finset (Fin m)) (ρ σ : Equiv.Perm (Fin m)) (a : F) :
    partSum (singleWord σ a) U ρ = if SameBlock U ρ σ then a else 0 := by
  classical
  unfold partSum singleWord
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact block-sum formula for a two-word vector. -/
lemma partSum_twoWord (U : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :
    partSum (twoWord σ τ c) U ρ =
      (if SameBlock U ρ σ then c else 0) +
        (if SameBlock U ρ τ then -c else 0) := by
  unfold twoWord
  rw [partSum_add, partSum_singleWord, partSum_singleWord]

/-- The two coefficients cancel in the total sum, without any characteristic
assumption and even when the two words coincide. -/
lemma sum_twoWord : (∑ ρ : Equiv.Perm (Fin m), twoWord σ τ c ρ) = 0 := by
  unfold twoWord singleWord
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  exact add_neg_cancel c

/-- For a nonzero coefficient, detection is exactly separation of the two words. -/
lemma detected_twoWord_iff (hc : c ≠ 0) (U : Finset (Fin m)) :
    Detected (twoWord σ τ c) U ↔ ¬SameBlock U σ τ := by
  constructor
  · rintro ⟨ρ, hρ⟩ hst
    apply hρ
    rw [partSum_twoWord]
    by_cases hρσ : SameBlock U ρ σ
    · have hρτ : SameBlock U ρ τ := sameBlock_trans hρσ hst
      rw [ite_eq_left hρσ, ite_eq_left hρτ]
      exact add_neg_cancel c
    · have hρτ : ¬SameBlock U ρ τ := by
        intro hρτ
        exact hρσ (sameBlock_trans hρτ (sameBlock_symm hst))
      rw [ite_eq_right hρσ, ite_eq_right hρτ]
      exact add_zero 0
  · intro hst
    refine ⟨σ, ?_⟩
    rw [partSum_twoWord, ite_eq_left (sameBlock_refl U σ), ite_eq_right hst, add_zero]
    exact hc

/-- For a singleton retained set, `before` is the indicator that the retained
label precedes the given label. -/
lemma before_singleton (σ : Equiv.Perm (Fin m)) (x j : Fin m) :
    before {x} σ j = if (σ.symm x).val < (σ.symm j).val then 1 else 0 := by
  classical
  by_cases hlt : (σ.symm x).val < (σ.symm j).val
  · simp only [before, hlt, ↓reduceIte, Finset.filter_singleton,
      Finset.card_singleton]
  · simp only [before, hlt, ↓reduceIte, Finset.filter_singleton,
      Finset.card_empty]

/-- If every singleton has the same block in two words, all inverse-position
comparisons agree and hence the words are equal. -/
lemma perm_eq_of_all_singleton_sameBlock {σ τ : Equiv.Perm (Fin m)}
    (h : ∀ x, SameBlock {x} σ τ) : σ = τ := by
  apply perm_eq_of_lt_iff
  intro y x
  by_cases hyx : y = x
  · subst y
    constructor
    · intro h
      exact (lt_irrefl _ h).elim
    · intro h
      exact (lt_irrefl _ h).elim
  have hkey := congrFun (sameBlock_iff_blockKey.mp (h y)) x
  rw [before_singleton, before_singleton] at hkey
  by_cases hlt : (σ.symm y).val < (σ.symm x).val
  · have hltτ : (τ.symm y).val < (τ.symm x).val := by
      by_contra hn
      simp only [hlt, hn, ↓reduceIte, one_ne_zero] at hkey
    exact ⟨fun _ => hltτ, fun _ => hlt⟩
  · have hnτ : ¬(τ.symm y).val < (τ.symm x).val := by
      intro ht
      simp only [hlt, ht, ↓reduceIte] at hkey
      exact Nat.zero_ne_one hkey
    exact ⟨fun h => (hlt h).elim, fun h => (hnτ h).elim⟩

/-- Two distinct words with nonzero coefficient have a detected singleton. -/
lemma exists_detected_singleton_twoWord (hc : c ≠ 0) (hst : σ ≠ τ) :
    ∃ x : Fin m, Detected (twoWord σ τ c) {x} := by
  by_contra hno
  apply hst
  apply perm_eq_of_all_singleton_sameBlock
  intro x
  by_contra hblock
  exact hno ⟨x, (detected_twoWord_iff hc {x}).mpr hblock⟩

/-- In the source range, the middle cardinality plus one fits at the maximal
source cardinality.  The proof uses only explicit natural-division lemmas. -/
lemma source_succ_half_le_min {m d : ℕ} (_hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) : m / 2 + 1 ≤ min (d - 1) m := by
  have hadd : m + 3 < 2 * d := Nat.add_lt_of_lt_sub hsource
  have hdiv : (m + 3) / 2 < d :=
    (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr (by rwa [Nat.mul_comm])
  have hEq : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m (by norm_num : 0 < 2)
  have hle : m / 2 + 1 ≤ (m + 3) / 2 := by
    rw [← hEq]
    exact Nat.div_le_div_right (Nat.add_le_add_left (by norm_num : 2 ≤ 3) m)
  have hlt : m / 2 + 1 < d := hle.trans_lt hdiv
  have hq2d : m / 2 + 2 ≤ d := by
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using Nat.succ_le_of_lt hlt
  have hsub : m / 2 + 1 ≤ d - 1 := by
    apply Nat.le_sub_of_add_le (b := 1)
    simpa only [Nat.add_assoc] using hq2d
  apply le_min hsub
  exact Nat.div_lt_self hm (by norm_num : 1 < 2)

/-- Every two-word zero-total vector has a connected detected middle graph in
the source range, over an arbitrary field. -/
theorem middleConnected_twoWord_of_source (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hc : c ≠ 0) (hst : σ ≠ τ) :
    MiddleConnected (twoWord σ τ c) (m / 2) (min (d - 1) m) := by
  by_cases hq : m / 2 = 0
  · intro T V hT hV _hTdet _hVdet
    have hTzero : T = ∅ := Finset.card_eq_zero.mp (hT.trans hq)
    have hVzero : V = ∅ := Finset.card_eq_zero.mp (hV.trans hq)
    subst T
    subst V
    exact Relation.ReflTransGen.refl
  · have hqpos : 0 < m / 2 := Nat.pos_of_ne_zero hq
    obtain ⟨x, hx⟩ := exists_detected_singleton_twoWord hc hst
    apply middleConnected_of_detected_subset {x} hx
    · simpa only [Finset.card_singleton] using (Nat.one_le_iff_ne_zero.mpr hq)
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_singleton_self x⟩
    · simpa only [Finset.card_singleton] using source_succ_half_le_min hd hm hsource

/-- The packet form matching the zero-total residual interface: the coefficient
sum vanishes and the detected middle graph is connected. -/
theorem zeroTotal_middleConnected_twoWord_of_source (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hc : c ≠ 0) (hst : σ ≠ τ) :
    (∑ ρ : Equiv.Perm (Fin m), twoWord σ τ c ρ) = 0 ∧
      MiddleConnected (twoWord σ τ c) (m / 2) (min (d - 1) m) :=
  ⟨sum_twoWord, middleConnected_twoWord_of_source hd hm hsource hc hst⟩

end Zpd.PaperM2.PartitionKernel
