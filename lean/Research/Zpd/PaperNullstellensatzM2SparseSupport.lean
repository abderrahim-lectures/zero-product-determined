import Research.Zpd.PaperNullstellensatzM2TwoWordMiddle
import Research.Zpd.PaperNullstellensatzM2ParityIntegration

/-!
# Sparse zero-total vectors on three permutation words

A three-word vector is written as two cancelling pairs with a common word.
Its coefficients are `a+b`, `-a`, and `-b`, so its total sum is zero in every
characteristic.  When these three coefficients are nonzero, a staircase block
sum can vanish only when all three words lie in that block.  Consequently a
singleton retained set is detected whenever the words are not all equal.
The canonical detected-hub and small-detected-set theorems then give both
middle connectivity and the matrix zero-locus conclusion for this family.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {σ τ η : Equiv.Perm (Fin m)} {a b : F}

/-- A zero-total vector with coefficients `a+b`, `-a`, and `-b` at the three
words `σ`, `τ`, and `η`.  The words need not be distinct; in that case the
formula still gives the correct two-word or one-word specialization. -/
noncomputable def threeWord (σ τ η : Equiv.Perm (Fin m)) (a b : F) :
    Equiv.Perm (Fin m) → F :=
  twoWord σ τ a + twoWord σ η b

/-- Expansion of a staircase block sum of `threeWord` into the six signed
contributions from its two cancelling pairs. -/
lemma partSum_threeWord (U : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :
    partSum (threeWord σ τ η a b) U ρ =
      ((if SameBlock U ρ σ then a else 0) +
        (if SameBlock U ρ τ then -a else 0)) +
      ((if SameBlock U ρ σ then b else 0) +
        (if SameBlock U ρ η then -b else 0)) := by
  unfold threeWord
  rw [partSum_add, partSum_twoWord, partSum_twoWord]

/-- The coefficient sum of `threeWord` vanishes, with no assumption on the
field or on distinctness of the three words. -/
lemma sum_threeWord :
    (∑ ρ : Equiv.Perm (Fin m), threeWord σ τ η a b ρ) = 0 := by
  unfold threeWord
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, sum_twoWord, sum_twoWord, add_zero]

/-- Under the three nonzero-coefficient hypotheses, a retained set is
undetected precisely when `σ`, `τ`, and `η` all have the same staircase block.
If exactly one pair is separated, the nonzero sum at `σ` is respectively
`a+b`, `a`, or `b` according as neither, the second, or the first pair agrees. -/
lemma detected_threeWord_iff (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (U : Finset (Fin m)) :
    Detected (threeWord σ τ η a b) U ↔
      ¬(SameBlock U σ τ ∧ SameBlock U σ η) := by
  constructor
  · rintro ⟨ρ, hρ⟩ ⟨hστ, hση⟩
    apply hρ
    by_cases hρσ : SameBlock U ρ σ
    · have hρτ : SameBlock U ρ τ := sameBlock_trans hρσ hστ
      have hρη : SameBlock U ρ η := sameBlock_trans hρσ hση
      simp only [partSum_threeWord, hρσ, hρτ, hρη, ↓reduceIte,
        add_neg_cancel, add_zero]
    · have hρτ : ¬SameBlock U ρ τ := by
        intro hρτ
        exact hρσ (sameBlock_trans hρτ (sameBlock_symm hστ))
      have hρη : ¬SameBlock U ρ η := by
        intro hρη
        exact hρσ (sameBlock_trans hρη (sameBlock_symm hση))
      simp only [partSum_threeWord, hρσ, hρτ, hρη, ↓reduceIte, add_zero]
  · intro hsep
    by_cases hστ : SameBlock U σ τ
    · by_cases hση : SameBlock U σ η
      · exact (hsep ⟨hστ, hση⟩).elim
      · refine ⟨σ, ?_⟩
        simpa only [partSum_threeWord, sameBlock_refl, hστ, hση, ↓reduceIte,
          add_neg_cancel, zero_add, add_zero] using hb
    · by_cases hση : SameBlock U σ η
      · refine ⟨σ, ?_⟩
        simpa only [partSum_threeWord, sameBlock_refl, hστ, hση, ↓reduceIte,
          add_zero, add_neg_cancel] using ha
      · refine ⟨σ, ?_⟩
        simpa only [partSum_threeWord, sameBlock_refl, hστ, hση, ↓reduceIte,
          add_zero] using hab

/-- If at least one of the two pairs consists of distinct words, some
singleton retained set detects `threeWord`.  Otherwise all singleton block
relations would agree on that pair, forcing the two permutations to be equal. -/
lemma exists_detected_singleton_threeWord
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hsep : σ ≠ τ ∨ σ ≠ η) :
    ∃ x : Fin m, Detected (threeWord σ τ η a b) {x} := by
  by_contra hno
  push Not at hno
  rcases hsep with hστ | hση
  · apply hστ
    apply perm_eq_of_all_singleton_sameBlock
    intro x
    by_contra hx
    apply hno x
    exact (detected_threeWord_iff ha hb hab {x}).mpr (fun h => hx h.1)
  · apply hση
    apply perm_eq_of_all_singleton_sameBlock
    intro x
    by_contra hx
    apply hno x
    exact (detected_threeWord_iff ha hb hab {x}).mpr (fun h => hx h.2)

/-- Every nondegenerate three-word vector has connected detected middle graph
throughout the source range.  At middle level zero all vertices are empty;
otherwise the detected singleton is a hub for the canonical hub theorem. -/
theorem middleConnected_threeWord_of_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hsep : σ ≠ τ ∨ σ ≠ η) :
    MiddleConnected (threeWord σ τ η a b) (m / 2) (min (d - 1) m) := by
  by_cases hq : m / 2 = 0
  · intro T V hT hV _hTdet _hVdet
    have hTzero : T = ∅ := Finset.card_eq_zero.mp (hT.trans hq)
    have hVzero : V = ∅ := Finset.card_eq_zero.mp (hV.trans hq)
    subst T
    subst V
    exact Relation.ReflTransGen.refl
  · have hqpos : 0 < m / 2 := Nat.pos_of_ne_zero hq
    obtain ⟨x, hx⟩ := exists_detected_singleton_threeWord ha hb hab hsep
    apply middleConnected_of_detected_subset {x} hx
    · simpa only [Finset.card_singleton] using (Nat.one_le_iff_ne_zero.mpr hq)
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_singleton_self x⟩
    · simpa only [Finset.card_singleton] using source_succ_half_le_min hd hm hsource

/-- The zero-total and middle-connectivity packet for the three-word family,
in the same form as the canonical two-word packet. -/
theorem zeroTotal_middleConnected_threeWord_of_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hsep : σ ≠ τ ∨ σ ≠ η) :
    (∑ ρ : Equiv.Perm (Fin m), threeWord σ τ η a b ρ) = 0 ∧
      MiddleConnected (threeWord σ τ η a b) (m / 2) (min (d - 1) m) :=
  ⟨sum_threeWord, middleConnected_threeWord_of_source hd hm hsource ha hb hab hsep⟩

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {σ τ η : Equiv.Perm (Fin m)} {a b : F}

/-- Direct matrix zero-locus closure for a nondegenerate three-word first
polynomial.  Its detected singleton satisfies `m+1 < 2d` in the source range,
so the canonical small-detected-set theorem applies immediately. -/
theorem exists_smul_of_zeroLocus_threeWord
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d (threeWord σ τ η a b) ⊆
      Zpd.PaperM2.ZPm F m d g)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hsep : σ ≠ τ ∨ σ ≠ η) :
    ∃ lam : F, g = lam • threeWord σ τ η a b := by
  obtain ⟨x, hx⟩ := exists_detected_singleton_threeWord ha hb hab hsep
  apply exists_smul_of_zeroLocus_of_detected_two_mul_bound _ _ hZ hx
  simp only [Finset.card_singleton]
  have hgoal : m + 1 < 2 * d := by omega
  exact hgoal

end Zpd.PaperM2.Integration


namespace Zpd.PaperM2.PartitionKernel

open scoped BigOperators

variable {m d : ℕ} {F : Type*} [Field F]

/-- The finite set of permutation words carrying a nonzero coefficient. -/
noncomputable def wordSupport (α : Equiv.Perm (Fin m) → F) :
    Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun σ => α σ ≠ 0)

/-- Membership in `wordSupport` is exactly nonvanishing of the coefficient. -/
lemma mem_wordSupport {α : Equiv.Perm (Fin m) → F}
    {σ : Equiv.Perm (Fin m)} : σ ∈ wordSupport α ↔ α σ ≠ 0 := by
  simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Restricting a coefficient sum to `wordSupport` does not change it. -/
lemma sum_wordSupport (α : Equiv.Perm (Fin m) → F) :
    (∑ σ ∈ wordSupport α, α σ) = ∑ σ, α σ := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ _hσuniv hσ
  simpa only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not] using hσ

/-- A nonzero coefficient function has nonempty finite word support. -/
lemma wordSupport_nonempty_of_ne_zero {α : Equiv.Perm (Fin m) → F}
    (hα : α ≠ 0) : (wordSupport α).Nonempty := by
  by_contra hn
  apply hα
  funext σ
  by_contra hσ
  have hmem : σ ∈ wordSupport α := mem_wordSupport.mpr hσ
  exact hn ⟨σ, hmem⟩

/-- Exact representation of a zero-total vector with three distinct support
words.  The common word is `σ`; the two cancelling-pair parameters are the
negatives of the coefficients at `τ` and `η`. -/
lemma eq_threeWord_of_sum_eq_zero_of_support_eq_three
    {α : Equiv.Perm (Fin m) → F} (hsum : (∑ σ, α σ) = 0)
    {σ τ η : Equiv.Perm (Fin m)}
    (hστ : σ ≠ τ) (hση : σ ≠ η) (hτη : τ ≠ η)
    (hsupport : wordSupport α = {σ, τ, η}) :
    α = threeWord σ τ η (-α τ) (-α η) := by
  have hσmem : σ ∈ wordSupport α := by
    rw [hsupport]
    exact Finset.mem_insert_self σ {τ, η}
  have hτmem : τ ∈ wordSupport α := by
    rw [hsupport]
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hηmem : η ∈ wordSupport α := by
    rw [hsupport]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hσ : α σ ≠ 0 := mem_wordSupport.mp hσmem
  have hτ : α τ ≠ 0 := mem_wordSupport.mp hτmem
  have hη : α η ≠ 0 := mem_wordSupport.mp hηmem
  have hσnot : σ ∉ ({τ, η} : Finset (Equiv.Perm (Fin m))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hστ, hση⟩
  have hsum3 : α σ + (α τ + α η) = 0 := by
    have hs := (sum_wordSupport α).trans hsum
    rwa [hsupport, Finset.sum_insert hσnot, Finset.sum_pair hτη] at hs
  have hcommon : -α τ + -α η = α σ := by
    linear_combination -hsum3
  funext ρ
  by_cases hρσ : ρ = σ
  · subst ρ
    simp only [threeWord, twoWord, singleWord, Pi.add_apply, hστ, hση,
      ↓reduceIte, add_zero]
    exact hcommon.symm
  · by_cases hρτ : ρ = τ
    · subst ρ
      simp only [threeWord, twoWord, singleWord, Pi.add_apply, hστ.symm, hτη,
        ↓reduceIte, zero_add, add_zero, neg_neg]
    · by_cases hρη : ρ = η
      · subst ρ
        simp only [threeWord, twoWord, singleWord, Pi.add_apply, hση.symm,
          hτη.symm, ↓reduceIte, zero_add, add_zero, neg_neg]
      · have hρsupport : ρ ∉ wordSupport α := by
          rw [hsupport]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hρσ, hρτ, hρη⟩
        have hρzero : α ρ = 0 := by
          by_contra hρ
          exact hρsupport (mem_wordSupport.mpr hρ)
        simp only [threeWord, twoWord, singleWord, Pi.add_apply, hρσ, hρτ, hρη,
          ↓reduceIte, add_zero, hρzero]

/-- A nonzero zero-total vector supported on at most three words has a detected
singleton.  Support size zero contradicts nonvanishing, size one contradicts
zero total, size two is the canonical two-word case, and size three uses the
exact `threeWord` representation. -/
lemma exists_detected_singleton_of_sum_eq_zero_of_support_card_le_three
    {α : Equiv.Perm (Fin m) → F} (hsum : (∑ σ, α σ) = 0)
    (hα : α ≠ 0) (hcard : (wordSupport α).card ≤ 3) :
    ∃ x : Fin m, Detected α {x} := by
  have hpos : 0 < (wordSupport α).card :=
    Finset.card_pos.mpr (wordSupport_nonempty_of_ne_zero hα)
  have hcases : (wordSupport α).card = 1 ∨ (wordSupport α).card = 2 ∨
      (wordSupport α).card = 3 := by omega
  rcases hcases with hcard1 | hcard2 | hcard3
  · obtain ⟨σ, hsupport⟩ := Finset.card_eq_one.mp hcard1
    have hσmem : σ ∈ wordSupport α := by rw [hsupport]; exact Finset.mem_singleton_self σ
    have hσ : α σ ≠ 0 := mem_wordSupport.mp hσmem
    have hs := (sum_wordSupport α).trans hsum
    rw [hsupport, Finset.sum_singleton] at hs
    exact (hσ hs).elim
  · obtain ⟨τ, η, hτη, hsupport⟩ := Finset.card_eq_two.mp hcard2
    have hτmem : τ ∈ wordSupport α := by
      rw [hsupport]
      exact Finset.mem_insert_self τ {η}
    have hηmem : η ∈ wordSupport α := by
      rw [hsupport]
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    have hτ : α τ ≠ 0 := mem_wordSupport.mp hτmem
    have hsum2 : α τ + α η = 0 := by
      have hs := (sum_wordSupport α).trans hsum
      rwa [hsupport, Finset.sum_pair hτη] at hs
    have hηval : α η = -α τ := by linear_combination hsum2
    have heq : α = twoWord τ η (α τ) := by
      funext ρ
      by_cases hρτ : ρ = τ
      · subst ρ
        simp only [twoWord, singleWord, Pi.add_apply, hτη, ↓reduceIte, add_zero]
      · by_cases hρη : ρ = η
        · subst ρ
          simp only [twoWord, singleWord, Pi.add_apply, hτη.symm, ↓reduceIte,
            zero_add, hηval]
        · have hρsupport : ρ ∉ wordSupport α := by
            rw [hsupport]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hρτ, hρη⟩
          have hρzero : α ρ = 0 := by
            by_contra hρ
            exact hρsupport (mem_wordSupport.mpr hρ)
          simp only [twoWord, singleWord, Pi.add_apply, hρτ, hρη, ↓reduceIte,
            add_zero, hρzero]
    rw [heq]
    exact exists_detected_singleton_twoWord hτ hτη
  · obtain ⟨σ, τ, η, hστ, hση, hτη, hsupport⟩ := Finset.card_eq_three.mp hcard3
    have hτmem : τ ∈ wordSupport α := by
      rw [hsupport]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have hηmem : η ∈ wordSupport α := by
      rw [hsupport]
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    have hτ : α τ ≠ 0 := mem_wordSupport.mp hτmem
    have hη : α η ≠ 0 := mem_wordSupport.mp hηmem
    have heq := eq_threeWord_of_sum_eq_zero_of_support_eq_three
      hsum hστ hση hτη hsupport
    rw [heq]
    apply exists_detected_singleton_threeWord (neg_ne_zero.mpr hτ)
      (neg_ne_zero.mpr hη) _ (Or.inl hστ)
    have hσmem : σ ∈ wordSupport α := by
      rw [hsupport]
      exact Finset.mem_insert_self σ {τ, η}
    have hσ : α σ ≠ 0 := mem_wordSupport.mp hσmem
    have hσnot : σ ∉ ({τ, η} : Finset (Equiv.Perm (Fin m))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hστ, hση⟩
    have hsum3 : α σ + (α τ + α η) = 0 := by
      have hs := (sum_wordSupport α).trans hsum
      rwa [hsupport, Finset.sum_insert hσnot, Finset.sum_pair hτη] at hs
    have hcommon : -α τ + -α η = α σ := by linear_combination -hsum3
    rw [hcommon]
    exact hσ

/-- Middle connectivity for every nonzero zero-total vector with at most three
nonzero coefficients, not merely for a vector already written as `threeWord`. -/
theorem middleConnected_of_sum_eq_zero_of_support_card_le_three
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {α : Equiv.Perm (Fin m) → F} (hsum : (∑ σ, α σ) = 0)
    (hα : α ≠ 0) (hcard : (wordSupport α).card ≤ 3) :
    MiddleConnected α (m / 2) (min (d - 1) m) := by
  by_cases hq : m / 2 = 0
  · intro T V hT hV _hTdet _hVdet
    have hTzero : T = ∅ := Finset.card_eq_zero.mp (hT.trans hq)
    have hVzero : V = ∅ := Finset.card_eq_zero.mp (hV.trans hq)
    subst T
    subst V
    exact Relation.ReflTransGen.refl
  · have hqpos : 0 < m / 2 := Nat.pos_of_ne_zero hq
    obtain ⟨x, hx⟩ :=
      exists_detected_singleton_of_sum_eq_zero_of_support_card_le_three hsum hα hcard
    apply middleConnected_of_detected_subset {x} hx
    · simpa only [Finset.card_singleton] using (Nat.one_le_iff_ne_zero.mpr hq)
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_singleton_self x⟩
    · simpa only [Finset.card_singleton] using source_succ_half_le_min hd hm hsource

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- Direct zero-locus proportionality when the first coefficient vector is
nonzero, zero-total, and supported on at most three permutation words. -/
theorem exists_smul_of_zeroLocus_of_support_card_le_three
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hsum : (∑ σ, f σ) = 0) (hf : f ≠ 0)
    (hcard : (wordSupport f).card ≤ 3) :
    ∃ lam : F, g = lam • f := by
  obtain ⟨x, hx⟩ :=
    exists_detected_singleton_of_sum_eq_zero_of_support_card_le_three hsum hf hcard
  apply exists_smul_of_zeroLocus_of_detected_two_mul_bound f g hZ hx
  simp only [Finset.card_singleton]
  have hgoal : m + 1 < 2 * d := by omega
  exact hgoal

end Zpd.PaperM2.Integration


namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- `IsolatesIn S U σ` says that no other word in the finite family `S` has
the same `U`-staircase block as `σ`.  Unlike the canonical global notion of
isolation, words outside `S` are ignored. -/
def IsolatesIn (S : Finset (Equiv.Perm (Fin m))) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ τ ∈ S, SameBlock U σ τ → τ = σ

/-- The words of `S` lying in the `U`-block of `σ`. -/
noncomputable def blockIn (S : Finset (Equiv.Perm (Fin m))) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  S.filter (fun τ => SameBlock U σ τ)

/-- Membership in a relative staircase block. -/
lemma mem_blockIn {S : Finset (Equiv.Perm (Fin m))} {U : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} :
    τ ∈ blockIn S U σ ↔ τ ∈ S ∧ SameBlock U σ τ := by
  simp only [blockIn, Finset.mem_filter]

/-- A relative block is contained in its ambient family. -/
lemma blockIn_subset (S : Finset (Equiv.Perm (Fin m))) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : blockIn S U σ ⊆ S := by
  intro τ hτ
  exact (mem_blockIn.mp hτ).1

/-- A word belonging to `S` also belongs to its own relative block. -/
lemma mem_blockIn_self {S : Finset (Equiv.Perm (Fin m))} {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hσ : σ ∈ S) : σ ∈ blockIn S U σ :=
  mem_blockIn.mpr ⟨hσ, sameBlock_refl U σ⟩

/-- Exponential isolation theorem.  Every nonempty family of fewer than `2^t`
permutation words contains a word isolated from the rest of the family by a
retained set of cardinality below `t`.

The induction on `t` uses a singleton label `x`.  If all singleton blocks agree
then all words are equal.  Otherwise choose a smallest nonempty `{x}`-fiber
`A`; another fiber is disjoint and at least as large, so `2*|A| ≤ |S|`.  The
inductive hypothesis isolates a word inside `A` using fewer than `t-1` labels,
and adding `x` isolates it in the original family. -/
theorem exists_isolatesIn_of_card_lt_two_pow (t : ℕ) :
    ∀ S : Finset (Equiv.Perm (Fin m)), S.Nonempty → S.card < 2 ^ t →
      ∃ U : Finset (Fin m), ∃ σ : Equiv.Perm (Fin m),
        U.card < t ∧ σ ∈ S ∧ IsolatesIn S U σ := by
  induction t with
  | zero =>
      intro S hS hcard
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      simp only [pow_zero] at hcard
      have hzero : S.card = 0 := Nat.lt_one_iff.mp hcard
      exact absurd hzero (Nat.ne_of_gt hpos)
  | succ t ih =>
      intro S hS hcard
      by_cases hall : ∀ σ ∈ S, ∀ τ ∈ S, ∀ x : Fin m, SameBlock {x} σ τ
      · obtain ⟨σ, hσ⟩ := hS
        refine ⟨∅, σ, Nat.zero_lt_succ t, hσ, ?_⟩
        intro τ hτ _hempty
        exact (perm_eq_of_all_singleton_sameBlock (hall σ hσ τ hτ)).symm
      · push Not at hall
        obtain ⟨σ₀, hσ₀, τ₀, hτ₀, x, hx⟩ := hall
        obtain ⟨σ, hσS, hmin⟩ := Finset.exists_min_image S
          (fun ρ => (blockIn S {x} ρ).card) hS
        let A := blockIn S {x} σ
        have hσA : σ ∈ A := mem_blockIn_self hσS
        have hA : A.Nonempty := ⟨σ, hσA⟩
        have houtside : ∃ τ ∈ S, τ ∉ A := by
          by_contra hn
          push Not at hn
          have hσblock : SameBlock {x} σ σ₀ := (mem_blockIn.mp (hn σ₀ hσ₀)).2
          have hτblock : SameBlock {x} σ τ₀ := (mem_blockIn.mp (hn τ₀ hτ₀)).2
          exact hx (sameBlock_trans (sameBlock_symm hσblock) hτblock)
        obtain ⟨τ, hτS, hτA⟩ := houtside
        let B := blockIn S {x} τ
        have hdisjoint : Disjoint A B := by
          apply Finset.disjoint_left.mpr
          intro ρ hρA hρB
          have hσρ : SameBlock {x} σ ρ := (mem_blockIn.mp hρA).2
          have hτρ : SameBlock {x} τ ρ := (mem_blockIn.mp hρB).2
          have hστ : SameBlock {x} σ τ :=
            sameBlock_trans hσρ (sameBlock_symm hτρ)
          exact hτA (mem_blockIn.mpr ⟨hτS, hστ⟩)
        have hAB : A.card ≤ B.card := hmin τ hτS
        have hsum : A.card + B.card ≤ S.card := by
          rw [← Finset.card_union_of_disjoint hdisjoint]
          exact Finset.card_le_card
            (Finset.union_subset (blockIn_subset S {x} σ) (blockIn_subset S {x} τ))
        have hAcard : A.card < 2 ^ t := by
          rw [pow_succ] at hcard
          have hle : 2 * A.card ≤ A.card + B.card := by
            calc 2 * A.card = A.card + A.card := Nat.two_mul A.card
              _ ≤ A.card + B.card := Nat.add_le_add_left hAB A.card
          have hlt : 2 * A.card < 2 * 2 ^ t := by
            calc 2 * A.card ≤ A.card + B.card := hle
              _ ≤ S.card := hsum
              _ < 2 ^ t * 2 := hcard
              _ = 2 * 2 ^ t := Nat.mul_comm _ _
          exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp hlt
        obtain ⟨U, ρ, hUcard, hρA, hρiso⟩ := ih A hA hAcard
        have hρS : ρ ∈ S := (mem_blockIn.mp hρA).1
        refine ⟨U ∪ {x}, ρ, ?_, hρS, ?_⟩
        · calc
            (U ∪ {x}).card ≤ U.card + ({x} : Finset (Fin m)).card :=
              Finset.card_union_le _ _
            _ = U.card + 1 := by rw [Finset.card_singleton]
            _ < t + 1 := Nat.add_lt_add_right hUcard 1
        · intro ξ hξS hξblock
          have hUx : SameBlock U ρ ξ :=
            sameBlock_of_subset Finset.subset_union_left hξblock
          have hxx : SameBlock {x} ρ ξ :=
            sameBlock_of_subset Finset.subset_union_right hξblock
          have hσρ : SameBlock {x} σ ρ := (mem_blockIn.mp hρA).2
          have hξA : ξ ∈ A :=
            mem_blockIn.mpr ⟨hξS, sameBlock_trans hσρ hxx⟩
          exact hρiso ξ hξA hUx

/-- If a nonzero coefficient vector has fewer than `2^t` nonzero coefficients,
some retained set of size below `t` is detected.  Isolating a support word
makes its whole staircase block sum equal to its nonzero coefficient. -/
theorem exists_detected_of_support_card_lt_two_pow
    {α : Equiv.Perm (Fin m) → F} (hα : α ≠ 0) (t : ℕ)
    (hcard : (wordSupport α).card < 2 ^ t) :
    ∃ U : Finset (Fin m), U.card < t ∧ Detected α U := by
  obtain ⟨U, σ, hUcard, hσS, hσiso⟩ := exists_isolatesIn_of_card_lt_two_pow t
    (wordSupport α) (wordSupport_nonempty_of_ne_zero hα) hcard
  refine ⟨U, hUcard, σ, ?_⟩
  have hsum : partSum α U σ = α σ := by
    unfold partSum
    apply Finset.sum_eq_single σ
    · intro τ hτ hτσ
      by_contra hατ
      have hτS : τ ∈ wordSupport α := mem_wordSupport.mpr hατ
      exact hτσ (hσiso τ hτS (Finset.mem_filter.mp hτ).2)
    · intro hσnot
      exact (hσnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ σ, sameBlock_refl U σ⟩)).elim
  rw [hsum]
  exact mem_wordSupport.mp hσS

/-- Contrapositive support lower bound: a nonzero vector annihilated by every
staircase marginal of size below `t` has at least `2^t` support words. -/
theorem two_pow_le_support_card_of_partSum_eq_zero
    {α : Equiv.Perm (Fin m) → F} (hα : α ≠ 0) (t : ℕ)
    (hk : ∀ U : Finset (Fin m), U.card < t →
      ∀ σ : Equiv.Perm (Fin m), partSum α U σ = 0) :
    2 ^ t ≤ (wordSupport α).card := by
  by_contra hn
  have hcard : (wordSupport α).card < 2 ^ t := Nat.lt_of_not_ge hn
  obtain ⟨U, hU, σ, hσ⟩ := exists_detected_of_support_card_lt_two_pow hα t hcard
  exact hσ (hk U hU σ)

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- Sparse-support zero-locus criterion.  If `m ≤ 2d` and the first vector has
fewer than `2^(2d-m)` nonzero coefficients, exponential isolation supplies a
detected `U` with `m+|U| < 2d`, and the canonical parity criterion closes the
source conclusion.  In the source range the exponent is at least four, so this
includes every nonzero first vector with at most fifteen support words. -/
theorem exists_smul_of_zeroLocus_of_support_card_lt_two_pow
    (hmd : m ≤ 2 * d) (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hf : f ≠ 0) (hcard : (wordSupport f).card < 2 ^ (2 * d - m)) :
    ∃ lam : F, g = lam • f := by
  obtain ⟨U, hUcard, hUdet⟩ :=
    exists_detected_of_support_card_lt_two_pow hf (2 * d - m) hcard
  apply exists_smul_of_zeroLocus_of_detected_two_mul_bound f g hZ hUdet
  have hgoal : m + U.card < 2 * d := by omega
  exact hgoal

/-- Uniform sparse form in the paper's source range: at most fifteen nonzero
coefficients suffice, independently of the coefficient total sum. -/
theorem exists_smul_of_zeroLocus_of_support_card_lt_sixteen
    (hsource : m < 2 * d - 3) (f g : Zpd.PaperM2.Pm F m)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (hf : f ≠ 0) (hcard : (wordSupport f).card < 16) :
    ∃ lam : F, g = lam • f := by
  apply exists_smul_of_zeroLocus_of_support_card_lt_two_pow (by omega) f g hZ hf
  have hexp : 4 ≤ 2 * d - m := by omega
  exact lt_of_lt_of_le hcard (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp)

end Zpd.PaperM2.Integration
