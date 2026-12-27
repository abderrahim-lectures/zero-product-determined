import Research.Zpd.PaperNullstellensatzM2NearTopOddGap

/-!
# A cardinality-free odd-gap bound for minimal detected sets

The near-top module uses the hypothesis `m ≤ 2 * |T| + 2` only at the final
arithmetic step.  The lexicographic argument itself is unconditional.  This
file records the resulting stronger inequality: some detecting block satisfies
`2 * |T| ≤ (m - |T|) + oddGapCount`.  No connectivity or source-theorem
conclusion is assumed here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- Without any near-top hypothesis, a gap vector with no adjacent empty gaps
either has the stated odd-gap mass bound or has a positive-to-empty adjacent
pair.  The latter is exactly the configuration excluded by lexicographic
minimality in the main theorem below. -/
lemma two_mul_card_le_outside_add_oddGapCount_or_exists_pos_empty
    {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hvalid : ∀ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∨ gapVector T σ i.succ ≠ 0) :
    2 * T.card ≤ (m - T.card) + oddGapCount T σ ∨
      ∃ i : Fin T.card,
        gapVector T σ i.castSucc ≠ 0 ∧ gapVector T σ i.succ = 0 := by
  -- The positive-to-empty alternative is immediate; otherwise all gaps after
  -- the first are positive by induction using `hvalid`.
  by_cases hex : ∃ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∧ gapVector T σ i.succ = 0
  · exact Or.inr hex
  · left
    push Not at hex
    have hsucc : ∀ k : ℕ, (hk : k < T.card) →
        gapVector T σ ⟨k + 1, Nat.succ_lt_succ hk⟩ ≠ 0 := by
      intro k hk
      induction k with
      | zero =>
          have ht : 0 < T.card := hk
          let i : Fin T.card := ⟨0, ht⟩
          have hv := hvalid i
          have hn := hex i
          by_cases h0 : gapVector T σ i.castSucc = 0
          · rcases hv with h1 | h1
            · exact (h1 h0).elim
            · exact h1
          · exact hn h0
      | succ k ih =>
          have hprev := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
          let i : Fin T.card := ⟨k + 1, hk⟩
          have hn := hex i
          exact hn hprev
    -- Each positive gap `g` satisfies `2 ≤ g + g % 2`.  Summing this over
    -- gaps `1, …, |T|` gives the mass inequality before rewriting the totals.
    have hsum : (∑ _i : Fin T.card, 2) ≤
        ∑ i : Fin T.card,
          (gapVector T σ i.succ + gapVector T σ i.succ % 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos := hsucc i.val i.isLt
      have hmod := Nat.mod_two_eq_zero_or_one (gapVector T σ i.succ)
      change gapVector T σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ 0 at hpos
      have hpos' : gapVector T σ i.succ ≠ 0 := by
        have hidx : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (T.card + 1)) =
            i.succ := by
          apply Fin.ext
          rfl
        rwa [hidx] at hpos
      rcases hmod with hmod | hmod
      · have htwo : 2 ≤ gapVector T σ i.succ + gapVector T σ i.succ % 2 := by omega
        exact htwo
      · have htwo : 2 ≤ gapVector T σ i.succ + gapVector T σ i.succ % 2 := by omega
        exact htwo
    have hsplit : (∑ i : Fin T.card,
          (gapVector T σ i.succ + gapVector T σ i.succ % 2)) =
        (∑ i : Fin T.card, gapVector T σ i.succ) +
          ∑ i : Fin T.card, gapVector T σ i.succ % 2 := by
      exact Finset.sum_add_distrib
    rw [hsplit] at hsum
    have hgapTotal := sum_gapVector T σ
    rw [Fin.sum_univ_succ] at hgapTotal
    have hoddTotal : oddGapCount T σ = gapVector T σ 0 % 2 +
        ∑ i : Fin T.card, gapVector T σ i.succ % 2 := by
      unfold oddGapCount
      exact Fin.sum_univ_succ _
    have hleft : (∑ _i : Fin T.card, 2) = 2 * T.card := by
      have h := Finset.sum_const_nat (s := (Finset.univ : Finset (Fin T.card)))
        (m := 2) (f := fun _ => 2) (fun _ _ => rfl)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h.trans (Nat.mul_comm _ _)
    rw [hleft] at hsum
    have hcardTm : T.card ≤ m := by
      have hcard := Finset.card_le_card (Finset.subset_univ T)
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    have hmod0 : gapVector T σ 0 % 2 ≤ gapVector T σ 0 :=
      Nat.mod_le _ _
    -- The first gap contributes at least its residue to the total outside
    -- count, so the displayed inequality follows by linear arithmetic.
    have hfinal : 2 * T.card ≤ (m - T.card) + oddGapCount T σ := by omega
    exact hfinal

/-- **General odd-gap obstruction.**  Every minimal detected set has a
detecting block whose odd-gap count satisfies the unconditional mass inequality
`2 * |T| ≤ (m - |T|) + oddGapCount`.  The P115 near-top bound is the special
case `m ≤ 2 * |T| + 2`; no such hypothesis is needed for this inequality. -/
theorem exists_partSum_ne_zero_two_mul_card_le_outside_add_oddGapCount
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    ∃ σ : Equiv.Perm (Fin m), partSum α T σ ≠ 0 ∧
      2 * T.card ≤ (m - T.card) + oddGapCount T σ := by
  -- Choose a detecting block with lexicographically least gap vector.
  let S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun σ => partSum α T σ ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hdet
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  obtain ⟨σ, hσS, hmax⟩ := Finset.exists_min_image S
    (fun σ => toLex (gapVector T σ)) hS
  have hσdet : partSum α T σ ≠ 0 := (Finset.mem_filter.mp hσS).2
  -- Minimal detection excludes two adjacent empty gaps around every retained
  -- label, which is precisely the hypothesis of the counting lemma.
  have hvalid : ∀ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∨ gapVector T σ i.succ ≠ 0 := by
    intro i
    obtain ⟨a, harank⟩ := retRank_surjective T σ i
    have ha : a.val ∈ T := a.property
    have hbefore : before T σ a.val = i.val := congrArg Fin.val harank
    have hg := minimal_detected_gap_obstruction hmin hσdet a.val ha
    simpa only [gapVector, Fin.val_castSucc, Fin.val_succ, hbefore] using hg
  rcases two_mul_card_le_outside_add_oddGapCount_or_exists_pos_empty hvalid with
    hgood | hex
  · exact ⟨σ, hσdet, hgood⟩
  · -- A positive-to-empty pair would make every other fine block in the same
    -- coarse block either identical or lexicographically smaller.  Minimality
    -- forces all those other block sums to vanish, so the coarse sum equals
    -- the nonzero fine sum, contradicting non-detection after erasure.
    obtain ⟨i, hipos, hizero⟩ := hex
    obtain ⟨a, harank⟩ := retRank_surjective T σ i
    have ha : a.val ∈ T := a.property
    have hbefore : before T σ a.val = i.val := congrArg Fin.val harank
    have hempty : gapCard T σ (before T σ a.val + 1) = 0 := by
      simpa only [gapVector, Fin.val_castSucc, Fin.val_succ, hbefore] using hizero
    have hcoarseEq : partSum α (T.erase a.val) σ = partSum α T σ := by
      apply partSum_erase_eq_of_other_fine_blocks_eq_zero ha
      intro τ hτcoarse hnotfine
      by_contra hτne
      have hτS : τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτne⟩
      have hle := hmax τ hτS
      rcases sameBlock_or_gapVector_lex_lt_of_erase_of_pos_empty
        ha hτcoarse hempty with hsame | hlt
      · exact hnotfine hsame
      · exact (not_lt_of_ge hle) hlt
    have hzero : partSum α (T.erase a.val) σ = 0 := by
      by_contra hne
      exact hmin a.val ha ⟨σ, hne⟩
    rw [hzero] at hcoarseEq
    exact (hσdet hcoarseEq.symm).elim

/-- Addition-free form of the general bound, convenient at the even boundary:
`3 * |T| ≤ m + oddGapCount` for some detecting block. -/
theorem exists_partSum_ne_zero_three_mul_card_le_add_oddGapCount
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    ∃ σ : Equiv.Perm (Fin m), partSum α T σ ≠ 0 ∧
      3 * T.card ≤ m + oddGapCount T σ := by
  obtain ⟨σ, hσdet, hbound⟩ :=
    exists_partSum_ne_zero_two_mul_card_le_outside_add_oddGapCount hdet hmin
  refine ⟨σ, hσdet, ?_⟩
  have hcardTm : T.card ≤ m := by
    have hcard := Finset.card_le_card (Finset.subset_univ T)
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have hfinal : 3 * T.card ≤ m + oddGapCount T σ := by omega
  exact hfinal

/-- The P115 near-top numerical bound follows from the unconditional mass
inequality.  This corollary isolates exactly where the old hypothesis
`m ≤ 2 * |T| + 2` enters; the lexicographic argument itself needs no such
hypothesis. -/
theorem exists_partSum_ne_zero_oddGapCount_ge_of_general
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a))
    (hm : m ≤ 2 * T.card + 2) :
    ∃ σ : Equiv.Perm (Fin m), partSum α T σ ≠ 0 ∧
      T.card - 2 ≤ oddGapCount T σ := by
  obtain ⟨σ, hσdet, hbound⟩ :=
    exists_partSum_ne_zero_three_mul_card_le_add_oddGapCount hdet hmin
  refine ⟨σ, hσdet, ?_⟩
  have hfinal : T.card - 2 ≤ oddGapCount T σ := by omega
  exact hfinal

/-- Even-boundary form of the general odd-gap mass bound.  At `m = 2 * q` it
reads `3 * |T| ≤ 2 * q + oddGapCount`; in particular it applies below the
near-top stratum, although it does not by itself assert middle connectivity. -/
theorem exists_partSum_ne_zero_three_mul_card_le_even
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    ∃ σ : Equiv.Perm (Fin (2 * q)), partSum α T σ ≠ 0 ∧
      3 * T.card ≤ 2 * q + oddGapCount T σ := by
  exact exists_partSum_ne_zero_three_mul_card_le_add_oddGapCount hdet hmin

end Zpd.PaperM2.PartitionKernel
