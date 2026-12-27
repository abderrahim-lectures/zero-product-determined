import Research.Zpd.PaperNullstellensatzM2OddGapGeneral
import Research.Zpd.PaperNullstellensatzM2EvenBoundaryEquivalence

/-!
# Complement detection at the balanced minimal stratum

The lexicographically minimal detecting block of a minimal detected set can be
chosen with every successor gap nonempty.  A nonempty successor gap after a
retained label supplies an outside label between any two later occurrences,
which proves that the complementary staircase block is a singleton.  At the
balanced level `|T| = q` in `Fin (2*q)`, gap counting also makes the original
block a singleton.  Consequently the same coefficient detects both `T` and
its complement, and their partition scalars agree.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ComplementBoundary

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

variable {m : ℕ} {F : Type*} [Field F]

/-- If every successor gap is nonempty, then the complement gap counter is
strictly increasing on retained labels in their word order. -/
lemma before_compl_lt_of_mem_of_mem_of_lt {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {j j' : Fin m} (hj : j ∈ T) (hj' : j' ∈ T)
    (hpos : (σ.symm j).val < (σ.symm j').val)
    (hsucc : ∀ i : Fin T.card, gapVector T σ i.succ ≠ 0) :
    before Tᶜ σ j < before Tᶜ σ j' := by
  -- The gap immediately after `j` is a legitimate successor gap.
  have hrank : before T σ j < T.card := before_lt_card_of_mem hj
  let i : Fin T.card := ⟨before T σ j, hrank⟩
  have hgap : 0 < gapCard T σ (before T σ j + 1) := by
    have hi := hsucc i
    have hival : i.succ.val = before T σ j + 1 := by
      dsimp only [i]
      rfl
    exact Nat.pos_of_ne_zero (by simpa only [gapVector, hival] using hi)
  -- Choose an outside label in that gap.
  obtain ⟨x, hxT, hxbefore⟩ :=
    (gapCard_pos_iff_exists T σ (before T σ j + 1)).mp hgap
  -- The chosen label occurs after `j` because its retained count is larger.
  have hjx : (σ.symm j).val < (σ.symm x).val := by
    have hiff := lt_iff_before_lt (U := T) (σ := σ) (y := j) (x := x) hj hxT
    apply hiff.mpr
    rw [hxbefore]
    exact Nat.lt_succ_self _
  -- It occurs before `j'`, since `j'` is a later retained label.
  have hxj' : (σ.symm x).val < (σ.symm j').val := by
    have hiff := lt_iff_before_le (U := T) (σ := σ) (y := x) (x := j') hxT hj'
    apply hiff.mpr
    have hjj' := before_lt_of_lt hj hj' hpos
    rw [hxbefore]
    exact hjj'
  -- This outside label strictly enlarges the complement filter.
  unfold before
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, Nat.lt_trans hu.2 hpos⟩
  · intro heq
    have hxmem : x ∈ Tᶜ.filter (fun u => (σ.symm u).val < (σ.symm j').val) := by
      simp only [Finset.mem_filter, Finset.mem_compl]
      exact ⟨hxT, hxj'⟩
    rw [← heq] at hxmem
    simp only [Finset.mem_filter] at hxmem
    exact (Nat.not_lt_of_ge (Nat.le_of_lt hjx)) hxmem.2

/-- Nonzero successor gaps make the complementary block a singleton. -/
lemma isolates_compl_of_gapVector_succ_ne_zero {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (hsucc : ∀ i : Fin T.card, gapVector T σ i.succ ≠ 0) :
    Isolates Tᶜ σ := by
  intro τ hτ
  symm
  apply sameBlock_eq_of_before_injective hτ
  intro j j' hj hj' heq
  -- Outside the complement means membership in the original retained set.
  have hjT : j ∈ T := by simpa only [Finset.mem_compl, not_not] using hj
  have hj'T : j' ∈ T := by simpa only [Finset.mem_compl, not_not] using hj'
  rcases lt_trichotomy (σ.symm j).val (σ.symm j').val with hlt | heqpos | hgt
  · have hbefore := before_compl_lt_of_mem_of_mem_of_lt hjT hj'T hlt hsucc
    exact (Nat.ne_of_lt hbefore heq).elim
  · exact σ.symm.injective (Fin.ext heqpos)
  · have hbefore := before_compl_lt_of_mem_of_mem_of_lt hj'T hjT hgt hsucc
    exact (Nat.ne_of_gt hbefore heq).elim

/-- If every gap contains at most one outside label, the original block is a
singleton as well. -/
lemma isolates_of_gapVector_le_one {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (hgap : ∀ j : Fin (T.card + 1), gapVector T σ j ≤ 1) :
    Isolates T σ := by
  intro τ hτ
  symm
  apply sameBlock_eq_of_before_injective hτ
  intro j j' hj hj' heq
  -- Two distinct labels in one gap would give that gap cardinality at least 2.
  let k : Fin (T.card + 1) :=
    ⟨before T σ j, Nat.lt_succ_of_le (before_le_card T σ j)⟩
  have hk : gapCard T σ (before T σ j) ≤ 1 := by
    have hk' := hgap k
    simpa only [gapVector, k] using hk'
  unfold gapCard at hk
  have hle := Finset.card_le_one.mp hk
  apply hle j
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj, trivial⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj', heq.symm⟩

/-- A minimal detected set has a detecting block with all successor gaps
nonzero and with the general odd-gap mass bound.  This is the stronger form of
the lexicographic argument in `OddGapGeneral`. -/
theorem exists_detectingBlock_succ_ne_zero {α : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    ∃ σ : Equiv.Perm (Fin m), partSum α T σ ≠ 0 ∧
      (∀ i : Fin T.card, gapVector T σ i.succ ≠ 0) ∧
      2 * T.card ≤ (m - T.card) + oddGapCount T σ := by
  -- Select a detecting block with lexicographically least gap vector.
  let S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun σ => partSum α T σ ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hdet
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  obtain ⟨σ, hσS, hleast⟩ := Finset.exists_min_image S
    (fun σ => toLex (gapVector T σ)) hS
  have hσdet : partSum α T σ ≠ 0 := (Finset.mem_filter.mp hσS).2
  -- Minimal detection excludes adjacent empty gaps around each retained label.
  have hvalid : ∀ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∨ gapVector T σ i.succ ≠ 0 := by
    intro i
    obtain ⟨a, harank⟩ := retRank_surjective T σ i
    have ha : a.val ∈ T := a.property
    have hbefore : before T σ a.val = i.val := congrArg Fin.val harank
    have hg := minimal_detected_gap_obstruction hmin hσdet a.val ha
    simpa only [gapVector, Fin.val_castSucc, Fin.val_succ, hbefore] using hg
  -- A positive-to-empty successor gap would contradict lexicographic leastness.
  have hnoPosEmpty : ¬ ∃ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∧ gapVector T σ i.succ = 0 := by
    rintro ⟨i, hipos, hizero⟩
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
      have hle := hleast τ hτS
      rcases sameBlock_or_gapVector_lex_lt_of_erase_of_pos_empty
        ha hτcoarse hempty with hsame | hlt
      · exact hnotfine hsame
      · exact (not_lt_of_ge hle) hlt
    have hzero : partSum α (T.erase a.val) σ = 0 := by
      by_contra hne
      exact hmin a.val ha ⟨σ, hne⟩
    rw [hzero] at hcoarseEq
    exact hσdet hcoarseEq.symm
  -- Nonzero successor gaps follow inductively from the two local exclusions.
  have hsuccNat : ∀ k : ℕ, (hk : k < T.card) →
      gapVector T σ ⟨k + 1, Nat.succ_lt_succ hk⟩ ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
        let i : Fin T.card := ⟨0, hk⟩
        have hz := hvalid i
        have hn := hnoPosEmpty
        push Not at hn
        by_cases h0 : gapVector T σ i.castSucc = 0
        · rcases hz with hbad | hgood
          · exact (hbad h0).elim
          · exact hgood
        · exact hn i h0
    | succ k ih =>
        have hprev := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
        let i : Fin T.card := ⟨k + 1, hk⟩
        have hn := hnoPosEmpty
        push Not at hn
        exact hn i hprev
  have hsucc : ∀ i : Fin T.card, gapVector T σ i.succ ≠ 0 := by
    intro i
    have h := hsuccNat i.val i.isLt
    have hidx : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (T.card + 1)) = i.succ := by
      apply Fin.ext
      rfl
    rwa [hidx] at h
  have hmass := two_mul_card_le_outside_add_oddGapCount_or_exists_pos_empty hvalid
  exact ⟨σ, hσdet, hsucc, hmass.resolve_right hnoPosEmpty⟩

/-- Staircase-equivalent words have the same gap vector. -/
lemma gapVector_congr_of_sameBlock {T : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock T σ τ) : gapVector T σ = gapVector T τ := by
  funext j
  unfold gapVector gapCard
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hbefore⟩
    exact ⟨hx, by rwa [← h.2 x hx]⟩
  · rintro ⟨hx, hbefore⟩
    exact ⟨hx, by rwa [h.2 x hx]⟩

/-- Every coefficient in a detecting block with nonzero successor gaps vanishes
when the complementary partition is undetected. -/
lemma apply_eq_zero_of_not_detected_compl_of_sameBlock
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (hblock : SameBlock T σ τ)
    (hsucc : ∀ i : Fin T.card, gapVector T σ i.succ ≠ 0)
    (hcomp : ¬ Detected α Tᶜ) : α τ = 0 := by
  have hsuccτ : ∀ i : Fin T.card, gapVector T τ i.succ ≠ 0 := by
    intro i
    have hi := hsucc i
    rw [gapVector_congr_of_sameBlock hblock] at hi
    exact hi
  have hisol : Isolates Tᶜ τ := isolates_compl_of_gapVector_succ_ne_zero hsuccτ
  have hzero : partSum α Tᶜ τ = 0 := by
    by_contra hne
    exact hcomp ⟨τ, hne⟩
  rw [partSum_of_singleton α hisol] at hzero
  exact hzero

/-- **Minimal-detected complement theorem.**  Every inclusion-minimal detected
set has detected complement, over every field and in every word length. -/
theorem detected_compl_of_minimalDetected {α : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) : Detected α Tᶜ := by
  obtain ⟨σ, hσdet, hsucc, _hmass⟩ := exists_detectingBlock_succ_ne_zero hdet hmin
  by_contra hcomp
  apply hσdet
  unfold partSum
  apply Finset.sum_eq_zero
  intro τ hτ
  have hblock : SameBlock T σ τ := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hτ
  exact apply_eq_zero_of_not_detected_compl_of_sameBlock hblock hsucc hcomp

/-- A scalar equation on the complementary partition sums to the same scalar
equation on every block having nonzero successor gaps. -/
lemma partSum_eq_compl_scalar_of_succ {α β : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)} {lamC : F}
    (hsucc : ∀ i : Fin T.card, gapVector T σ i.succ ≠ 0)
    (hC : ∀ τ, partSum β Tᶜ τ = lamC * partSum α Tᶜ τ) :
    partSum β T σ = lamC * partSum α T σ := by
  unfold partSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  have hblock : SameBlock T σ τ := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hτ
  have hsuccτ : ∀ i : Fin T.card, gapVector T τ i.succ ≠ 0 := by
    intro i
    have hi := hsucc i
    rw [gapVector_congr_of_sameBlock hblock] at hi
    exact hi
  have hisol : Isolates Tᶜ τ := isolates_compl_of_gapVector_succ_ne_zero hsuccτ
  have hscalar := hC τ
  rw [partSum_of_singleton β hisol, partSum_of_singleton α hisol] at hscalar
  exact hscalar

/-- The local partition scalar of an inclusion-minimal detected set agrees with
the scalar on its complement whenever both scalar equations are available. -/
theorem scalar_eq_compl_of_minimalDetected {α β : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) {lamT lamC : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hC : ∀ σ, partSum β Tᶜ σ = lamC * partSum α Tᶜ σ) : lamT = lamC := by
  obtain ⟨σ, hσdet, hsucc, _hmass⟩ := exists_detectingBlock_succ_ne_zero hdet hmin
  have hsum := partSum_eq_compl_scalar_of_succ hsucc hC
  have hscalar := hT σ
  rw [hsum] at hscalar
  exact mul_right_cancel₀ hσdet hscalar.symm

/-- At the balanced level, an inclusion-minimal detected set and its complement
are both detected by the same isolated word. -/
theorem exists_isolates_compl_of_minimalDetected_balanced {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) :
    ∃ σ : Equiv.Perm (Fin (2 * q)), Isolates T σ ∧ Isolates Tᶜ σ ∧
      partSum α T σ ≠ 0 ∧ partSum α Tᶜ σ ≠ 0 := by
  obtain ⟨σ, hσdet, hsucc, hmass⟩ := exists_detectingBlock_succ_ne_zero hdet hmin
  -- The successor gaps supply `T.card` positive counts in a total of `T.card` labels.
  have hsum := sum_gapVector T σ
  have hsplit := Fin.sum_univ_succ (fun j : Fin (T.card + 1) => gapVector T σ j)
  have hlower : (∑ _i : Fin T.card, 1) ≤
      ∑ i : Fin T.card, gapVector T σ i.succ := by
    apply Finset.sum_le_sum
    intro i _hi
    exact Nat.one_le_iff_ne_zero.mpr (hsucc i)
  have hconst : (∑ _i : Fin T.card, 1) = T.card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_id]
  rw [hconst] at hlower
  have hgapZero : gapVector T σ 0 = 0 := by
    exact by omega
  have hsumSucc : (∑ i : Fin T.card, gapVector T σ i.succ) = T.card := by
    exact by omega
  have hgapOneSucc : ∀ i : Fin T.card, gapVector T σ i.succ = 1 := by
    have heq : (∑ i : Fin T.card, gapVector T σ i.succ) =
        ∑ _i : Fin T.card, 1 := by rw [hsumSucc, hconst]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin T.card)),
        1 ≤ gapVector T σ i.succ := by
      intro i _hi
      exact Nat.one_le_iff_ne_zero.mpr (hsucc i)
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm
    intro i
    exact (hall i (Finset.mem_univ i)).symm
  have hgapOne : ∀ j : Fin (T.card + 1), gapVector T σ j ≤ 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
        rw [hgapZero]
        exact Nat.zero_le 1
    | succ i ih => exact Nat.le_of_eq (hgapOneSucc i)
  have hTisol : Isolates T σ := isolates_of_gapVector_le_one hgapOne
  have hCisol : Isolates Tᶜ σ := isolates_compl_of_gapVector_succ_ne_zero hsucc
  have hα : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hσdet
    exact hσdet
  have hCdet : partSum α Tᶜ σ ≠ 0 := by
    rw [partSum_of_singleton α hCisol]
    exact hα
  exact ⟨σ, hTisol, hCisol, hσdet, hCdet⟩

/-- Detection of an inclusion-minimal balanced set implies detection of its
complement. -/
theorem detected_compl_of_minimalDetected_balanced {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) : Detected α Tᶜ := by
  obtain ⟨σ, _hTisol, _hCisol, _hTdet, hCdet⟩ :=
    exists_isolates_compl_of_minimalDetected_balanced hTcard hdet hmin
  exact ⟨σ, hCdet⟩

/-- Complementary balanced minimal detected sets carry the same local scalar
under `PartitionProp`. -/
theorem scalar_eq_compl_of_minimalDetected_balanced {q : ℕ}
    {α β : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a)) {lamT lamC : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hC : ∀ σ, partSum β Tᶜ σ = lamC * partSum α Tᶜ σ) : lamT = lamC := by
  obtain ⟨σ, hTisol, hCisol, hTne, hCne⟩ :=
    exists_isolates_compl_of_minimalDetected_balanced hTcard hdet hmin
  have hTeq := hT σ
  have hCeq := hC σ
  rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at hTeq
  rw [partSum_of_singleton β hCisol, partSum_of_singleton α hCisol] at hCeq
  have hα : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTne
    exact hTne
  have hmul : lamT * α σ = lamC * α σ := by rw [← hTeq, ← hCeq]
  exact mul_right_cancel₀ hα hmul

/-- Immediate-erasure non-detection follows from the canonical inclusion-minimal
predicate. -/
lemma not_detected_erase_of_minimalDetected {α : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hmin : MinimalDetected α T) :
    ∀ a ∈ T, ¬ Detected α (T.erase a) := by
  intro a ha
  apply hmin.2
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.erase_subset a T, ?_⟩
  intro heq
  have hmem : a ∈ T.erase a := by rw [heq]; exact ha
  exact Finset.notMem_erase a T hmem

/-- Complement detection stated with the canonical `MinimalDetected` predicate. -/
theorem detected_compl_of_MinimalDetected {α : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (hmin : MinimalDetected α T) : Detected α Tᶜ := by
  exact detected_compl_of_minimalDetected hmin.1
    (not_detected_erase_of_minimalDetected hmin)

/-- At the even boundary, every inclusion-minimal detected set of size at most
`q` has a detected middle set disjoint from it. -/
theorem exists_detected_middle_disjoint_of_MinimalDetected {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hTcard : T.card ≤ q) (hmin : MinimalDetected α T) :
    ∃ V : Finset (Fin (2 * q)), V.card = q ∧ Detected α V ∧ Disjoint T V := by
  have hCdet : Detected α Tᶜ := detected_compl_of_MinimalDetected hmin
  have hqC : q ≤ Tᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact by omega
  obtain ⟨V, hVC, hVcard, hVdet⟩ := exists_detected_q_subset_even hCdet hqC
  refine ⟨V, hVcard, hVdet, ?_⟩
  rw [Finset.disjoint_left]
  intro a haT haV
  have haC := hVC haV
  exact (Finset.mem_compl.mp haC) haT

end Zpd.PaperM2.ComplementBoundary
