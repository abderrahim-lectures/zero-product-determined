import Research.Zpd.PaperNullstellensatzM2PartitionGap
import Research.Zpd.PaperNullstellensatzM2StaircaseErase

/-!
# Odd gaps in detecting blocks near the top detected level

This module strengthens `minimal_detected_gap_obstruction` when the number
of outside labels is at most `|T| + 2`.  Some detecting `T`-block then has
at least `|T| - 2` odd gaps.  The proof uses a lexicographically minimal gap
vector and the exact description of an erased staircase block.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- The gap-count vector of a `T`-skeleton, indexed by its `|T| + 1` gaps. -/
noncomputable def gapVector (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Fin (T.card + 1) → ℕ := fun j => gapCard T σ j.val

/-- The number of odd gap counts, represented as a sum of residues modulo two. -/
noncomputable def oddGapCount (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ j : Fin (T.card + 1), gapVector T σ j % 2

/-- If every other fine block in an erased coarse block has zero mass, then
the coarse mass is the mass of the distinguished fine block. -/
lemma partSum_erase_eq_of_other_fine_blocks_eq_zero
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {a : Fin m} (_ha : a ∈ T)
    (hzero : ∀ τ : Equiv.Perm (Fin m), SameBlock (T.erase a) σ τ →
      ¬ SameBlock T σ τ → partSum α T τ = 0) :
    partSum α (T.erase a) σ = partSum α T σ := by
  let S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun τ => SameBlock (T.erase a) σ τ)
  let g : Equiv.Perm (Fin m) → (Fin m → ℕ) := fun τ j => before T τ j
  let K : Finset (Fin m → ℕ) := S.image g
  have hgK : ∀ τ ∈ S, g τ ∈ K := fun τ hτ => Finset.mem_image_of_mem g hτ
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := K) (g := g)
    (f := α) hgK
  have hSsum : S.sum α = partSum α (T.erase a) σ := by
    unfold S partSum
    rfl
  have hterm : ∀ y ∈ K, (S.filter (fun τ => g τ = y)).sum α =
      if y = g σ then partSum α T σ else 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨τ, hτS, rfl⟩
    have hτcoarse : SameBlock (T.erase a) σ τ :=
      (Finset.mem_filter.mp hτS).2
    have hfil : S.filter (fun ρ => g ρ = g τ) =
        Finset.univ.filter (fun ρ => SameBlock T τ ρ) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hρ
        have hkey : (fun j => before T ρ j) = (fun j => before T τ j) := hρ.2
        exact (sameBlock_iff_blockKey.mpr hkey.symm)
      · intro hρ
        refine ⟨?_, ?_⟩
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ ρ, sameBlock_trans hτcoarse
            (sameBlock_of_subset (Finset.erase_subset a T) hρ)⟩
        · exact (sameBlock_iff_blockKey.mp hρ).symm
    have hsum : (S.filter (fun ρ => g ρ = g τ)).sum α = partSum α T τ := by
      rw [hfil]
      unfold partSum
      rfl
    rw [hsum]
    by_cases hsame : SameBlock T σ τ
    · have hkey : g τ = g σ := by
        funext j
        exact (congrFun (sameBlock_iff_blockKey.mp hsame) j).symm
      rw [if_pos hkey, partSum_congr α hsame]
    · rw [if_neg]
      · exact hzero τ hτcoarse hsame
      · intro hkey
        apply hsame
        apply sameBlock_iff_blockKey.mpr
        exact congrArg (fun k => k) hkey.symm
  rw [← hSsum, ← hfiber]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq']
  have hσS : σ ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ σ, sameBlock_refl _ _⟩
  rw [if_pos (Finset.mem_image_of_mem g hσS)]

/-- Erasing `a` leaves a positive-to-empty adjacent gap pair in a special
position.  Any other fine block in the same coarse block either is identical
to the original fine block or has a strictly smaller lexicographic gap
vector. -/
lemma sameBlock_or_gapVector_lex_lt_of_erase_of_pos_empty
    {T : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)} {a : Fin m}
    (ha : a ∈ T) (hcoarse : SameBlock (T.erase a) σ τ)
    (hempty : gapCard T σ (before T σ a + 1) = 0) :
    SameBlock T σ τ ∨
      toLex (gapVector T τ) < toLex (gapVector T σ) := by
  have hkeys := (sameBlock_erase_iff_retKey_collapsedGapKey ha).mp hcoarse
  have hrank : before T σ a = before T τ a := by
    exact congrFun hkeys.1 ⟨a, ha⟩
  have hclass : ∀ x : Fin m, x ∉ T →
      before T σ x = before T τ x ∨
        (before T σ x = before T σ a ∧ before T τ x = before T σ a + 1) := by
    intro x hx
    have hx' : x ∉ T.erase a := fun h => hx (Finset.mem_of_mem_erase h)
    have hb := hcoarse.2 x hx'
    rw [before_erase_eq (σ := σ) ha x, before_erase_eq (σ := τ) ha x] at hb
    rw [← hrank] at hb
    have hσnone : before T σ x ≠ before T σ a + 1 := by
      exact (gapCard_eq_zero_iff T σ (before T σ a + 1)).mp hempty x hx
    by_cases hσle : before T σ x ≤ before T σ a
    · have hσgt : ¬ before T σ a < before T σ x := Nat.not_lt.mpr hσle
      rw [if_neg hσgt] at hb
      by_cases hτle : before T τ x ≤ before T σ a
      · have hτgt : ¬ before T σ a < before T τ x := Nat.not_lt.mpr hτle
        rw [if_neg hτgt] at hb
        exact Or.inl hb
      · have hτgt : before T σ a < before T τ x := Nat.lt_of_not_ge hτle
        rw [if_pos hτgt] at hb
        refine Or.inr ⟨?_, ?_⟩
        · exact by omega
        · exact by omega
    · have hσgt : before T σ a < before T σ x := Nat.lt_of_not_ge hσle
      rw [if_pos hσgt] at hb
      have hσhigh : before T σ a + 1 < before T σ x := by omega
      by_cases hτle : before T τ x ≤ before T σ a
      · have hτgt : ¬ before T σ a < before T τ x := Nat.not_lt.mpr hτle
        rw [if_neg hτgt] at hb
        exfalso
        exact by omega
      · have hτgt : before T σ a < before T τ x := Nat.lt_of_not_ge hτle
        rw [if_pos hτgt] at hb
        exact Or.inl (by omega)
  by_cases hall : ∀ x : Fin m, x ∉ T → before T σ x = before T τ x
  · left
    apply (sameBlock_iff_retKey_gapKeyFin).mpr
    refine ⟨hkeys.1, ?_⟩
    funext x
    apply Fin.ext
    exact hall x.val x.property
  · right
    push_neg at hall
    obtain ⟨x, hxT, hxne⟩ := hall
    have hxmove := (hclass x hxT).resolve_left hxne
    have habound : before T σ a ≤ T.card := by
      unfold before
      exact Finset.card_le_card (Finset.filter_subset _ _)
    let i : Fin (T.card + 1) := ⟨before T σ a, Nat.lt_succ_of_le habound⟩
    have hbefore : ∀ j : Fin (T.card + 1), j < i → gapVector T τ j = gapVector T σ j := by
      intro j hj
      unfold gapVector gapCard
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyT, hybefore⟩
        refine ⟨hyT, ?_⟩
        have hc := hclass y hyT
        have hyj : before T τ y = j.val := hybefore
        have hjle : j.val < before T σ a := hj
        have hσbefore : before T σ y = j.val := by
          rcases hc with heq | hmove
          · exact heq.trans hyj
          · have := hmove.2
            exact by omega
        rw [hσbefore]
      · rintro ⟨hyT, hybefore⟩
        refine ⟨hyT, ?_⟩
        have hc := hclass y hyT
        have hjle : j.val < before T σ a := hj
        have hτbefore : before T τ y = j.val := by
          rcases hc with heq | hmove
          · exact heq.symm.trans hybefore
          · have := hmove.2
            exact by omega
        rw [hτbefore]
    have hsubset : (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T τ y = before T σ a)) ⊆
        (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T σ y = before T σ a)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨hy.1, ?_⟩
      rcases hclass y hy.1 with heq | hmove
      · rw [heq]
        exact hy.2
      · exact by omega
    have hxleft : x ∈ Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T σ y = before T σ a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxT, hxmove.1⟩
    have hxright : x ∉ Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T τ y = before T σ a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      have := h.2
      exact by omega
    have hstrict : (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T τ y = before T σ a)) ⊂
        (Finset.univ.filter (fun y : Fin m =>
        y ∉ T ∧ before T σ y = before T σ a)) :=
      Finset.ssubset_iff_of_subset hsubset |>.mpr ⟨x, hxleft, hxright⟩
    have hcardlt : gapVector T τ i < gapVector T σ i := by
      unfold gapVector gapCard
      exact Finset.card_lt_card hstrict
    show Pi.Lex (· < ·) (· < ·) (gapVector T τ) (gapVector T σ)
    exact ⟨i, hbefore, hcardlt⟩


/-- The gap counts sum to the number of labels outside `T`. -/
lemma sum_gapVector (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    (∑ j : Fin (T.card + 1), gapVector T σ j) = m - T.card := by
  let C := {j : Fin m // j ∉ T}
  have hfiber : ∀ j : Fin (T.card + 1),
      (Finset.univ.filter (fun x : C => GapKeyFin T σ x = j)).card =
        gapVector T σ j := by
    intro j
    unfold gapVector gapCard
    apply Finset.card_bij (fun x : C => fun _ => x.val)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨x.property, ?_⟩
      exact congrArg Fin.val hx
    · intro x hx y hy hxy
      exact Subtype.ext hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Fin.ext
      exact hy.2
  have hmaps : Set.MapsTo (GapKeyFin T σ) (Finset.univ : Finset C)
      (Finset.univ : Finset (Fin (T.card + 1))) := by
    intro x hx
    exact Finset.mem_univ _
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset C)) (t := Finset.univ)
    (f := GapKeyFin T σ) hmaps
  rw [Finset.card_univ] at hcard
  have hrewrite : (∑ j : Fin (T.card + 1),
      (Finset.univ.filter (fun x : C => GapKeyFin T σ x = j)).card) =
      ∑ j : Fin (T.card + 1), gapVector T σ j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hfiber j
  have hcardC : Fintype.card C = m - T.card := by
    change Fintype.card {j : Fin m // j ∉ T} = m - T.card
    rw [Fintype.card_subtype_compl (fun j : Fin m => j ∈ T)]
    have hfilter : (Finset.univ.filter (fun x : Fin m => x ∈ T)) = T := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fintype.card_fin, Fintype.card_subtype, hfilter]
  exact (hcard.trans hrewrite).symm.trans hcardC

/-- Near the top, either many gaps are odd or some nonempty gap is followed
by an empty gap.  The second alternative supplies the isolated collapse
fiber used in the main theorem. -/
lemma oddGapCount_ge_or_exists_pos_empty {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (hvalid : ∀ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∨ gapVector T σ i.succ ≠ 0)
    (hm : m ≤ 2 * T.card + 2) :
    T.card - 2 ≤ oddGapCount T σ ∨ ∃ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∧ gapVector T σ i.succ = 0 := by
  by_cases hex : ∃ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∧ gapVector T σ i.succ = 0
  · exact Or.inr hex
  · left
    push_neg at hex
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
    have hsum : (∑ i : Fin T.card, 2) ≤
        ∑ i : Fin T.card,
          (gapVector T σ i.succ + gapVector T σ i.succ % 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos := hsucc i.val i.isLt
      have hmod := Nat.mod_two_eq_zero_or_one (gapVector T σ i.succ)
      change gapVector T σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ 0 at hpos
      have hpos' : gapVector T σ i.succ ≠ 0 := by
        convert hpos using 2 <;> apply Fin.ext <;> rfl
      rcases hmod with hmod | hmod <;> exact by omega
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
    have hleft : (∑ i : Fin T.card, 2) = 2 * T.card := by
      have h := Finset.sum_const_nat (s := (Finset.univ : Finset (Fin T.card)))
        (m := 2) (f := fun _ => 2) (fun _ _ => rfl)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h.trans (Nat.mul_comm _ _)
    rw [hleft] at hsum
    have hcardTm : T.card ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ T)
    exact by omega



/-- **Near-top odd-gap obstruction.**  If `T` is detected but none of its
immediate erasures is detected, and `m ≤ 2 |T| + 2`, then some detecting
`T`-block has at least `|T| - 2` odd gaps.  In particular this covers the
top and one-below-top strata at the even boundary. -/
theorem exists_partSum_ne_zero_oddGapCount_ge
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a))
    (hm : m ≤ 2 * T.card + 2) :
    ∃ σ : Equiv.Perm (Fin m), partSum α T σ ≠ 0 ∧
      T.card - 2 ≤ oddGapCount T σ := by
  by_contra hno
  push_neg at hno
  let S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun σ => partSum α T σ ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hdet
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  obtain ⟨σ, hσS, hmax⟩ := Finset.exists_min_image S
    (fun σ => toLex (gapVector T σ)) hS
  have hσdet : partSum α T σ ≠ 0 := (Finset.mem_filter.mp hσS).2
  have hvalid : ∀ i : Fin T.card,
      gapVector T σ i.castSucc ≠ 0 ∨ gapVector T σ i.succ ≠ 0 := by
    intro i
    obtain ⟨a, harank⟩ := retRank_surjective T σ i
    have ha : a.val ∈ T := a.property
    have hbefore : before T σ a.val = i.val := congrArg Fin.val harank
    have hg := minimal_detected_gap_obstruction hmin hσdet a.val ha
    simpa only [gapVector, Fin.val_castSucc, Fin.val_succ, hbefore] using hg
  rcases oddGapCount_ge_or_exists_pos_empty hvalid hm with hgood | hex
  · exact (not_le_of_gt (hno σ hσdet)) hgood
  · obtain ⟨i, hipos, hizero⟩ := hex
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
    exact hσdet hcoarseEq.symm



/-- The residue-sum definition is literally the cardinality of the set of
odd gap counts, tested by their residue one modulo two. -/
lemma oddGapCount_eq_card_odd (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    oddGapCount T σ =
      (Finset.univ.filter (fun j : Fin (T.card + 1) => gapVector T σ j % 2 = 1)).card := by
  rw [Finset.card_filter]
  unfold oddGapCount
  apply Finset.sum_congr rfl
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one (gapVector T σ j) with h | h <;> simp [h]

/-- Even-boundary specialization.  At `m = 2q`, the hypothesis `q ≤ |T| + 1`
includes exactly the top level `|T| = q` and the immediately lower level
`|T| = q - 1` (as well as the vacuous larger-cardinality cases). -/
theorem exists_partSum_ne_zero_oddGapCount_ge_even_nearTop
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hdet : Detected α T)
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a))
    (hnear : q ≤ T.card + 1) :
    ∃ σ : Equiv.Perm (Fin (2 * q)), partSum α T σ ≠ 0 ∧
      T.card - 2 ≤ oddGapCount T σ := by
  apply exists_partSum_ne_zero_oddGapCount_ge hdet hmin
  exact by omega


end Zpd.PaperM2.PartitionKernel
