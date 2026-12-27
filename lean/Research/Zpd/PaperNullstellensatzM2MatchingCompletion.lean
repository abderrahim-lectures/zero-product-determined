import Research.Zpd.PaperNullstellensatzM2TopStratum

/-!
# Common middle covers for arbitrary pair matchings

The canonical top-stratum development proves a common `q`-cover for two
*spanning* pair matchings on `Fin (2*q)`.  This module removes the spanning
hypothesis.  A partial pair matching is completed by repeatedly pairing two
uncovered labels; the number of uncovered labels strictly decreases.  The
spanning common-cover theorem applied to the completions restricts to a
common cover of the original matchings.

This is a combinatorial connectivity lemma for detection families that are
exactly unions of matching covers.  It does not assert such a detection
characterization for sums of cubes and does not address cube cancellation.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ}

/-- The labels occurring in at least one pair of a pair matching. -/
def matchingLabels (P : Finset (Finset (Fin m))) : Finset (Fin m) :=
  P.biUnion id

/-- Membership in the label support of a pair matching. -/
lemma mem_matchingLabels_iff {P : Finset (Finset (Fin m))} {x : Fin m} :
    x ∈ matchingLabels P ↔ ∃ p ∈ P, x ∈ p := by
  unfold matchingLabels
  constructor
  · intro hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact ⟨p, hp, by simpa using hxp⟩
  · rintro ⟨p, hp, hxp⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hp, by simpa using hxp⟩

/-- A pair matching on disjoint two-element sets covers exactly twice as many
labels as it has pairs. -/
lemma card_matchingLabels {P : Finset (Finset (Fin m))} (hP : PairMatching P) :
    (matchingLabels P).card = P.card * 2 := by
  have hdis : (P : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro p hp r hr hne
    exact hP.2 p hp r hr hne
  have hsum : (∑ p ∈ P, (id p).card) = P.card * 2 := by
    apply Finset.sum_const_nat
    intro p hp
    exact hP.1 p hp
  unfold matchingLabels
  rw [Finset.card_biUnion hdis]
  exact hsum

/-- Adding a pair of previously uncovered labels preserves the pair-matching
property. -/
lemma pairMatching_insert_pair {P : Finset (Finset (Fin m))} {x y : Fin m}
    (hP : PairMatching P) (hx : x ∉ matchingLabels P) (hy : y ∉ matchingLabels P)
    (hxy : x ≠ y) : PairMatching (insert {x, y} P) := by
  have hnew : ∀ r ∈ P, Disjoint ({x, y} : Finset (Fin m)) r := by
    intro r hr
    apply Finset.disjoint_left.mpr
    intro z hz hzr
    have hzxy : z = x ∨ z = y := by simpa using hz
    rcases hzxy with rfl | rfl
    · apply hx
      exact mem_matchingLabels_iff.mpr ⟨r, hr, hzr⟩
    · apply hy
      exact mem_matchingLabels_iff.mpr ⟨r, hr, hzr⟩
  constructor
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.card_pair hxy
    · exact hP.1 p hp
  · intro p hp r hr hpr
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hpr rfl).elim
      · exact hnew r hr
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (hnew p hp).symm
      · exact hP.2 p hp r hr hpr

/-- The label support grows when a pair is added. -/
lemma matchingLabels_subset_insert_pair (P : Finset (Finset (Fin m))) (x y : Fin m) :
    matchingLabels P ⊆ matchingLabels (insert {x, y} P) := by
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_matchingLabels_iff.mp hz
  apply mem_matchingLabels_iff.mpr
  exact ⟨p, Finset.mem_insert_of_mem hp, hzp⟩

/-- The left endpoint of an inserted pair is covered. -/
lemma left_mem_matchingLabels_insert_pair (P : Finset (Finset (Fin m))) (x y : Fin m) :
    x ∈ matchingLabels (insert {x, y} P) := by
  apply mem_matchingLabels_iff.mpr
  refine ⟨{x, y}, Finset.mem_insert_self _ _, ?_⟩
  exact Finset.mem_insert_self x {y}

/-- Every partial pair matching on `Fin (2*q)` extends to a spanning pair
matching.  The auxiliary natural number is the number of uncovered labels. -/
theorem exists_spanningPairMatching_superset_aux {q : ℕ} :
    ∀ (n : ℕ) (P : Finset (Finset (Fin (2 * q)))), PairMatching P →
      (Finset.univ \ matchingLabels P).card = n →
      ∃ Q : Finset (Finset (Fin (2 * q))), P ⊆ Q ∧ SpanningPairMatching Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro P hP hn
      by_cases hspan : ∀ x : Fin (2 * q), ∃ p ∈ P, x ∈ p
      · exact ⟨P, Finset.Subset.rfl, hP, hspan⟩
      · obtain ⟨x, hx⟩ := Classical.not_forall.mp hspan
        have hxlabel : x ∉ matchingLabels P := by
          intro hxmem
          obtain ⟨p, hp, hxp⟩ := mem_matchingLabels_iff.mp hxmem
          exact hx ⟨p, hp, hxp⟩
        have hxU : x ∈ Finset.univ \ matchingLabels P :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxlabel⟩
        have hnpos : 0 < n := by
          rw [← hn]
          exact Finset.card_pos.mpr ⟨x, hxU⟩
        have hlabelsCard : (matchingLabels P).card = P.card * 2 :=
          card_matchingLabels hP
        have hlabelsLe : (matchingLabels P).card ≤ 2 * q := by
          calc
            (matchingLabels P).card ≤ (Finset.univ : Finset (Fin (2 * q))).card :=
              Finset.card_le_card (Finset.subset_univ _)
            _ = 2 * q := by simp only [Finset.card_univ, Fintype.card_fin]
        have hPq : P.card ≤ q := by omega
        have hUncovEq : n = 2 * (q - P.card) := by
          rw [← hn, Finset.card_sdiff]
          simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hlabelsCard]
          have hsub : 2 * q - P.card * 2 = 2 * (q - P.card) := by omega
          exact hsub
        have hn2 : 2 ≤ n := by
          by_contra hnot
          have hn1 : n = 1 := by omega
          rw [hn1] at hUncovEq
          have hcontra : (1 : ℕ) ≠ 2 * (q - P.card) := by omega
          exact hcontra hUncovEq
        have hn1lt : 1 < (Finset.univ \ matchingLabels P).card := by
          rw [hn]
          exact hn2
        obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp hn1lt
        have haLabel : a ∉ matchingLabels P := (Finset.mem_sdiff.mp haU).2
        have hbLabel : b ∉ matchingLabels P := (Finset.mem_sdiff.mp hbU).2
        let P' := insert {a, b} P
        have hP' : PairMatching P' :=
          pairMatching_insert_pair hP haLabel hbLabel hab
        have hlabelsSub : matchingLabels P ⊆ matchingLabels P' :=
          matchingLabels_subset_insert_pair P a b
        have hUncovSub : Finset.univ \ matchingLabels P' ⊆
            Finset.univ \ matchingLabels P := by
          intro z hz
          have hz' := Finset.mem_sdiff.mp hz
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hzP
          exact hz'.2 (hlabelsSub hzP)
        have haNew : a ∈ matchingLabels P' :=
          left_mem_matchingLabels_insert_pair P a b
        have haNotNewU : a ∉ Finset.univ \ matchingLabels P' := by
          intro ha
          exact (Finset.mem_sdiff.mp ha).2 haNew
        have hneU : Finset.univ \ matchingLabels P' ≠
            Finset.univ \ matchingLabels P := by
          intro heq
          apply haNotNewU
          rw [heq]
          exact haU
        have hss : Finset.univ \ matchingLabels P' ⊂
            Finset.univ \ matchingLabels P :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hUncovSub, hneU⟩
        have hcardlt : (Finset.univ \ matchingLabels P').card < n := by
          rw [← hn]
          exact Finset.card_lt_card hss
        obtain ⟨Q, hP'Q, hQ⟩ := ih _ hcardlt P' hP' rfl
        exact ⟨Q, (Finset.subset_insert {a, b} P).trans hP'Q, hQ⟩

/-- Every pair matching on an even finite label type extends to a spanning pair
matching. -/
theorem exists_spanningPairMatching_superset {q : ℕ}
    (P : Finset (Finset (Fin (2 * q)))) (hP : PairMatching P) :
    ∃ Q : Finset (Finset (Fin (2 * q))), P ⊆ Q ∧ SpanningPairMatching Q :=
  exists_spanningPairMatching_superset_aux
    (Finset.univ \ matchingLabels P).card P hP rfl

/-- Any two pair matchings on `Fin (2*q)`, spanning or not, have a common
`q`-element cover. -/
theorem exists_common_cover_pairMatching {q : ℕ}
    {P R : Finset (Finset (Fin (2 * q)))}
    (hP : PairMatching P) (hR : PairMatching R) :
    ∃ T : Finset (Fin (2 * q)),
      T.card = q ∧ PairCover P T ∧ PairCover R T := by
  obtain ⟨P', hPP', hP'span⟩ := exists_spanningPairMatching_superset P hP
  obtain ⟨R', hRR', hR'span⟩ := exists_spanningPairMatching_superset R hR
  obtain ⟨T, hTcard, hTP', hTR'⟩ :=
    exists_common_cover_spanningPairMatching hP'span hR'span
  have hTP : PairCover P T := by
    intro p hp
    exact hTP' p (hPP' hp)
  have hTR : PairCover R T := by
    intro r hr
    exact hTR' r (hRR' hr)
  exact ⟨T, hTcard, hTP, hTR⟩

/-- The common-middle-cover hypothesis is automatic for a family of arbitrary
pair matchings on `Fin (2*q)`. -/
theorem commonMiddleCover_of_pairMatching {q : ℕ}
    (Ms : Finset (Finset (Finset (Fin (2 * q)))))
    (hmatch : ∀ P ∈ Ms, PairMatching P) : CommonMiddleCover Ms q := by
  intro P hP R hR
  exact exists_common_cover_pairMatching (hmatch P hP) (hmatch R hR)

/-- Detection given exactly by a union of arbitrary pair-matching cover
families is middle-connected.  This generalizes the canonical spanning-family
theorem; it still requires the exact detection characterization as a
hypothesis. -/
theorem middleConnected_of_pairMatchingFamilyDetected {q : ℕ}
    {F : Type*} [Field F] {α : Equiv.Perm (Fin (2 * q)) → F}
    {Ms : Finset (Finset (Finset (Fin (2 * q))))}
    (hmatch : ∀ P ∈ Ms, PairMatching P)
    (hdet : MatchingFamilyDetected α Ms) : MiddleConnected α q (q + 1) := by
  apply middleConnected_of_matchingFamilyDetected (hu := Nat.le_refl (q + 1))
    hmatch hdet
  exact commonMiddleCover_of_pairMatching Ms hmatch

end Zpd.PaperM2.PartitionKernel
