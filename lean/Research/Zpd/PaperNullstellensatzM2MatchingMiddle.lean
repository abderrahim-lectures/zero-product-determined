import Research.Zpd.PaperNullstellensatzM2HubMiddle

/-!
# Matching-cover detection and middle connectivity

A matching-cover family has the targeted form of basis exchange: given two
covers `T,V` and `a ∈ T \ V`, either deleting `a` leaves a cover, or the mate
of `a` can be inserted.  Targeted exchange gives connectivity by induction on
the size of `T \ V`.  The final theorem applies to a coefficient vector whose
detected sets are exactly the covers of a matching.

This is a single-matching interface.  No union or non-cancellation assertion
for sums of matching-detected vectors is made.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m q u : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- Targeted exchange between two detected middle sets.  The quantifier order
is essential: the element removed from `T` is prescribed before the element
inserted from `V` is chosen. -/
def TargetedExchange (α : Equiv.Perm (Fin m) → F) (q : ℕ) : Prop :=
  ∀ T V : Finset (Fin m), T.card = q → V.card = q →
    Detected α T → Detected α V → ∀ a ∈ T, a ∉ V →
      ∃ b, b ∈ V ∧ b ∉ T ∧ Detected α (insert b (T.erase a))

/-- Targeted exchange implies middle connectivity.  Each exchange is one
middle step and strictly decreases `T \ V`, so strong induction finishes the
path. -/
theorem middleConnected_of_targetedExchange (hu : q + 1 ≤ u)
    (hexchange : TargetedExchange α q) : MiddleConnected α q u := by
  suffices Main : ∀ n : ℕ, ∀ T V : Finset (Fin m), (T \ V).card = n →
      T.card = q → V.card = q → Detected α T → Detected α V →
      Relation.ReflTransGen (MiddleStep α q u) T V by
    intro T V hT hV hTdet hVdet
    exact Main (T \ V).card T V rfl hT hV hTdet hVdet
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T V hdist hT hV hTdet hVdet
      by_cases hEq : T = V
      · subst V
        exact Relation.ReflTransGen.refl
      have hnotSub : ¬T ⊆ V := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hT, hV])
      obtain ⟨a, haT, haV⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨b, hbV, hbT, hT'det⟩ :=
        hexchange T V hT hV hTdet hVdet a haT haV
      let T' := insert b (T.erase a)
      have hstepCard : CardStep q u T T' :=
        cardStep_erase_insert haT hbT hT hu
      have hT'card : T'.card = q := hstepCard.2.1
      have hstep : MiddleStep α q u T T' :=
        ⟨hstepCard.1, hstepCard.2.1, hTdet, hT'det, hstepCard.2.2⟩
      have hcloseSub : T' \ V ⊆ T \ V := by
        intro x hx
        have hxT' := (Finset.mem_sdiff.mp hx).1
        have hxNotV := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxT' with rfl | hxErase
        · exact (hxNotV hbV).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotV⟩
      have haT' : a ∉ T' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbT
          rw [← hba]
          exact haT
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ T \ V := Finset.mem_sdiff.mpr ⟨haT, haV⟩
      have haNotDiff : a ∉ T' \ V := fun h => haT' (Finset.mem_sdiff.mp h).1
      have hstrict : T' \ V ⊂ T \ V :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (T' \ V).card < (T \ V).card :=
        Finset.card_lt_card hstrict
      have hrec : Relation.ReflTransGen (MiddleStep α q u) T' V := by
        apply ih (T' \ V).card ?_ T' V rfl hT'card hV hT'det hVdet
        rw [← hdist]
        exact hcloser
      exact (Relation.ReflTransGen.single hstep).trans hrec

/-- A finite collection of two-element, pairwise disjoint label sets. -/
def PairMatching (P : Finset (Finset (Fin m))) : Prop :=
  (∀ p ∈ P, p.card = 2) ∧
    (∀ p ∈ P, ∀ r ∈ P, p ≠ r → Disjoint p r)

/-- `U` covers every pair in `P` when it meets each pair nontrivially. -/
def PairCover (P : Finset (Finset (Fin m))) (U : Finset (Fin m)) : Prop :=
  ∀ p ∈ P, (p ∩ U).Nonempty

/-- Covers are preserved by enlarging the retained set. -/
lemma pairCover_mono {P : Finset (Finset (Fin m))} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (hU : PairCover P U) : PairCover P V := by
  intro p hp
  obtain ⟨x, hx⟩ := hU p hp
  have hxp := (Finset.mem_inter.mp hx).1
  have hxU := (Finset.mem_inter.mp hx).2
  exact ⟨x, Finset.mem_inter.mpr ⟨hxp, hUV hxU⟩⟩

/-- Targeted exchange for matching covers.  If erasing `a` destroys the
cover, choose a pair witnessing the failure.  Its other endpoint is absent
from `T`, belongs to `V`, and restores that pair without disturbing any other
pair, by disjointness. -/
lemma pairCover_targetedExchange {P : Finset (Finset (Fin m))}
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = q) (hVcard : V.card = q)
    (hT : PairCover P T) (hV : PairCover P V) {a : Fin m}
    (haT : a ∈ T) (haV : a ∉ V) :
    ∃ b, b ∈ V ∧ b ∉ T ∧ PairCover P (insert b (T.erase a)) := by
  by_cases hdel : PairCover P (T.erase a)
  · have hinterSub : T ∩ V ⊆ T := Finset.inter_subset_left
    have hinterNe : T ∩ V ≠ T := by
      intro heq
      have haInter : a ∈ T ∩ V := by rw [heq]; exact haT
      exact haV (Finset.mem_inter.mp haInter).2
    have hinterLtT : (T ∩ V).card < T.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hinterSub, hinterNe⟩)
    have hinterLtV : (T ∩ V).card < V.card := by
      calc
        (T ∩ V).card < T.card := hinterLtT
        _ = V.card := by rw [hTcard, hVcard]
    obtain ⟨b, hbV, hbInter⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hinterLtV
    have hbT : b ∉ T := by
      intro hbT
      exact hbInter (Finset.mem_inter.mpr ⟨hbT, hbV⟩)
    exact ⟨b, hbV, hbT, pairCover_mono (Finset.subset_insert b (T.erase a)) hdel⟩
  · unfold PairCover at hdel
    push Not at hdel
    obtain ⟨p, hpP, hpNotNonempty⟩ := hdel
    have hpEmpty : p ∩ T.erase a = ∅ := hpNotNonempty
    obtain ⟨c, hc⟩ := hT p hpP
    have hcP := (Finset.mem_inter.mp hc).1
    have hcT := (Finset.mem_inter.mp hc).2
    have haP : a ∈ p := by
      by_cases hca : c = a
      · subst c
        exact hcP
      · have hcErase : c ∈ T.erase a := Finset.mem_erase.mpr ⟨hca, hcT⟩
        have hcEmpty : c ∈ p ∩ T.erase a :=
          Finset.mem_inter.mpr ⟨hcP, hcErase⟩
        rw [hpEmpty] at hcEmpty
        exact (Finset.notMem_empty c hcEmpty).elim
    have hpTwo : ∃ b, b ≠ a ∧ p = {a, b} := by
      obtain ⟨x, y, hxy, hpEq⟩ := Finset.card_eq_two.mp (hP.1 p hpP)
      rw [hpEq] at haP
      simp only [Finset.mem_insert, Finset.mem_singleton] at haP
      rcases haP with rfl | rfl
      · exact ⟨y, hxy.symm, hpEq⟩
      · exact ⟨x, hxy, hpEq.trans (Finset.pair_comm x a)⟩
    obtain ⟨b, hba, hpEq⟩ := hpTwo
    subst p
    have hbT : b ∉ T := by
      intro hbT
      have hbErase : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hbT⟩
      have hbPair : b ∈ ({a, b} : Finset (Fin m)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hbEmpty : b ∈ ({a, b} : Finset (Fin m)) ∩ T.erase a :=
        Finset.mem_inter.mpr ⟨hbPair, hbErase⟩
      rw [hpEmpty] at hbEmpty
      exact Finset.notMem_empty b hbEmpty
    have hbV : b ∈ V := by
      obtain ⟨c, hc⟩ := hV {a, b} hpP
      have hcPair := (Finset.mem_inter.mp hc).1
      have hcV := (Finset.mem_inter.mp hc).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcPair
      rcases hcPair with rfl | rfl
      · exact (haV hcV).elim
      · exact hcV
    refine ⟨b, hbV, hbT, ?_⟩
    intro r hrP
    by_cases hr : r = ({a, b} : Finset (Fin m))
    · subst r
      have hbPair : b ∈ ({a, b} : Finset (Fin m)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact ⟨b, Finset.mem_inter.mpr ⟨hbPair, Finset.mem_insert_self b (T.erase a)⟩⟩
    · have hdis : Disjoint ({a, b} : Finset (Fin m)) r :=
        hP.2 {a, b} hpP r hrP (Ne.symm hr)
      obtain ⟨c, hc⟩ := hT r hrP
      have hcR := (Finset.mem_inter.mp hc).1
      have hcT := (Finset.mem_inter.mp hc).2
      have hca : c ≠ a := by
        intro hca
        subst c
        exact (Finset.disjoint_left.mp hdis (Finset.mem_insert_self a {b})) hcR
      exact ⟨c, Finset.mem_inter.mpr ⟨hcR,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca, hcT⟩)⟩⟩

/-- Detection is governed by one matching when the detected sets are exactly
its covers. -/
def MatchingDetected (α : Equiv.Perm (Fin m) → F)
    (P : Finset (Finset (Fin m))) : Prop :=
  ∀ U : Finset (Fin m), Detected α U ↔ PairCover P U

/-- The matching-cover detection interface supplies targeted exchange. -/
lemma targetedExchange_of_matchingDetected {P : Finset (Finset (Fin m))}
    (hP : PairMatching P) (hD : MatchingDetected α P) : TargetedExchange α q := by
  intro T V hTcard hVcard hTdet hVdet a haT haV
  obtain ⟨b, hbV, hbT, hcover⟩ := pairCover_targetedExchange hP hTcard hVcard
    ((hD T).mp hTdet) ((hD V).mp hVdet) haT haV
  exact ⟨b, hbV, hbT, (hD (insert b (T.erase a))).mpr hcover⟩

/-- Any coefficient vector detected exactly by the covers of one matching has
connected detected middle graph. -/
theorem middleConnected_of_matchingDetected {P : Finset (Finset (Fin m))}
    (hu : q + 1 ≤ u) (hP : PairMatching P) (hD : MatchingDetected α P) :
    MiddleConnected α q u := by
  exact middleConnected_of_targetedExchange hu (targetedExchange_of_matchingDetected hP hD)

end Zpd.PaperM2.PartitionKernel
