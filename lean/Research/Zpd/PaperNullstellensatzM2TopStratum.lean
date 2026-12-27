import Research.Zpd.PaperNullstellensatzM2MatchingMiddle
import Research.Zpd.PaperNullstellensatzM2DetectedUnion
import Research.Zpd.PaperNullstellensatzM2TwoWordMiddle
import Research.Zpd.PaperNullstellensatzM2StaircaseBlocks
import Research.Zpd.PaperNullstellensatzM2ParityCover

namespace Zpd.PaperM2.PartitionKernel

/-- Detection is the union of the cover families indexed by `Ms`. -/
def MatchingFamilyDetected {m : ℕ} {F : Type*} [Field F]
    (α : Equiv.Perm (Fin m) → F) (Ms : Finset (Finset (Finset (Fin m)))) : Prop :=
  ∀ U : Finset (Fin m), Detected α U ↔ ∃ P ∈ Ms, PairCover P U

/-- Every two matchings in a family have a common `q`-element cover. -/
def CommonMiddleCover {m : ℕ} (Ms : Finset (Finset (Finset (Fin m)))) (q : ℕ) : Prop :=
  ∀ P ∈ Ms, ∀ R ∈ Ms, ∃ T : Finset (Fin m),
    T.card = q ∧ PairCover P T ∧ PairCover R T

/-- A pair matching spans when every label belongs to one of its pairs. -/
def SpanningPairMatching {m : ℕ} (P : Finset (Finset (Fin m))) : Prop :=
  PairMatching P ∧ ∀ x : Fin m, ∃ p ∈ P, x ∈ p

end Zpd.PaperM2.PartitionKernel


/-!
# Connectivity for a union of matching-cover families

The top-cube argument detects a union of matching-cover families, rather than
one matching-cover family.  This module supplies the graph-theoretic step.
Each fixed matching has connected middle covers by targeted exchange.  Two
families are linked by a middle set covering both matchings.

No assertion about cube expansions or cancellation is made here.  The
algebraic input is exactly the detection characterization
`MatchingFamilyDetected`; the combinatorial linking input is exactly
`CommonMiddleCover`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m q u : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- A `MiddleStep` path can be reversed because `MiddleStep` is symmetric. -/
lemma reflTransGen_middleStep_symm {T V : Finset (Fin m)}
    (h : Relation.ReflTransGen (MiddleStep α q u) T V) :
    Relation.ReflTransGen (MiddleStep α q u) V T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A B hAB hBV ih =>
      exact ih.trans (Relation.ReflTransGen.single (middleStep_symm hAB))

/-- Covers of one fixed matching form a connected subset of the detected
middle graph.  This is the targeted-exchange descent, with detection supplied
only for covers of this fixed matching. -/
theorem middlePath_of_pairCover {P : Finset (Finset (Fin m))}
    (hu : q + 1 ≤ u) (hP : PairMatching P)
    (hdet : ∀ U : Finset (Fin m), PairCover P U → Detected α U)
    {T V : Finset (Fin m)} (hTcard : T.card = q) (hVcard : V.card = q)
    (hT : PairCover P T) (hV : PairCover P V) :
    Relation.ReflTransGen (MiddleStep α q u) T V := by
  suffices Main : ∀ n : ℕ, ∀ T V : Finset (Fin m), (T \ V).card = n →
      T.card = q → V.card = q → PairCover P T → PairCover P V →
      Relation.ReflTransGen (MiddleStep α q u) T V by
    exact Main (T \ V).card T V rfl hTcard hVcard hT hV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro T V hdist hTcard hVcard hT hV
      by_cases hEq : T = V
      · subst V
        exact Relation.ReflTransGen.refl
      have hnotSub : ¬T ⊆ V := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hVcard])
      obtain ⟨a, haT, haV⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨b, hbV, hbT, hT'cover⟩ :=
        pairCover_targetedExchange hP hTcard hVcard hT hV haT haV
      let T' := insert b (T.erase a)
      have hstepCard : CardStep q u T T' :=
        cardStep_erase_insert haT hbT hTcard hu
      have hT'card : T'.card = q := hstepCard.2.1
      have hstep : MiddleStep α q u T T' :=
        ⟨hstepCard.1, hT'card, hdet T hT, hdet T' hT'cover, hstepCard.2.2⟩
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
        apply ih (T' \ V).card ?_ T' V rfl hT'card hVcard hT'cover hV
        rw [← hdist]
        exact hcloser
      exact (Relation.ReflTransGen.single hstep).trans hrec

/-- A union of matching-cover families is connected provided every two
matchings have a common middle cover.  Two fixed-family paths meet at that
common cover; no exchange between different matchings is asserted. -/
theorem middleConnected_of_matchingFamilyDetected
    {Ms : Finset (Finset (Finset (Fin m)))} (hu : q + 1 ≤ u)
    (hmatch : ∀ P ∈ Ms, PairMatching P)
    (hdet : MatchingFamilyDetected α Ms)
    (hcommon : CommonMiddleCover Ms q) : MiddleConnected α q u := by
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨P, hPMs, hTP⟩ := (hdet T).mp hTdet
  obtain ⟨R, hRMs, hVR⟩ := (hdet V).mp hVdet
  obtain ⟨W, hWcard, hWP, hWR⟩ := hcommon P hPMs R hRMs
  have hPW : Relation.ReflTransGen (MiddleStep α q u) T W :=
    middlePath_of_pairCover hu (hmatch P hPMs)
      (fun U hU => (hdet U).mpr ⟨P, hPMs, hU⟩)
      hTcard hWcard hTP hWP
  have hRW : Relation.ReflTransGen (MiddleStep α q u) V W :=
    middlePath_of_pairCover hu (hmatch R hRMs)
      (fun U hU => (hdet U).mpr ⟨R, hRMs, hU⟩)
      hVcard hWcard hVR hWR
  exact hPW.trans (reflTransGen_middleStep_symm hRW)

end Zpd.PaperM2.PartitionKernel

/-!
# Common covers of spanning pair matchings

Two spanning pair matchings on a finite label type have a common cover whose
cardinality is the number of pairs in either matching.  On pairs shared by
both matchings choose one label.  On the residual pairs, Hall's theorem
applies to the incidence relation: every left pair meets exactly two residual
right pairs, and every right pair meets at most two selected left pairs.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

/-- Hall's condition for a finite set family which is two-regular on the left
and has fibres of size at most two on the right. -/
theorem exists_injective_of_card_eq_two_of_fibre_le_two
    {ι α : Type*} [Fintype ι] [DecidableEq α] (t : ι → Finset α)
    (hleft : ∀ p, (t p).card = 2)
    (hright : ∀ S : Finset ι, ∀ r : α,
      (S.filter (fun p => r ∈ t p)).card ≤ 2) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ p, f p ∈ t p := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
  intro S
  let T := S.biUnion t
  have hdouble : S.card * 2 ≤ T.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun p r => r ∈ t p)
    · intro p hp
      have hEq : T.bipartiteAbove (fun p r => r ∈ t p) p = t p := by
        ext r
        simp only [Finset.bipartiteAbove, Finset.mem_filter]
        constructor
        · exact fun hr => hr.2
        · intro hr
          exact ⟨by
            apply Finset.mem_biUnion.mpr
            exact ⟨p, hp, hr⟩, hr⟩
      rw [hEq, hleft]
    · intro r hr
      exact hright S r
  have htwo : 0 < 2 := by norm_num
  exact Nat.le_of_mul_le_mul_right hdouble htwo

/-- Every member of a pair matching is nonempty. -/
lemma nonempty_of_pairMatching {m : ℕ} {P : Finset (Finset (Fin m))}
    (hP : PairMatching P) {p : Finset (Fin m)} (hp : p ∈ P) : p.Nonempty := by
  apply Finset.card_pos.mp
  rw [hP.1 p hp]
  exact Nat.succ_pos 1

/-- Membership in a pair of a spanning pair matching is unique. -/
lemma eq_of_mem_of_mem_of_spanningPairMatching {m : ℕ}
    {P : Finset (Finset (Fin m))} (hP : SpanningPairMatching P)
    {p r : Finset (Fin m)} (hp : p ∈ P) (hr : r ∈ P) {x : Fin m}
    (hxp : x ∈ p) (hxr : x ∈ r) : p = r := by
  by_contra hne
  exact (Finset.disjoint_left.mp (hP.1.2 p hp r hr hne) hxp) hxr

/-- Two distinct labels of one pair determine that pair among all pairs of a
spanning pair matching. -/
lemma eq_of_two_mem_of_spanningPairMatching {m : ℕ}
    {P R : Finset (Finset (Fin m))} (hR : SpanningPairMatching R)
    (hPpair : PairMatching P) {p : Finset (Fin m)} (hpP : p ∈ P)
    {r : Finset (Fin m)} (hrR : r ∈ R) {x y : Fin m}
    (hxy : x ≠ y) (hxp : x ∈ p) (hyp : y ∈ p) (hxr : x ∈ r) (hyr : y ∈ r) :
    p = r := by
  have hcard : 2 ≤ (p ∩ r).card := by
    have hsub : ({x, y} : Finset (Fin m)) ⊆ p ∩ r := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxp, hxr⟩
      · exact Finset.mem_inter.mpr ⟨hyp, hyr⟩
    have hcardPair : ({x, y} : Finset (Fin m)).card = 2 := Finset.card_pair hxy
    rw [← hcardPair]
    exact Finset.card_le_card hsub
  have hp2 := hPpair.1 p hpP
  have hr2 := hR.1.1 r hrR
  have hpr : p = r := by
    apply Finset.eq_of_subset_of_card_le (s := p) (t := r)
    · intro z hz
      by_contra hzr
      have hznot : z ∉ p ∩ r := fun h => hzr (Finset.mem_inter.mp h).2
      have hproper : p ∩ r ⊂ p :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, by
          intro heq
          exact hznot (heq.symm ▸ hz)⟩
      have hlt := Finset.card_lt_card hproper
      have hfalse : 2 < 2 := by omega
      exact (Nat.lt_irrefl 2 hfalse).elim
    · have hcard : r.card ≤ p.card := by omega
      exact hcard
  exact hpr

/-- Every pair of `P` not belonging to `R` meets exactly two pairs of
`R \ P`.  The two labels of the pair give the two incident pairs. -/
lemma card_residual_incident_eq_two {m : ℕ}
    {P R : Finset (Finset (Fin m))}
    (hP : SpanningPairMatching P) (hR : SpanningPairMatching R)
    {p : Finset (Fin m)} (hp : p ∈ P \ R) :
    ((R \ P).filter (fun r => (p ∩ r).Nonempty)).card = 2 := by
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hpR := (Finset.mem_sdiff.mp hp).2
  obtain ⟨x, y, hxy, hpEq⟩ := Finset.card_eq_two.mp (hP.1.1 p hpP)
  obtain ⟨rx, hrxR, hxrx⟩ := hR.2 x
  obtain ⟨ry, hryR, hyry⟩ := hR.2 y
  have hxp : x ∈ p := by rw [hpEq]; exact Finset.mem_insert_self x {y}
  have hyp : y ∈ p := by
    rw [hpEq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hrxne : rx ≠ ry := by
    intro heq
    subst ry
    have hpr : p = rx := eq_of_two_mem_of_spanningPairMatching hR hP.1 hpP hrxR
      hxy hxp hyp hxrx hyry
    exact hpR (hpr ▸ hrxR)
  have hrxres : rx ∈ R \ P := by
    apply Finset.mem_sdiff.mpr
    refine ⟨hrxR, ?_⟩
    intro hrxP
    have : rx = p := eq_of_mem_of_mem_of_spanningPairMatching hP hrxP hpP hxrx hxp
    exact hpR (this ▸ hrxR)
  have hryres : ry ∈ R \ P := by
    apply Finset.mem_sdiff.mpr
    refine ⟨hryR, ?_⟩
    intro hryP
    have : ry = p := eq_of_mem_of_mem_of_spanningPairMatching hP hryP hpP hyry hyp
    exact hpR (this ▸ hryR)
  have hfilter : (R \ P).filter (fun r => (p ∩ r).Nonempty) = {rx, ry} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr
      obtain ⟨hrR, hrP⟩ := Finset.mem_sdiff.mp hr.1
      obtain ⟨z, hz⟩ := hr.2
      have hzp := (Finset.mem_inter.mp hz).1
      have hzr := (Finset.mem_inter.mp hz).2
      rw [hpEq] at hzp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzp
      rcases hzp with rfl | rfl
      · have : r = rx := eq_of_mem_of_mem_of_spanningPairMatching hR hrR hrxR hzr hxrx
        exact Or.inl this
      · have : r = ry := eq_of_mem_of_mem_of_spanningPairMatching hR hrR hryR hzr hyry
        exact Or.inr this
    · intro hr
      rcases hr with rfl | rfl
      · exact ⟨hrxres, ⟨x, Finset.mem_inter.mpr ⟨hxp, hxrx⟩⟩⟩
      · exact ⟨hryres, ⟨y, Finset.mem_inter.mpr ⟨hyp, hyry⟩⟩⟩
  rw [hfilter, Finset.card_pair hrxne]

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

/-- Any selected family of `P`-pairs meeting a fixed `R`-pair has at most two
members, since a pair has only two labels and pairs of `P` are disjoint. -/
lemma card_incident_fibre_le_two {m : ℕ}
    {P R : Finset (Finset (Fin m))}
    (hP : SpanningPairMatching P) (hR : SpanningPairMatching R)
    {r : Finset (Fin m)} (hrR : r ∈ R) (S : Finset (Finset (Fin m)))
    (hSP : S ⊆ P) :
    (S.filter (fun p => (p ∩ r).Nonempty)).card ≤ 2 := by
  obtain ⟨x, y, hxy, hrEq⟩ := Finset.card_eq_two.mp (hR.1.1 r hrR)
  obtain ⟨px, hpxP, hxpx⟩ := hP.2 x
  obtain ⟨py, hpyP, hypy⟩ := hP.2 y
  have hsub : S.filter (fun p => (p ∩ r).Nonempty) ⊆ {px, py} := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpP := hSP hpS
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hp).2
    have hzp := (Finset.mem_inter.mp hz).1
    have hzr := (Finset.mem_inter.mp hz).2
    rw [hrEq] at hzr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hzr with rfl | rfl
    · exact Or.inl (eq_of_mem_of_mem_of_spanningPairMatching hP hpP hpxP hzp hxpx)
    · exact Or.inr (eq_of_mem_of_mem_of_spanningPairMatching hP hpP hpyP hzp hypy)
  calc
    (S.filter (fun p => (p ∩ r).Nonempty)).card ≤ ({px, py} : Finset (Finset (Fin m))).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by norm_num)

/-- The universal filter for membership in a finset is that finset. -/
lemma filter_mem_eq {m : ℕ} (P : Finset (Finset (Fin m))) :
    (Finset.univ.filter (fun p => p ∈ P)) = P := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A spanning pair matching on `Fin m` has exactly `m / 2` pairs. -/
lemma card_spanningPairMatching {m : ℕ} {P : Finset (Finset (Fin m))}
    (hP : SpanningPairMatching P) : P.card = m / 2 := by
  have hdis : (P : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro p hp r hr hne
    exact hP.1.2 p hp r hr hne
  have hU : P.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨p, hp, hxp⟩ := hP.2 x
    exact ⟨p, hp, hxp⟩
  have hcardU := Finset.card_biUnion (s := P) (t := id) hdis
  have hsum : (∑ p ∈ P, (id p).card) = P.card * 2 := by
    apply Finset.sum_const_nat
    intro p hp
    exact hP.1.1 p hp
  rw [hsum, hU, Finset.card_univ, Fintype.card_fin] at hcardU
  exact by omega

/-- Two spanning pair matchings on `Fin (2*q)` have `q` pairs. -/
lemma card_spanningPairMatching_two_mul {q : ℕ} {P : Finset (Finset (Fin (2 * q)))}
    (hP : SpanningPairMatching P) : P.card = q := by
  have h := card_spanningPairMatching hP
  exact by omega

/-- The residual families left after removing common pairs have the same
cardinality. -/
lemma card_residual_eq {q : ℕ} {P R : Finset (Finset (Fin (2 * q)))}
    (hP : SpanningPairMatching P) (hR : SpanningPairMatching R) :
    (P \ R).card = (R \ P).card := by
  have hPc := card_spanningPairMatching_two_mul hP
  have hRc := card_spanningPairMatching_two_mul hR
  have h₁ := Finset.card_sdiff_add_card_inter P R
  have h₂ := Finset.card_sdiff_add_card_inter R P
  rw [Finset.inter_comm R P] at h₂
  exact by omega

/-- Any two spanning pair matchings on `Fin (2*q)` have a common `q`-cover. -/
theorem exists_common_cover_spanningPairMatching {q : ℕ}
    {P R : Finset (Finset (Fin (2 * q)))}
    (hP : SpanningPairMatching P) (hR : SpanningPairMatching R) :
    ∃ T : Finset (Fin (2 * q)), T.card = q ∧ PairCover P T ∧ PairCover R T := by
  let P₀ := P \ R
  let R₀ := R \ P
  let ι := {p // p ∈ P₀}
  let t : ι → Finset (Finset (Fin (2 * q))) := fun p =>
    R₀.filter (fun r => (p.val ∩ r).Nonempty)
  have ht : ∀ p : ι, (t p).card = 2 := by
    intro p
    exact card_residual_incident_eq_two hP hR p.property
  have hright : ∀ S : Finset ι, ∀ r : Finset (Fin (2 * q)),
      (S.filter (fun p => r ∈ t p)).card ≤ 2 := by
    intro S r
    let S₀ := S.image (fun p => p.val)
    have hS₀P : S₀ ⊆ P := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_sdiff.mp p'.property).1
    by_cases hrR : r ∈ R
    · have hEq : (S.filter (fun p => r ∈ t p)).image (fun p => p.val) =
          S₀.filter (fun p => (p ∩ r).Nonempty) := by
        ext p
        simp only [S₀, t, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨p', hp', rfl⟩
          exact ⟨⟨p', hp'.1, rfl⟩, hp'.2.2⟩
        · rintro ⟨hpS, hpInc⟩
          obtain ⟨p', hp', rfl⟩ := hpS
          have hrnotP : r ∉ P := by
            intro hrP
            obtain ⟨z, hz⟩ := hpInc
            have heq : p'.val = r :=
              eq_of_mem_of_mem_of_spanningPairMatching hP
                (Finset.mem_sdiff.mp p'.property).1 hrP
                (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
            have hp'R : p'.val ∈ R := heq.symm ▸ hrR
            exact (Finset.mem_sdiff.mp p'.property).2 hp'R
          have hrR₀ : r ∈ R₀ := Finset.mem_sdiff.mpr ⟨hrR, hrnotP⟩
          exact ⟨p', ⟨hp', ⟨hrR₀, hpInc⟩⟩, rfl⟩
      have hcardImage := Finset.card_image_of_injective
        (S.filter (fun p => r ∈ t p)) (fun _ _ h => Subtype.ext h)
      rw [← hcardImage, hEq]
      exact card_incident_fibre_le_two hP hR hrR S₀ hS₀P
    · have hempty : S.filter (fun p => r ∈ t p) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp hr
        exact hrR (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 2
  obtain ⟨f, hfinj, hfmem⟩ := exists_injective_of_card_eq_two_of_fibre_le_two t ht hright
  have hfR₀ : ∀ p, f p ∈ R₀ := fun p => (Finset.mem_filter.mp (hfmem p)).1
  have hfInc : ∀ p, (p.val ∩ f p).Nonempty := fun p => (Finset.mem_filter.mp (hfmem p)).2
  let x : ι → Fin (2 * q) := fun p => Classical.choose (hfInc p)
  have hxmem : ∀ p, x p ∈ p.val ∩ f p := fun p => Classical.choose_spec (hfInc p)
  have hxinj : Function.Injective x := by
    intro p₁ p₂ heq
    apply Subtype.ext
    apply eq_of_mem_of_mem_of_spanningPairMatching hP
      (Finset.mem_sdiff.mp p₁.property).1 (Finset.mem_sdiff.mp p₂.property).1
      (x := x p₁)
    · exact (Finset.mem_inter.mp (hxmem p₁)).1
    · rw [heq]
      exact (Finset.mem_inter.mp (hxmem p₂)).1
  let T₀ := Finset.univ.image x
  have hT₀card : T₀.card = P₀.card := by
    change (Finset.univ.image x).card = P₀.card
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ]
    change Fintype.card {p // p ∈ P \ R} = (P \ R).card
    have hc := Fintype.card_subtype (fun p => p ∈ P \ R)
    rw [filter_mem_eq] at hc
    exact hc
  have himage : Finset.univ.image f = R₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact hfR₀ p
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
      change (R \ P).card ≤ Fintype.card {p // p ∈ P \ R}
      rw [Fintype.card_subtype, filter_mem_eq]
      exact (card_residual_eq hP hR).ge
  let S := P ∩ R
  let κ := {p // p ∈ S}
  let z : κ → Fin (2 * q) := fun p => Classical.choose
    (nonempty_of_pairMatching hP.1 (Finset.mem_inter.mp p.property).1)
  have hzmem : ∀ p : κ, z p ∈ p.val := by
    intro p
    exact Classical.choose_spec _
  have hzinj : Function.Injective z := by
    intro p₁ p₂ heq
    apply Subtype.ext
    apply eq_of_mem_of_mem_of_spanningPairMatching hP
      (Finset.mem_inter.mp p₁.property).1 (Finset.mem_inter.mp p₂.property).1
      (x := z p₁)
    · exact hzmem p₁
    · rw [heq]
      exact hzmem p₂
  let T₁ := Finset.univ.image z
  have hT₁card : T₁.card = S.card := by
    change (Finset.univ.image z).card = S.card
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ]
    change Fintype.card {p // p ∈ P ∩ R} = (P ∩ R).card
    have hc := Fintype.card_subtype (fun p => p ∈ P ∩ R)
    rw [filter_mem_eq] at hc
    exact hc
  have hdis : Disjoint T₀ T₁ := by
    apply Finset.disjoint_left.mpr
    intro a ha₀ ha₁
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha₀
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp ha₁
    have hps : p.val = s.val := by
      apply eq_of_mem_of_mem_of_spanningPairMatching hP
        (Finset.mem_sdiff.mp p.property).1 (Finset.mem_inter.mp s.property).1
        (x := x p)
      · exact (Finset.mem_inter.mp (hxmem p)).1
      · rw [← heq]
        exact hzmem s
    have hpR : p.val ∈ R := by
      rw [hps]
      exact (Finset.mem_inter.mp s.property).2
    exact (Finset.mem_sdiff.mp p.property).2 hpR
  refine ⟨T₀ ∪ T₁, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hT₀card, hT₁card]
    have hPc := card_spanningPairMatching_two_mul hP
    have hcard := Finset.card_sdiff_add_card_inter P R
    exact hcard.trans hPc
  · intro p hpP
    by_cases hpR : p ∈ R
    · let s : κ := ⟨p, Finset.mem_inter.mpr ⟨hpP, hpR⟩⟩
      exact ⟨z s, Finset.mem_inter.mpr ⟨hzmem s,
        Finset.mem_union_right T₀ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)⟩⟩
    · let p₀ : ι := ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hpR⟩⟩
      exact ⟨x p₀, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hxmem p₀)).1,
        Finset.mem_union_left T₁ (Finset.mem_image.mpr ⟨p₀, Finset.mem_univ p₀, rfl⟩)⟩⟩
  · intro r hrR
    by_cases hrP : r ∈ P
    · let s : κ := ⟨r, Finset.mem_inter.mpr ⟨hrP, hrR⟩⟩
      exact ⟨z s, Finset.mem_inter.mpr ⟨hzmem s,
        Finset.mem_union_right T₀ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)⟩⟩
    · have hrR₀ : r ∈ R₀ := Finset.mem_sdiff.mpr ⟨hrR, hrP⟩
      have hrImage : r ∈ Finset.univ.image f := himage.symm ▸ hrR₀
      obtain ⟨p, hp, hfp⟩ := Finset.mem_image.mp hrImage
      have hxr : x p ∈ r := by
        rw [← hfp]
        exact (Finset.mem_inter.mp (hxmem p)).2
      exact ⟨x p, Finset.mem_inter.mpr ⟨hxr,
        Finset.mem_union_left T₁ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)⟩⟩

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

/-- Every family of spanning pair matchings on `Fin (2*q)` satisfies the
common-middle-cover predicate. -/
theorem commonMiddleCover_of_spanningPairMatching {q : ℕ}
    (Ms : Finset (Finset (Finset (Fin (2 * q)))))
    (hspan : ∀ P ∈ Ms, SpanningPairMatching P) : CommonMiddleCover Ms q := by
  intro P hP R hR
  exact exists_common_cover_spanningPairMatching (hspan P hP) (hspan R hR)

/-- A detected union of spanning pair-matching covers on `Fin (2*q)` is
middle-connected at `u=q+1`.  Unlike the more general reduction, this version
needs no common-cover hypothesis. -/
theorem middleConnected_of_spanningMatchingFamilyDetected {q : ℕ}
    {F : Type*} [Field F] {α : Equiv.Perm (Fin (2 * q)) → F}
    {Ms : Finset (Finset (Finset (Fin (2 * q))))}
    (hspan : ∀ P ∈ Ms, SpanningPairMatching P)
    (hdet : MatchingFamilyDetected α Ms) : MiddleConnected α q (q + 1) := by
  apply middleConnected_of_matchingFamilyDetected (hu := Nat.le_refl (q + 1))
    (fun P hP => (hspan P hP).1) hdet
  exact commonMiddleCover_of_spanningPairMatching Ms hspan

end Zpd.PaperM2.PartitionKernel



/-!
# Cube filtration of the staircase partition kernels

This file develops the basic combinatorics of adjacent-pair cubes in the
coefficient space `(Equiv.Perm (Fin m) -> F)` of multilinear polynomials.
It is the Lean counterpart of the cube-filtration statement recorded in prose
in P107 (m9): the kernel of all block sums over subsets of cardinality `< t`
is spanned by the `t`-cubes obtained by independent transpositions of `t`
pairwise disjoint adjacent position pairs.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- An edge of the path on the positions `0, ..., m - 1`, encoded by its left
endpoint `pos` with `pos + 1 < m`. -/
structure Edge (m : ℕ) where
  pos : Fin m
  lt : pos.val + 1 < m

namespace Edge

variable {m : ℕ}

@[ext] lemma ext {e f : Edge m} (h : e.pos = f.pos) : e = f := by
  cases e with
  | mk p lp =>
    cases f with
    | mk q lq =>
      simp only at h
      subst h
      exact congrArg (Edge.mk p) (Subsingleton.elim lp lq)

lemma pos_injective : Function.Injective (@Edge.pos m) :=
  fun _ _ h => Edge.ext h

instance : DecidableEq (Edge m) := fun e f =>
  if h : e.pos = f.pos then isTrue (Edge.ext h)
  else isFalse (fun hef => h (congrArg Edge.pos hef))

/-- The right endpoint of an edge. -/
def succ (e : Edge m) : Fin m := ⟨e.pos.val + 1, e.lt⟩

lemma pos_ne_succ (e : Edge m) : e.pos ≠ e.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [succ] at hv
  exact by omega

end Edge

/-- The position transposition attached to an edge. -/
def edgePerm (e : Edge m) : Equiv.Perm (Fin m) :=
  Equiv.swap e.pos e.succ

lemma edgePerm_apply_pos (e : Edge m) : edgePerm e e.pos = e.succ := by
  simp only [edgePerm]
  exact Equiv.swap_apply_left e.pos e.succ

lemma edgePerm_apply_succ (e : Edge m) : edgePerm e e.succ = e.pos := by
  simp only [edgePerm]
  exact Equiv.swap_apply_right e.pos e.succ

lemma edgePerm_apply_of_ne (e : Edge m) {x : Fin m}
    (hx : x ≠ e.pos) (hx' : x ≠ e.succ) : edgePerm e x = x := by
  simp only [edgePerm]
  exact Equiv.swap_apply_of_ne_of_ne hx hx'

lemma edgePerm_mul_self (e : Edge m) : edgePerm e * edgePerm e = 1 := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, edgePerm]
  by_cases hx : x = e.pos
  · subst hx
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  · by_cases hx' : x = e.succ
    · subst hx'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hx hx',
        Equiv.swap_apply_of_ne_of_ne hx hx']
      rfl

/-- Two edges are disjoint when their position pairs do not touch. -/
def EdgeDisjoint (e f : Edge m) : Prop :=
  e.pos.val + 1 < f.pos.val ∨ f.pos.val + 1 < e.pos.val

lemma edgeDisjoint_symm {e f : Edge m} (h : EdgeDisjoint e f) : EdgeDisjoint f e := by
  unfold EdgeDisjoint at h ⊢
  exact by omega

lemma edgeDisjoint_ne {e f : Edge m} (h : EdgeDisjoint e f) : e ≠ f := by
  intro hef
  subst hef
  unfold EdgeDisjoint at h
  exact by omega

lemma edgeDisjoint_pos_ne {e f : Edge m} (h : EdgeDisjoint e f) : e.pos ≠ f.pos := by
  intro hp
  have := congrArg Fin.val hp
  unfold EdgeDisjoint at h
  exact by omega

lemma edgeDisjoint_pos_ne_succ {e f : Edge m} (h : EdgeDisjoint e f) :
    e.pos ≠ f.succ := by
  intro hp
  have hv := congrArg Fin.val hp
  simp only [Edge.succ] at hv
  unfold EdgeDisjoint at h
  exact by omega

lemma edgeDisjoint_succ_ne_pos {e f : Edge m} (h : EdgeDisjoint e f) :
    e.succ ≠ f.pos := by
  intro hp
  have hv := congrArg Fin.val hp
  simp only [Edge.succ] at hv
  unfold EdgeDisjoint at h
  exact by omega

lemma edgeDisjoint_succ_ne_succ {e f : Edge m} (h : EdgeDisjoint e f) :
    e.succ ≠ f.succ := by
  intro hp
  have hv := congrArg Fin.val hp
  simp only [Edge.succ] at hv
  unfold EdgeDisjoint at h
  exact by omega

/-- Disjoint adjacent position transpositions commute. -/
lemma edgePerm_mul_comm {e f : Edge m} (h : EdgeDisjoint e f) :
    edgePerm e * edgePerm f = edgePerm f * edgePerm e := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  have h1 : e.pos ≠ f.pos := edgeDisjoint_pos_ne h
  have h2 : e.pos ≠ f.succ := edgeDisjoint_pos_ne_succ h
  have h3 : e.succ ≠ f.pos := edgeDisjoint_succ_ne_pos h
  have h4 : e.succ ≠ f.succ := edgeDisjoint_succ_ne_succ h
  by_cases hx1 : x = e.pos
  · subst hx1
    have hL : edgePerm e (edgePerm f e.pos) = e.succ := by
      rw [edgePerm_apply_of_ne f h1 h2, edgePerm_apply_pos]
    have hR : edgePerm f (edgePerm e e.pos) = e.succ := by
      rw [edgePerm_apply_pos, edgePerm_apply_of_ne f h3 h4]
    exact hL.trans hR.symm
  · by_cases hx2 : x = e.succ
    · subst hx2
      have hL : edgePerm e (edgePerm f e.succ) = e.pos := by
        rw [edgePerm_apply_of_ne f h3 h4, edgePerm_apply_succ]
      have hR : edgePerm f (edgePerm e e.succ) = e.pos := by
        rw [edgePerm_apply_succ, edgePerm_apply_of_ne f h1 h2]
      exact hL.trans hR.symm
    · by_cases hx3 : x = f.pos
      · subst hx3
        have hL : edgePerm e (edgePerm f f.pos) = f.succ := by
          rw [edgePerm_apply_pos]
          exact edgePerm_apply_of_ne e (Ne.symm h2) (Ne.symm h4)
        have hR : edgePerm f (edgePerm e f.pos) = f.succ := by
          rw [edgePerm_apply_of_ne e (Ne.symm h1) (Ne.symm h3)]
          exact edgePerm_apply_pos f
        exact hL.trans hR.symm
      · by_cases hx4 : x = f.succ
        · subst hx4
          have hL : edgePerm e (edgePerm f f.succ) = f.pos := by
            rw [edgePerm_apply_succ]
            exact edgePerm_apply_of_ne e (Ne.symm h1) (Ne.symm h3)
          have hR : edgePerm f (edgePerm e f.succ) = f.pos := by
            rw [edgePerm_apply_of_ne e (Ne.symm h2) (Ne.symm h4)]
            exact edgePerm_apply_succ f
          exact hL.trans hR.symm
        · have hL : edgePerm e (edgePerm f x) = x := by
            rw [edgePerm_apply_of_ne f hx3 hx4, edgePerm_apply_of_ne e hx1 hx2]
          have hR : edgePerm f (edgePerm e x) = x := by
            rw [edgePerm_apply_of_ne e hx1 hx2, edgePerm_apply_of_ne f hx3 hx4]
          exact hL.trans hR.symm

/-- Splitting a sum over a finite type at two distinct points. -/
private lemma sum_univ_eq_two_erase {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (f : α → ℕ) :
    (∑ x : α, f x) =
      f a + f b + ∑ x ∈ ((Finset.univ : Finset α).erase a).erase b, f x := by
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset α).erase a := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hab h.symm
  have h1 := Finset.add_sum_erase (Finset.univ : Finset α) f ha
  have h2 := Finset.add_sum_erase ((Finset.univ : Finset α).erase a) f hb
  rw [← h1, ← h2]
  exact by omega

/-- Position weight of a word: the sum of `position * label`. -/
def wgt (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ i : Fin m, i.val * (σ i).val

/-- Swapping the labels at the two adjacent positions of an edge changes the
position weight by the difference of the two labels. -/
lemma wgt_mul_edgePerm (e : Edge m) (σ : Equiv.Perm (Fin m)) :
    wgt (σ * edgePerm e) + (σ e.succ).val = wgt σ + (σ e.pos).val := by
  unfold wgt
  set a : Fin m := e.pos with ha
  set b : Fin m := e.succ with hb
  have hab : a ≠ b := Edge.pos_ne_succ e
  set S : Finset (Fin m) := ((Finset.univ : Finset (Fin m)).erase a).erase b with hS
  have hterm : ∀ i ∈ S, (σ * edgePerm e) i = σ i := by
    intro i hi
    have hia : i ≠ a := by
      have hmem := Finset.mem_erase.mp hi
      exact (Finset.mem_erase.mp hmem.2).1
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hia hib]
  have hsame : (∑ i ∈ S, i.val * ((σ * edgePerm e) i).val) =
      (∑ i ∈ S, i.val * (σ i).val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hterm i hi]
  have h1 := sum_univ_eq_two_erase a b hab (fun i => i.val * (σ i).val)
  have h2 := sum_univ_eq_two_erase a b hab (fun i => i.val * ((σ * edgePerm e) i).val)
  rw [h2, h1, hsame]
  have hva : (σ * edgePerm e) a = σ b := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_pos]
  have hvb : (σ * edgePerm e) b = σ a := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_succ]
  rw [hva, hvb, hS]
  have hbval : b.val = a.val + 1 := rfl
  rw [hbval]
  ring_nf

/-- A descent edge: the left label is strictly larger than the right label. -/
def IsDescent (w : Equiv.Perm (Fin m)) (e : Edge m) : Prop :=
  w e.succ < w e.pos

lemma wgt_lt_mul_edgePerm_of_isDescent {e : Edge m} {w : Equiv.Perm (Fin m)}
    (h : IsDescent w e) : wgt w < wgt (w * edgePerm e) := by
  have hw := wgt_mul_edgePerm e w
  have hlt : (w e.succ).val < (w e.pos).val := h
  have hpos : (w * edgePerm e) e.pos = w e.succ := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_pos]
  have hpos' : (w * edgePerm e) e.succ = w e.pos := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_succ]
  -- from wgt_sigma * ... + B = old + A and B < A
  exact by omega

/-- A matching list of pairwise disjoint edges. -/
def DisjointEdges : List (Edge m) → Prop
  | [] => True
  | e :: l => DisjointEdges l ∧ (∀ f ∈ l, EdgeDisjoint e f)

lemma disjointEdges_tail {e : Edge m} {l : List (Edge m)}
    (h : DisjointEdges (e :: l)) : DisjointEdges l := h.1

lemma disjointEdges_head {e : Edge m} {l : List (Edge m)}
    (h : DisjointEdges (e :: l)) : ∀ f ∈ l, EdgeDisjoint e f := h.2

lemma disjointEdges_cons {e : Edge m} {l : List (Edge m)}
    (hl : DisjointEdges l) (he : ∀ f ∈ l, EdgeDisjoint e f) :
    DisjointEdges (e :: l) := ⟨hl, he⟩

lemma edgeDisjoint_of_mem_tail {e f : Edge m} {l : List (Edge m)}
    (h : DisjointEdges (e :: l)) (hf : f ∈ l) : EdgeDisjoint e f :=
  disjointEdges_head h f hf

/-- The signed cube vector generated by a matching list of edges from a base
word: successive operators `1 - T_e` where `T_e` swaps the two positions of
`e`. -/
noncomputable def cubeVec : List (Edge m) → Equiv.Perm (Fin m) → (Equiv.Perm (Fin m) → F)
  | [], w => fun σ => if σ = w then 1 else 0
  | e :: l, w => fun σ => cubeVec l w σ - cubeVec l (w * edgePerm e) σ

@[simp] lemma cubeVec_nil (w σ : Equiv.Perm (Fin m)) :
    cubeVec (F := F) [] w σ = if σ = w then 1 else 0 := rfl

@[simp] lemma cubeVec_cons (e : Edge m) (l : List (Edge m))
    (w σ : Equiv.Perm (Fin m)) :
    cubeVec (F := F) (e :: l) w σ =
      cubeVec l w σ - cubeVec l (w * edgePerm e) σ := rfl

/-- Shift of the base word by an edge that is disjoint from every edge of a
matching list: evaluating at `σ * edge` with base `w` equals evaluating at
`σ` with base `w * edge`. -/
lemma cubeVec_mul_edge_translate (l : List (Edge m)) (hl : DisjointEdges l)
    (e : Edge m) (he : ∀ f ∈ l, EdgeDisjoint e f) (w σ : Equiv.Perm (Fin m)) :
    cubeVec (F := F) l w (σ * edgePerm e) = cubeVec l (w * edgePerm e) σ := by
  induction l generalizing w σ with
  | nil =>
    simp only [cubeVec_nil]
    by_cases h : σ = w * edgePerm e
    · have h2 : σ * edgePerm e = w := by
        rw [h, mul_assoc, edgePerm_mul_self, mul_one]
      rw [if_pos h2, if_pos h]
    · have h2 : σ * edgePerm e ≠ w := by
        intro h2
        apply h
        calc σ = (σ * edgePerm e) * edgePerm e := by
                rw [mul_assoc, edgePerm_mul_self, mul_one]
          _ = w * edgePerm e := by rw [h2]
      rw [if_neg h2, if_neg h]
  | cons f rest ih =>
    obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
    have he_rest : ∀ g ∈ rest, EdgeDisjoint e g := fun g hg => he g (by simp [hg])
    have hfe : EdgeDisjoint f e := edgeDisjoint_symm (he f (by simp))
    have hcomm : edgePerm f * edgePerm e = edgePerm e * edgePerm f :=
      edgePerm_mul_comm hfe
    simp only [cubeVec_cons]
    rw [ih hrest he_rest w σ, ih hrest he_rest (w * edgePerm f) σ]
    have hbase : (w * edgePerm f) * edgePerm e = (w * edgePerm e) * edgePerm f := by
      rw [mul_assoc, mul_assoc, hcomm]
    rw [hbase]

/-- A nonzero coefficient of a cube vector forces the word to agree with the
base word outside the union of the edge positions. -/
lemma cubeVec_support_fixed_outside (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hne : cubeVec (F := F) l w σ ≠ 0) :
    ∀ i : Fin m, (∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ) → σ i = w i := by
  induction l generalizing w σ with
  | nil =>
    simp only [cubeVec_nil] at hne
    have hσw : σ = w := by
      by_contra h
      simp only [if_neg h] at hne
      exact hne rfl
    intro i _
    rw [hσw]
  | cons f rest ih =>
    obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
    simp only [cubeVec_cons] at hne
    intro i hi
    by_cases hA : cubeVec (F := F) rest w σ = 0
    · by_cases hB : cubeVec (F := F) rest (w * edgePerm f) σ = 0
      · exact absurd (by rw [hA, hB, sub_zero]) hne
      · have hfix := ih hrest (w * edgePerm f) σ hB i (by
          intro e he
          exact hi e (by simp [he]))
        have hfi : i ≠ f.pos ∧ i ≠ f.succ := by
          constructor
          · intro h; exact (hi f (by simp)).1 h
          · intro h; exact (hi f (by simp)).2 h
        have hwfix : (w * edgePerm f) i = w i := by
          rw [Equiv.Perm.mul_apply]
          exact congrArg w (edgePerm_apply_of_ne f hfi.1 hfi.2)
        rw [hfix, hwfix]
    · have hfix := ih hrest w σ hA i (by
        intro e he
        exact hi e (by simp [he]))
      exact hfix

/-- The cube vector with base word `w` has coefficient `1` at `w`. -/
lemma cubeVec_base (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) : cubeVec (F := F) l w w = 1 := by
  induction l generalizing w with
  | nil =>
    rw [cubeVec_nil, if_pos rfl]
  | cons f rest ih =>
    obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
    simp only [cubeVec_cons]
    rw [ih hrest w]
    have hzero : cubeVec (F := F) rest (w * edgePerm f) w = 0 := by
      by_contra hne
      have hposmem : ∀ e ∈ rest, f.pos ≠ e.pos ∧ f.pos ≠ e.succ := by
        intro e he
        constructor
        · exact edgeDisjoint_pos_ne (hfrest e he)
        · exact edgeDisjoint_pos_ne_succ (hfrest e he)
      have hfix := cubeVec_support_fixed_outside rest hrest (w * edgePerm f) w hne
        f.pos hposmem
      have hval : (w * edgePerm f) f.pos = w f.succ := by
        rw [Equiv.Perm.mul_apply, edgePerm_apply_pos]
      rw [hval] at hfix
      exact Edge.pos_ne_succ f (w.injective hfix)
    rw [hzero, sub_zero]

/-- The edge-permutation applied to a word that has a descent at that edge
strictly increases the position weight. -/
lemma isDescent_mul_edgePerm {e : Edge m} {w : Equiv.Perm (Fin m)}
    (h : IsDescent w e) : wgt w < wgt (w * edgePerm e) := by
  have hw := wgt_mul_edgePerm e w
  have hlt : (w e.succ).val < (w e.pos).val := h
  have hsum : wgt (w * edgePerm e) + (w e.succ).val =
      wgt w + (w e.pos).val := hw
  exact by omega

lemma isDescent_mul_edgePerm_other {e f : Edge m} {w : Equiv.Perm (Fin m)}
    (hef : EdgeDisjoint e f) (h : IsDescent w f) :
    IsDescent (w * edgePerm e) f := by
  have hpos : (w * edgePerm e) f.pos = w f.pos := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg w (edgePerm_apply_of_ne e
      (edgeDisjoint_pos_ne (edgeDisjoint_symm hef))
      (Ne.symm (edgeDisjoint_succ_ne_pos hef)))
  have hsucc : (w * edgePerm e) f.succ = w f.succ := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg w (edgePerm_apply_of_ne e
      (Ne.symm (edgeDisjoint_pos_ne_succ hef))
      (Ne.symm (edgeDisjoint_succ_ne_succ hef)))
  rw [IsDescent, hpos, hsucc]
  exact h

/-- All edges of a list are descents of a word. -/
def AllDescents (w : Equiv.Perm (Fin m)) (l : List (Edge m)) : Prop :=
  ∀ e ∈ l, IsDescent w e

/-- Support bound: a cube built on a matching of descents of `w` is supported
on words of position weight at least `wgt w`, with equality only at `w`. -/
lemma cubeVec_support_wgt (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hd : AllDescents w l)
    (hne : cubeVec (F := F) l w σ ≠ 0) :
    wgt w ≤ wgt σ ∧ (wgt σ = wgt w → σ = w) := by
  induction l generalizing w σ with
  | nil =>
    simp only [cubeVec_nil] at hne
    have hσw : σ = w := by
      by_contra h
      simp only [if_neg h] at hne
      exact hne rfl
    subst hσw
    exact ⟨le_rfl, fun _ => rfl⟩
  | cons f rest ih =>
    obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
    have hdf : IsDescent w f := hd f (by simp)
    have hdrest : AllDescents w rest := fun e he => hd e (by simp [he])
    have hdwf : AllDescents (w * edgePerm f) rest := by
      intro e he
      exact isDescent_mul_edgePerm_other (hfrest e he) (hdrest e he)
    simp only [cubeVec_cons] at hne
    by_cases hA : cubeVec (F := F) rest w σ = 0
    · by_cases hB : cubeVec (F := F) rest (w * edgePerm f) σ = 0
      · exact absurd (by rw [hA, hB, sub_zero]) hne
      · have hBinfo := ih hrest (w * edgePerm f) σ hdwf hB
        have hlt : wgt w < wgt (w * edgePerm f) := isDescent_mul_edgePerm hdf
        exact ⟨le_trans (le_of_lt hlt) hBinfo.1,
          fun heq => absurd (lt_of_lt_of_le hlt (heq ▸ hBinfo.1)) (lt_irrefl _)⟩
    · have hAinfo := ih hrest w σ hdrest hA
      exact hAinfo


/-- The two possible orientations of the labels at one cube edge. -/
def PairOrientation (w σ : Equiv.Perm (Fin m)) (e : Edge m) : Prop :=
  (σ e.pos = w e.pos ∧ σ e.succ = w e.succ) ∨
    (σ e.pos = w e.succ ∧ σ e.succ = w e.pos)

/-- Transport an orientation statement through a base-word edge disjoint from
its edge index. -/
lemma pairOrientation_mul_edge {w σ : Equiv.Perm (Fin m)} {f e : Edge m}
    (h : EdgeDisjoint f e) (hor : PairOrientation (w * edgePerm f) σ e) :
    PairOrientation w σ e := by
  have hp : (w * edgePerm f) e.pos = w e.pos := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne f
      (Ne.symm (edgeDisjoint_pos_ne h)) (Ne.symm (edgeDisjoint_succ_ne_pos h))]
  have hs : (w * edgePerm f) e.succ = w e.succ := by
    rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne f
      (Ne.symm (edgeDisjoint_pos_ne_succ h)) (Ne.symm (edgeDisjoint_succ_ne_succ h))]
  unfold PairOrientation at hor ⊢
  rw [hp, hs] at hor
  exact hor

/-- Every nonzero word of a cube has, at every cube edge, one of the two
orientations of that edge in the base word. -/
lemma cubeVec_support_pairOrientation (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hne : cubeVec (F := F) l w σ ≠ 0) :
    ∀ e ∈ l, PairOrientation w σ e := by
  induction l generalizing w σ with
  | nil => intro e he; simp at he
  | cons f rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
      simp only [cubeVec_cons] at hne
      have hfpos : ∀ e ∈ rest, f.pos ≠ e.pos ∧ f.pos ≠ e.succ := by
        intro e he
        exact ⟨edgeDisjoint_pos_ne (hfrest e he), edgeDisjoint_pos_ne_succ (hfrest e he)⟩
      have hfsucc : ∀ e ∈ rest, f.succ ≠ e.pos ∧ f.succ ≠ e.succ := by
        intro e he
        exact ⟨edgeDisjoint_succ_ne_pos (hfrest e he), edgeDisjoint_succ_ne_succ (hfrest e he)⟩
      by_cases hA : cubeVec (F := F) rest w σ = 0
      · by_cases hB : cubeVec (F := F) rest (w * edgePerm f) σ = 0
        · exact absurd (by rw [hA, hB, sub_zero]) hne
        · have hor := ih hrest (w * edgePerm f) σ hB
          intro e he
          simp only [List.mem_cons] at he
          rcases he with hef | he
          · subst e
            right
            have hp := cubeVec_support_fixed_outside rest hrest (w * edgePerm f) σ hB
              f.pos hfpos
            have hs := cubeVec_support_fixed_outside rest hrest (w * edgePerm f) σ hB
              f.succ hfsucc
            rw [Equiv.Perm.mul_apply, edgePerm_apply_pos] at hp
            rw [Equiv.Perm.mul_apply, edgePerm_apply_succ] at hs
            exact ⟨hp, hs⟩
          · exact pairOrientation_mul_edge (hfrest e he) (hor e he)
      · have hor := ih hrest w σ hA
        intro e he
        simp only [List.mem_cons] at he
        rcases he with hef | he
        · subst e
          left
          have hp := cubeVec_support_fixed_outside rest hrest w σ hA f.pos hfpos
          have hs := cubeVec_support_fixed_outside rest hrest w σ hA f.succ hfsucc
          exact ⟨hp, hs⟩
        · exact hor e he


/-- A retained label set meets at least one label of every cube edge. -/
def EdgeCover {m : ℕ} (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) : Prop :=
  ∀ e ∈ l, w e.pos ∈ U ∨ w e.succ ∈ U

/-- A nonzero cube word in the base staircase block is the base word, provided
that the retained set meets every cube edge. -/
lemma cubeVec_support_eq_of_sameBlock (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hne : cubeVec (F := F) l w σ ≠ 0)
    (U : Finset (Fin m)) (hcover : EdgeCover l w U)
    (hsame : SameBlock U w σ) : σ = w := by
  have hor := cubeVec_support_pairOrientation l hl w σ hne
  have hunflip : ∀ e ∈ l, σ e.pos = w e.pos ∧ σ e.succ = w e.succ := by
    intro e he
    rcases hor e he with h | h
    · exact h
    · exfalso
      have hw := Zpd.PaperM2.StaircasePencil.before_next U w e.pos e.lt
      have hτ := Zpd.PaperM2.StaircasePencil.before_next U σ e.pos e.lt
      change before U w (w e.succ) = _ at hw
      change before U σ (σ e.succ) = _ at hτ
      rw [h.1, h.2] at hτ
      have hk := sameBlock_iff_blockKey.mp hsame
      have hkpos := congrFun hk (w e.pos)
      have hksucc := congrFun hk (w e.succ)
      have hc := hcover e he
      by_cases ha : w e.pos ∈ U <;> by_cases hb : w e.succ ∈ U
      · simp only [Zpd.PaperM2.StaircasePencil.step, ha, hb, ↓reduceIte] at hw hτ
        exact by omega
      · simp only [Zpd.PaperM2.StaircasePencil.step, ha, hb, ↓reduceIte] at hw hτ
        exact by omega
      · simp only [Zpd.PaperM2.StaircasePencil.step, ha, hb, ↓reduceIte] at hw hτ
        exact by omega
      · exact (hc.elim ha hb).elim
  apply Equiv.ext
  intro i
  by_cases hi : ∃ e ∈ l, i = e.pos ∨ i = e.succ
  · obtain ⟨e, he, hipos | hisucc⟩ := hi
    · rw [hipos]
      exact (hunflip e he).1
    · rw [hisucc]
      exact (hunflip e he).2
  · apply cubeVec_support_fixed_outside l hl w σ hne
    intro e he
    constructor
    · intro hipos
      apply hi
      exact ⟨e, he, Or.inl hipos⟩
    · intro hisucc
      apply hi
      exact ⟨e, he, Or.inr hisucc⟩

/-- If only the base word of a block can carry a nonzero coefficient, the
block sum is the coefficient at the base word. -/
lemma partSum_eq_base_of_support_unique {α : Equiv.Perm (Fin m) → F}
    {U : Finset (Fin m)} {w : Equiv.Perm (Fin m)}
    (h : ∀ σ : Equiv.Perm (Fin m), SameBlock U w σ → α σ ≠ 0 → σ = w) :
    partSum α U w = α w := by
  unfold partSum
  rw [Finset.sum_eq_single w]
  · intro σ hσ hne
    apply by_contra
    intro hα
    exact hne (h σ (Finset.mem_filter.mp hσ).2 hα)
  · intro hw
    exfalso
    apply hw
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ w, sameBlock_refl U w⟩

/-- The base block of a covered cube has sum `1` over every field. -/
lemma partSum_cubeVec_eq_one_of_edgeCover (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U) :
    partSum (cubeVec (F := F) l w) U w = 1 := by
  rw [partSum_eq_base_of_support_unique]
  · exact cubeVec_base l hl w
  · intro σ hsame hne
    exact cubeVec_support_eq_of_sameBlock l hl w σ hne U hcover hsame

/-- Every covered cube is detected at its base word. -/
lemma detected_cubeVec_of_edgeCover (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U) :
    Detected (cubeVec (F := F) l w) U := by
  refine ⟨w, ?_⟩
  rw [partSum_cubeVec_eq_one_of_edgeCover l hl w U hcover]
  exact one_ne_zero

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

/-- `before` is unchanged when all retained inverse positions and the tested
position agree. -/
lemma before_eq_of_symm_eq {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    {j k : Fin m} (hU : ∀ u ∈ U, τ.symm u = σ.symm u)
    (hj : τ.symm j = σ.symm k) : before U τ j = before U σ k := by
  unfold before
  congr 1
  ext u
  by_cases hu : u ∈ U
  · simp only [Finset.mem_filter, hu, hU u hu, hj]
  · simp only [Finset.mem_filter, hu, false_and]

/-- Swapping two adjacent positions with labels outside `U` preserves every
`U`-staircase block. -/
lemma sameBlock_mul_edgePerm_of_outside {w : Equiv.Perm (Fin m)}
    {U : Finset (Fin m)} (e : Edge m)
    (hpos : w e.pos ∉ U) (hsucc : w e.succ ∉ U) :
    SameBlock U w (w * edgePerm e) := by
  have hU : ∀ u ∈ U, (w * edgePerm e).symm u = w.symm u := by
    intro u hu
    have hupos : w.symm u ≠ e.pos := by
      intro heq
      have hv := congrArg w heq
      rw [Equiv.apply_symm_apply] at hv
      exact hpos (hv ▸ hu)
    have husucc : w.symm u ≠ e.succ := by
      intro heq
      have hv := congrArg w heq
      rw [Equiv.apply_symm_apply] at hv
      exact hsucc (hv ▸ hu)
    change edgePerm e (w.symm u) = w.symm u
    exact edgePerm_apply_of_ne e hupos husucc
  rw [sameBlock_iff_blockKey]
  funext j
  by_cases hjpos : j = w e.pos
  · subst j
    have hposSymm : (w * edgePerm e).symm (w e.pos) = w.symm (w e.succ) := by
      apply (w * edgePerm e).injective
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply, edgePerm_apply_succ]
    have hnext := Zpd.PaperM2.StaircasePencil.before_next U w e.pos e.lt
    change before U w (w e.succ) = _ at hnext
    simp only [Zpd.PaperM2.StaircasePencil.step, hpos, ↓reduceIte, Nat.add_zero] at hnext
    exact hnext.symm.trans (before_eq_of_symm_eq hU hposSymm).symm
  · by_cases hjsucc : j = w e.succ
    · subst j
      have hsuccSymm : (w * edgePerm e).symm (w e.succ) = w.symm (w e.pos) := by
        apply (w * edgePerm e).injective
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
          Equiv.Perm.mul_apply, edgePerm_apply_pos]
      have hnext := Zpd.PaperM2.StaircasePencil.before_next U w e.pos e.lt
      change before U w (w e.succ) = _ at hnext
      simp only [Zpd.PaperM2.StaircasePencil.step, hpos, ↓reduceIte, Nat.add_zero] at hnext
      exact hnext.trans (before_eq_of_symm_eq hU hsuccSymm).symm
    · have hj : (w * edgePerm e).symm j = w.symm j := by
        change edgePerm e (w.symm j) = w.symm j
        apply edgePerm_apply_of_ne
        · intro heq
          apply hjpos
          have hv := congrArg w heq
          rw [Equiv.apply_symm_apply] at hv
          exact hv
        · intro heq
          apply hjsucc
          have hv := congrArg w heq
          rw [Equiv.apply_symm_apply] at hv
          exact hv
      exact (before_eq_of_symm_eq hU hj).symm

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- Right multiplication by a cube edge negates that cube's coefficients. -/
lemma cubeVec_mul_edge_eq_neg (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (f : Edge m) (hf : f ∈ l) :
    cubeVec (F := F) l w (σ * edgePerm f) = -cubeVec (F := F) l w σ := by
  induction l generalizing w σ f with
  | nil => simp at hf
  | cons e rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint e g := hl
      simp only [List.mem_cons] at hf
      rcases hf with hef | hf
      · subst f
        simp only [cubeVec_cons]
        rw [cubeVec_mul_edge_translate rest hrest e hfrest w σ,
          cubeVec_mul_edge_translate rest hrest e hfrest (w * edgePerm e) σ]
        have hbase : (w * edgePerm e) * edgePerm e = w := by
          rw [mul_assoc, edgePerm_mul_self, mul_one]
        rw [hbase]
        ring
      · simp only [cubeVec_cons]
        rw [ih hrest w σ f hf, ih hrest (w * edgePerm e) σ f hf]
        ring

/-- Flip a word at an edge exactly when both edge labels are outside `U`. -/
def outsideFlip {m : ℕ} (U : Finset (Fin m)) (e : Edge m)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  if τ e.pos ∉ U ∧ τ e.succ ∉ U then τ * edgePerm e else τ

/-- `outsideFlip` is involutive because its eligibility is preserved by the
edge transposition. -/
lemma outsideFlip_involutive {m : ℕ} (U : Finset (Fin m)) (e : Edge m)
    (τ : Equiv.Perm (Fin m)) : outsideFlip U e (outsideFlip U e τ) = τ := by
  by_cases h : τ e.pos ∉ U ∧ τ e.succ ∉ U
  · have h' : (τ * edgePerm e) e.pos ∉ U ∧ (τ * edgePerm e) e.succ ∉ U := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        edgePerm_apply_pos, edgePerm_apply_succ]
      exact ⟨h.2, h.1⟩
    have hval : outsideFlip U e τ = τ * edgePerm e := by rw [outsideFlip, if_pos h]
    calc
      outsideFlip U e (outsideFlip U e τ) = outsideFlip U e (τ * edgePerm e) := by rw [hval]
      _ = (τ * edgePerm e) * edgePerm e := by rw [outsideFlip, if_pos h']
      _ = τ := by rw [mul_assoc, edgePerm_mul_self, mul_one]
  · have heq : outsideFlip U e τ = τ := by rw [outsideFlip, if_neg h]
    rw [heq]
    exact heq

/-- `outsideFlip` preserves every block containing the original word. -/
lemma sameBlock_outsideFlip {m : ℕ} {U : Finset (Fin m)}
    {w τ : Equiv.Perm (Fin m)} (e : Edge m) (hsame : SameBlock U w τ) :
    SameBlock U w (outsideFlip U e τ) := by
  by_cases h : τ e.pos ∉ U ∧ τ e.succ ∉ U
  · rw [outsideFlip, if_pos h]
    exact sameBlock_trans hsame (sameBlock_mul_edgePerm_of_outside e h.1 h.2)
  · rw [outsideFlip, if_neg h]
    exact hsame

/-- A nonzero word of a cube with a missed edge has both labels of that edge
outside the retained set. -/
lemma outside_of_cubeVec_support_of_missing (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hne : cubeVec (F := F) l w σ ≠ 0)
    (U : Finset (Fin m)) (f : Edge m) (hf : f ∈ l)
    (hmiss : w f.pos ∉ U ∧ w f.succ ∉ U) : σ f.pos ∉ U ∧ σ f.succ ∉ U := by
  rcases cubeVec_support_pairOrientation l hl w σ hne f hf with h | h
  · rw [h.1, h.2]
    exact hmiss
  · rw [h.1, h.2]
    exact ⟨hmiss.2, hmiss.1⟩

/-- Right multiplication by a nontrivial edge changes every word. -/
lemma mul_edgePerm_ne_self (τ : Equiv.Perm (Fin m)) (e : Edge m) :
    τ * edgePerm e ≠ τ := by
  intro heq
  have hp := congrArg (fun ρ : Equiv.Perm (Fin m) => ρ e.pos) heq
  simp only [Equiv.Perm.mul_apply, edgePerm_apply_pos] at hp
  have h := τ.injective hp
  exact Edge.pos_ne_succ e h.symm

/-- If a cube misses an edge, all of its staircase block sums vanish. -/
lemma partSum_cubeVec_eq_zero_of_missing (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (f : Edge m) (hf : f ∈ l)
    (hmiss : w f.pos ∉ U ∧ w f.succ ∉ U) (σ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) l w) U σ = 0 := by
  unfold partSum
  apply Finset.sum_involution (fun τ _ => outsideFlip U f τ)
  · intro τ hτ
    by_cases h : τ f.pos ∉ U ∧ τ f.succ ∉ U
    · rw [outsideFlip, if_pos h, cubeVec_mul_edge_eq_neg l hl w τ f hf]
      exact add_neg_cancel (cubeVec (F := F) l w τ)
    · have hz : cubeVec (F := F) l w τ = 0 := by
        by_contra hne
        exact h (outside_of_cubeVec_support_of_missing l hl w τ hne U f hf hmiss)
      rw [outsideFlip, if_neg h, hz, zero_add]
  · intro τ hτ hne
    rw [outsideFlip, if_pos (outside_of_cubeVec_support_of_missing l hl w τ hne U f hf hmiss)]
    exact mul_edgePerm_ne_self τ f
  · intro τ hτ
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ (outsideFlip U f τ), sameBlock_outsideFlip f (Finset.mem_filter.mp hτ).2⟩
  · intro τ hτ
    exact outsideFlip_involutive U f τ

/-- A cube is detected exactly by retained sets meeting every edge. -/
theorem detected_cubeVec_iff_edgeCover (l : List (Edge m)) (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) :
    Detected (cubeVec (F := F) l w) U ↔ EdgeCover l w U := by
  constructor
  · intro hdet
    intro f hf
    by_contra hcover
    push Not at hcover
    obtain ⟨σ, hσ⟩ := hdet
    rw [partSum_cubeVec_eq_zero_of_missing l hl w U f hf hcover σ] at hσ
    exact hσ rfl
  · exact detected_cubeVec_of_edgeCover l hl w U

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- Positions grouped into disjoint labelled slots. -/
structure SlotPositions (m q : ℕ) where
  left : Fin q → Fin m
  right : Fin q → Fin m
  complete : ∀ p : Fin m, (∃ i, p = left i) ∨ (∃ i, p = right i)
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  left_ne_right : ∀ i j, left i ≠ right j

/-- Exactly one label of a slot is retained. -/
def SlotTransversal {m q : ℕ} (s : SlotPositions m q)
    (v : Equiv.Perm (Fin m)) (T : Finset (Fin m)) : Prop :=
  ∀ i, (v (s.left i) ∈ T ∧ v (s.right i) ∉ T) ∨
    (v (s.left i) ∉ T ∧ v (s.right i) ∈ T)

/-- Gap ranks of a transversal slot word. -/
def SlotProfile {m q : ℕ} (s : SlotPositions m q)
    (v : Equiv.Perm (Fin m)) (T : Finset (Fin m)) : Prop :=
  (∀ i, before T v (v (s.left i)) = i.val) ∧
    (∀ i, before T v (v (s.right i)) =
      i.val + if v (s.left i) ∈ T then 1 else 0)

/-- The special private profile: retained labels come first in every slot and
outside labels have consecutive distinct gap ranks. -/
def SlotPrivate {m q : ℕ} (s : SlotPositions m q)
    (w : Equiv.Perm (Fin m)) (T : Finset (Fin m)) : Prop :=
  (∀ i, w (s.left i) ∈ T ∧ w (s.right i) ∉ T) ∧
    (∀ i, before T w (w (s.left i)) = i.val) ∧
    (∀ i, before T w (w (s.right i)) = i.val + 1)

/-- Equality on one slot of two words. -/
def SlotEq {m q : ℕ} (s : SlotPositions m q)
    (w v : Equiv.Perm (Fin m)) (i : Fin q) : Prop :=
  v (s.left i) = w (s.left i) ∧ v (s.right i) = w (s.right i)

/-- An outside label of a private word is the right label of a unique slot. -/
lemma exists_slot_right_of_private_of_notMem {s : SlotPositions m q}
    {w : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (hp : SlotPrivate s w T) {x : Fin m} (hx : x ∉ T) :
    ∃ i, x = w (s.right i) := by
  obtain ⟨p, rfl⟩ := w.surjective x
  rcases s.complete p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (hx (hp.1 i).1).elim
  · exact ⟨i, rfl⟩

/-- Distinct outside labels of a private word have distinct gap ranks. -/
lemma outside_eq_of_private_of_before_eq {s : SlotPositions m q}
    {w : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (hp : SlotPrivate s w T) {x y : Fin m} (hx : x ∉ T) (hy : y ∉ T)
    (hb : before T w x = before T w y) : x = y := by
  obtain ⟨i, rfl⟩ := exists_slot_right_of_private_of_notMem hp hx
  obtain ⟨j, rfl⟩ := exists_slot_right_of_private_of_notMem hp hy
  rw [hp.2.2 i, hp.2.2 j] at hb
  have hij : i = j := by
    apply Fin.ext
    have hnat : i.val + 1 = j.val + 1 := hb
    exact Nat.add_right_cancel hnat
  rw [hij]

/-- Gap ranks are injective on retained labels of any word. -/
lemma eq_of_before_eq_of_mem_of_mem {w : Equiv.Perm (Fin m)}
    {T : Finset (Fin m)} {x y : Fin m} (hx : x ∈ T) (hy : y ∈ T)
    (hb : before T w x = before T w y) : x = y := by
  rcases lt_trichotomy (w.symm x).val (w.symm y).val with h | h | h
  · have hlt := before_lt_of_lt hx hy h
    have hfalse : before T w x < before T w x := by omega
    exact (Nat.lt_irrefl _ hfalse).elim
  · exact w.symm.injective (Fin.ext h)
  · have hlt := before_lt_of_lt hy hx h
    have hfalse : before T w y < before T w y := by omega
    exact (Nat.lt_irrefl _ hfalse).elim

/-- A private word and a transversal slot word in its staircase block are
identical.  The proof proceeds by strong induction on the slot index: an
outside-first slot would reuse the preceding slot's outside label. -/
lemma eq_of_sameBlock_slotPrivate {s : SlotPositions m q}
    {w v : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (hp : SlotPrivate s w T) (hv : SlotTransversal s v T)
    (hvp : SlotProfile s v T) (hsame : SameBlock T w v) : v = w := by
  have hk := sameBlock_iff_blockKey.mp hsame
  have main : ∀ n : ℕ, ∀ i : Fin q, i.val = n → SlotEq s w v i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        by_cases hleft : v (s.left i) ∈ T
        · have hleftEq : v (s.left i) = w (s.left i) := by
            apply eq_of_before_eq_of_mem_of_mem hleft (hp.1 i).1
            calc
              before T w (v (s.left i)) = before T v (v (s.left i)) := congrFun hk _
              _ = i.val := hvp.1 i
              _ = before T w (w (s.left i)) := (hp.2.1 i).symm
          have hright : v (s.right i) ∉ T := by
            rcases hv i with h | h
            · exact h.2
            · exact (h.1 hleft).elim
          have hrightEq : v (s.right i) = w (s.right i) := by
            apply outside_eq_of_private_of_before_eq hp hright (hp.1 i).2
            calc
              before T w (v (s.right i)) = before T v (v (s.right i)) := congrFun hk _
              _ = i.val + 1 := by rw [hvp.2 i, if_pos hleft]
              _ = before T w (w (s.right i)) := (hp.2.2 i).symm
          exact ⟨hleftEq, hrightEq⟩
        · obtain ⟨j, hj⟩ := exists_slot_right_of_private_of_notMem hp hleft
          have hbefore : j.val + 1 = i.val := by
            calc
              j.val + 1 = before T w (w (s.right j)) := (hp.2.2 j).symm
              _ = before T w (v (s.left i)) := by rw [← hj]
              _ = before T v (v (s.left i)) := congrFun hk _
              _ = i.val := hvp.1 i
          have hjlt : j.val < n := by omega
          have hprev := ih j.val hjlt j rfl
          have hdup : v (s.left i) = v (s.right j) := by
            rw [hj, hprev.2]
          have hpos := v.injective hdup
          exact (s.left_ne_right i j hpos).elim
  apply Equiv.ext
  intro p
  rcases s.complete p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (main i.val i rfl).1
  · exact (main i.val i rfl).2

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

variable {m q : ℕ} {F : Type*} [Field F]

/-- The left position `2*i` of the `i`th consecutive top slot. -/
def topLeft (i : Fin q) : Fin (2 * q) := ⟨2 * i.val, by omega⟩

/-- The right position `2*i+1` of the `i`th consecutive top slot. -/
def topRight (i : Fin q) : Fin (2 * q) := ⟨2 * i.val + 1, by omega⟩

/-- Consecutive slots cover every position of `Fin (2*q)`. -/
def topSlots (q : ℕ) : SlotPositions (2 * q) q where
  left := topLeft
  right := topRight
  complete := by
    intro p
    by_cases hp : p.val % 2 = 0
    · left
      refine ⟨⟨p.val / 2, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [topLeft]
      exact by omega
    · right
      refine ⟨⟨p.val / 2, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [topRight]
      exact by omega
  left_inj := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [topLeft] at hv
    exact by omega
  right_inj := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [topRight] at hv
    exact by omega
  left_ne_right := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only [topLeft, topRight] at hv
    exact by omega

/-- `before` vanishes at the first position of any nonempty word. -/
lemma before_at_zero {m : ℕ} (hm : 0 < m) (T : Finset (Fin m))
    (v : Equiv.Perm (Fin m)) (z : Fin m) (hz : z.val = 0) : before T v (v z) = 0 := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
      have hz0 : z = 0 := Fin.ext hz
      rw [hz0]
      exact before_first T v

/-- The consecutive top slots have the expected transversal gap profile. -/
lemma slotProfile_topSlots {q : ℕ} (v : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (hv : SlotTransversal (topSlots q) v T) :
    SlotProfile (topSlots q) v T := by
  have main : ∀ n : ℕ, ∀ i : Fin q, i.val = n →
      before T v (v (topLeft i)) = i.val ∧
        before T v (v (topRight i)) = i.val + if v (topLeft i) ∈ T then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        have hleft : before T v (v (topLeft i)) = i.val := by
          by_cases hz : i.val = 0
          · calc
              before T v (v (topLeft i)) = 0 := before_at_zero (by omega) T v (topLeft i) (by
                simp only [topLeft]
                omega)
              _ = i.val := hz.symm
          · let j : Fin q := ⟨i.val - 1, by omega⟩
            have hprev := ih (i.val - 1) (by omega) j rfl
            have hlt : (topRight j).val + 1 < 2 * q := by
              simp only [topRight, j]
              exact by omega
            have hn := before_next T v (topRight j) hlt
            have hpos : (⟨(topRight j).val + 1, hlt⟩ : Fin (2 * q)) = topLeft i := by
              apply Fin.ext
              simp only [topRight, topLeft, j]
              exact by omega
            rw [hpos] at hn
            rcases hv j with hj | hj
            · change v (topLeft j) ∈ T ∧ v (topRight j) ∉ T at hj
              rw [hprev.2, if_pos hj.1] at hn
              simp only [step, hj.2, ↓reduceIte, Nat.add_zero] at hn
              have hji : j.val + 1 = i.val := by
                simp only [j]
                exact by omega
              rw [hji] at hn
              exact hn
            · change v (topLeft j) ∉ T ∧ v (topRight j) ∈ T at hj
              rw [hprev.2, if_neg hj.1] at hn
              simp only [step, hj.2, ↓reduceIte] at hn
              have hfinal : before T v (v (topLeft i)) = i.val := by
                simp only [j] at hn
                have hclose : before T v (v (topLeft i)) = i.val := by omega
                exact hclose
              exact hfinal
        have hright : before T v (v (topRight i)) =
            i.val + if v (topLeft i) ∈ T then 1 else 0 := by
          have hn := before_next T v (topLeft i) (topRight i).isLt
          change before T v (v (topRight i)) =
            before T v (v (topLeft i)) + step T (v (topLeft i)) at hn
          rw [hleft] at hn
          by_cases hiT : v (topLeft i) ∈ T
          · simp only [step, hiT, ↓reduceIte] at hn
            rw [if_pos hiT]
            exact hn
          · simp only [step, hiT, ↓reduceIte, Nat.add_zero] at hn
            rw [if_neg hiT]
            exact hn
        exact ⟨hleft, hright⟩
  exact ⟨fun i => (main i.val i rfl).1, fun i => (main i.val i rfl).2⟩

/-- The selected retained label of a slot. -/
def slotChoice {m q : ℕ} (s : SlotPositions m q)
    (v : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (i : Fin q) : Fin m :=
  if v (s.left i) ∈ T then v (s.left i) else v (s.right i)

/-- Slot choices are injective because all slot positions are disjoint. -/
lemma slotChoice_injective {s : SlotPositions m q}
    (v : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    Function.Injective (slotChoice s v T) := by
  intro i j h
  unfold slotChoice at h
  by_cases hi : v (s.left i) ∈ T <;> by_cases hj : v (s.left j) ∈ T
  · simp only [hi, hj, ↓reduceIte] at h
    exact s.left_inj (v.injective h)
  · simp only [hi, hj, ↓reduceIte] at h
    exact (s.left_ne_right i j (v.injective h)).elim
  · simp only [hi, hj, ↓reduceIte] at h
    exact (s.left_ne_right j i (v.injective h.symm)).elim
  · simp only [hi, hj, ↓reduceIte] at h
    exact s.right_inj (v.injective h)

/-- A `q`-set meeting every one of `q` disjoint slots is a transversal. -/
lemma slotTransversal_of_card_eq_and_cover {s : SlotPositions m q}
    (v : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (hT : T.card = q)
    (hcover : ∀ i, v (s.left i) ∈ T ∨ v (s.right i) ∈ T) :
    SlotTransversal s v T := by
  let r := slotChoice s v T
  let R := Finset.univ.image r
  have hrmem : ∀ i, r i ∈ T := by
    intro i
    unfold r slotChoice
    by_cases hi : v (s.left i) ∈ T
    · rw [if_pos hi]
      exact hi
    · rw [if_neg hi]
      exact (hcover i).resolve_left hi
  have hRcard : R.card = q := by
    change (Finset.univ.image r).card = q
    rw [Finset.card_image_of_injective _ (slotChoice_injective v T),
      Finset.card_univ, Fintype.card_fin]
  have hRsub : R ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hrmem i
  intro i
  by_cases hil : v (s.left i) ∈ T
  · by_cases hir : v (s.right i) ∈ T
    · have hnot : v (s.right i) ∉ R := by
        intro hmem
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
        unfold r slotChoice at heq
        by_cases hjT : v (s.left j) ∈ T
        · simp only [hjT, ↓reduceIte] at heq
          have hpos := v.injective heq
          exact s.left_ne_right j i hpos
        · simp only [hjT, ↓reduceIte] at heq
          have hpos := v.injective heq
          have hji : j = i := s.right_inj hpos
          subst j
          exact hjT hil
      have hcard : q + 1 ≤ T.card := by
        have hins : insert (v (s.right i)) R ⊆ T := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hir
          · exact hRsub hx
        have hle := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hnot, hRcard] at hle
        exact hle
      have hfalse : q + 1 ≤ q := by omega
      exact (Nat.not_succ_le_self q hfalse).elim
    · exact Or.inl ⟨hil, hir⟩
  · exact Or.inr ⟨hil, (hcover i).resolve_left hil⟩

/-- A profile with retained-first orientation is private. -/
lemma slotPrivate_of_slotProfile {s : SlotPositions m q}
    {w : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (hp : SlotProfile s w T)
    (hmem : ∀ i, w (s.left i) ∈ T ∧ w (s.right i) ∉ T) : SlotPrivate s w T := by
  refine ⟨hmem, hp.1, ?_⟩
  intro i
  rw [hp.2 i, if_pos (hmem i).1]

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- Flipping the base word at one of a cube's edges negates the whole cube. -/
lemma cubeVec_base_edge_eq_neg (l : List (Edge m)) (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (f : Edge m) (hf : f ∈ l) :
    cubeVec (F := F) l (w * edgePerm f) σ = -cubeVec (F := F) l w σ := by
  induction l generalizing w σ f with
  | nil => simp at hf
  | cons e rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint e g := hl
      simp only [List.mem_cons] at hf
      rcases hf with hef | hf
      · subst f
        simp only [cubeVec_cons]
        have hbase : (w * edgePerm e) * edgePerm e = w := by
          rw [mul_assoc, edgePerm_mul_self, mul_one]
        rw [hbase]
        ring
      · simp only [cubeVec_cons]
        rw [ih hrest w σ f hf]
        have hbase : (w * edgePerm f) * edgePerm e = (w * edgePerm e) * edgePerm f := by
          rw [mul_assoc, mul_assoc, edgePerm_mul_comm (edgeDisjoint_symm (hfrest f hf))]
        rw [hbase, ih hrest (w * edgePerm e) σ f hf]
        ring

/-- Construct a retained-first base by flipping exactly the required edges,
while keeping `w` fixed as the word determining the flip choices. -/
def privateWord {m : ℕ} : (l : List (Edge m)) →
    (w B : Equiv.Perm (Fin m)) → (T : Finset (Fin m)) → Equiv.Perm (Fin m)
  | [], _, B, _ => B
  | e :: rest, w, B, T =>
      privateWord rest w (if w e.pos ∈ T then B else B * edgePerm e) T

/-- The private-word construction commutes with a disjoint edge flip. -/
lemma privateWord_mul_edge (l : List (Edge m)) (hl : DisjointEdges l)
    (w B : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (f : Edge m)
    (hf : ∀ e ∈ l, EdgeDisjoint e f) :
    privateWord l w (B * edgePerm f) T = privateWord l w B T * edgePerm f := by
  induction l generalizing w B with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint e g := hl
      have hef : EdgeDisjoint e f := hf e (by simp)
      have hcomm : (B * edgePerm f) * edgePerm e = (B * edgePerm e) * edgePerm f := by
        rw [mul_assoc, mul_assoc, edgePerm_mul_comm hef]
      by_cases h : w e.pos ∈ T
      · simp only [privateWord, h, ↓reduceIte]
        exact ih hrest w B (fun g hg => hf g (by simp [hg]))
      · simp only [privateWord, h, ↓reduceIte]
        rw [hcomm]
        exact ih hrest w (B * edgePerm e) (fun g hg => hf g (by simp [hg]))

/-- The construction leaves positions outside every edge unchanged. -/
lemma privateWord_fixed_outside (l : List (Edge m)) (hl : DisjointEdges l)
    (w B : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (i : Fin m)
    (hi : ∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ) :
    privateWord l w B T i = B i := by
  induction l generalizing w B with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint e g := hl
      have hiRest : ∀ f ∈ rest, i ≠ f.pos ∧ i ≠ f.succ := by
        intro f hf
        exact hi f (by simp [hf])
      have hie : i ≠ e.pos ∧ i ≠ e.succ := hi e (by simp)
      have hB : (if w e.pos ∈ T then B else B * edgePerm e) i = B i := by
        by_cases h : w e.pos ∈ T
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte, Equiv.Perm.mul_apply,
            edgePerm_apply_of_ne e hie.1 hie.2]
      rw [privateWord, ← hB]
      exact ih hrest w (if w e.pos ∈ T then B else B * edgePerm e) hiRest

/-- At each cube edge, the private word has the orientation requested by `T`
in the original base word. -/
lemma privateWord_on_edge (l : List (Edge m)) (hl : DisjointEdges l)
    (w B : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (e : Edge m) (he : e ∈ l) :
    (privateWord l w B T e.pos = if w e.pos ∈ T then B e.pos else B e.succ) ∧
      (privateWord l w B T e.succ = if w e.pos ∈ T then B e.succ else B e.pos) := by
  induction l generalizing w B with
  | nil => simp at he
  | cons f rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
      simp only [List.mem_cons] at he
      rcases he with hef | he
      · subst e
        let B' := if w f.pos ∈ T then B else B * edgePerm f
        have hfp : ∀ e ∈ rest, f.pos ≠ e.pos ∧ f.pos ≠ e.succ := by
          intro e he
          exact ⟨edgeDisjoint_pos_ne (hfrest e he), edgeDisjoint_pos_ne_succ (hfrest e he)⟩
        have hfs : ∀ e ∈ rest, f.succ ≠ e.pos ∧ f.succ ≠ e.succ := by
          intro e he
          exact ⟨edgeDisjoint_succ_ne_pos (hfrest e he), edgeDisjoint_succ_ne_succ (hfrest e he)⟩
        have hp := privateWord_fixed_outside rest hrest w B' T f.pos hfp
        have hs := privateWord_fixed_outside rest hrest w B' T f.succ hfs
        rw [privateWord]
        change privateWord rest w B' T f.pos = _ ∧ privateWord rest w B' T f.succ = _
        rw [hp, hs]
        by_cases h : w f.pos ∈ T
        · simp only [B', h, ↓reduceIte]
          exact ⟨True.intro, True.intro⟩
        · simp only [B', h, ↓reduceIte, Equiv.Perm.mul_apply,
            edgePerm_apply_pos, edgePerm_apply_succ]
          exact ⟨True.intro, True.intro⟩
      · have hpos : (if w f.pos ∈ T then B else B * edgePerm f) e.pos = B e.pos := by
          by_cases h : w f.pos ∈ T
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, Equiv.Perm.mul_apply,
              edgePerm_apply_of_ne f (Ne.symm (edgeDisjoint_pos_ne (hfrest e he)))
                (Ne.symm (edgeDisjoint_succ_ne_pos (hfrest e he)))]
        have hsucc : (if w f.pos ∈ T then B else B * edgePerm f) e.succ = B e.succ := by
          by_cases h : w f.pos ∈ T
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, Equiv.Perm.mul_apply,
              edgePerm_apply_of_ne f (Ne.symm (edgeDisjoint_pos_ne_succ (hfrest e he)))
                (Ne.symm (edgeDisjoint_succ_ne_succ (hfrest e he)))]
        rw [privateWord]
        have hrec := ih hrest w (if w f.pos ∈ T then B else B * edgePerm f)
        rw [hpos, hsucc] at hrec
        exact hrec he

end Zpd.PaperM2.CubeFiltration
namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- The product of all orientation flips selected by `T`. -/
noncomputable def privateSign {m : ℕ} : (l : List (Edge m)) →
    (w : Equiv.Perm (Fin m)) → (T : Finset (Fin m)) → F
  | [], _, _ => 1
  | e :: rest, w, T => (if w e.pos ∈ T then 1 else -1) * privateSign rest w T

/-- The constructed private word is the original cube multiplied by exactly
`privateSign`. -/
lemma cubeVec_privateWord (l : List (Edge m)) (hl : DisjointEdges l)
    (w B : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    cubeVec (F := F) l (privateWord l w B T) σ =
      privateSign l w T * cubeVec (F := F) l B σ := by
  induction l generalizing w B with
  | nil => rw [privateWord, privateSign, one_mul]
  | cons f rest ih =>
      obtain ⟨hrest, hfrest⟩ : DisjointEdges rest ∧ ∀ g ∈ rest, EdgeDisjoint f g := hl
      let B' := if w f.pos ∈ T then B else B * edgePerm f
      rw [privateWord]
      change cubeVec (F := F) (f :: rest) (privateWord rest w B' T) σ = _
      simp only [cubeVec_cons]
      rw [ih hrest w B']
      have htranslate : privateWord rest w B' T * edgePerm f =
          privateWord rest w (B' * edgePerm f) T := by
        rw [privateWord_mul_edge rest hrest w B' T f (fun g hg => edgeDisjoint_symm (hfrest g hg))]
      rw [htranslate, ih hrest w (B' * edgePerm f)]
      rw [privateSign]
      by_cases h : w f.pos ∈ T
      · simp only [B', h, ↓reduceIte, cubeVec_cons]
        ring
      · simp only [B', h, ↓reduceIte, cubeVec_cons]
        have hbase : (B * edgePerm f) * edgePerm f = B := by
          rw [mul_assoc, edgePerm_mul_self, mul_one]
        rw [hbase]
        ring

/-- `privateSign` is nonzero over every field. -/
lemma privateSign_ne_zero (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) : privateSign (F := F) l w T ≠ 0 := by
  induction l generalizing w with
  | nil => exact one_ne_zero
  | cons e rest ih =>
      rw [privateSign]
      apply mul_ne_zero
      · by_cases h : w e.pos ∈ T
        · simp only [h, ↓reduceIte]
          exact one_ne_zero
        · simp only [h, ↓reduceIte]
          exact neg_ne_zero.mpr one_ne_zero
      · exact ih w

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- The `i`th consecutive top edge. -/
def topEdge (i : Fin q) : Edge (2 * q) := ⟨topLeft i, (topRight i).isLt⟩

/-- All consecutive top edges. -/
def topEdgeList (q : ℕ) : List (Edge (2 * q)) := List.ofFn topEdge

/-- Pairwise relations imply the recursive disjoint-edge predicate. -/
lemma disjointEdges_of_pairwise {m : ℕ} {l : List (Edge m)}
    (h : l.Pairwise EdgeDisjoint) : DisjointEdges l := by
  induction l with
  | nil => trivial
  | cons e rest ih =>
      rw [List.pairwise_cons] at h
      exact disjointEdges_cons (ih h.2) (fun f hf => h.1 f hf)

/-- Consecutive top edges are pairwise disjoint. -/
lemma disjointEdges_topEdgeList (q : ℕ) : DisjointEdges (topEdgeList q) := by
  apply disjointEdges_of_pairwise
  rw [topEdgeList, List.pairwise_ofFn]
  intro i j hij
  left
  change 2 * i.val + 1 < 2 * j.val
  exact by omega

/-- A top cube based at `w`. -/
noncomputable def topCube (w : Equiv.Perm (Fin (2 * q))) :
    Equiv.Perm (Fin (2 * q)) → F := cubeVec (topEdgeList q) w

/-- The retained-first base constructed from a transversal. -/
noncomputable def privateBase (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) : Equiv.Perm (Fin (2 * q)) :=
  privateWord (topEdgeList q) w w T

/-- The constructed private base has exactly the private slot profile. -/
lemma slotPrivate_privateBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (hv : SlotTransversal (topSlots q) w T) :
    SlotPrivate (topSlots q) (privateBase w T) T := by
  have hmem : ∀ i, privateBase w T (topLeft i) ∈ T ∧ privateBase w T (topRight i) ∉ T := by
    intro i
    have he : topEdge i ∈ topEdgeList q := List.mem_ofFn.mpr ⟨i, rfl⟩
    have h := privateWord_on_edge (topEdgeList q) (disjointEdges_topEdgeList q)
      w w T (topEdge i) he
    change (privateBase w T (topLeft i) = if w (topLeft i) ∈ T then w (topLeft i) else w (topRight i)) ∧
      (privateBase w T (topRight i) = if w (topLeft i) ∈ T then w (topRight i) else w (topLeft i)) at h
    rcases hv i with hi | hi
    · change w (topLeft i) ∈ T ∧ w (topRight i) ∉ T at hi
      simp only [hi.1, ↓reduceIte] at h
      rw [h.1, h.2]
      exact hi
    · change w (topLeft i) ∉ T ∧ w (topRight i) ∈ T at hi
      simp only [hi.1, ↓reduceIte] at h
      rw [h.1, h.2]
      exact ⟨hi.2, hi.1⟩
  have htr : SlotTransversal (topSlots q) (privateBase w T) T := by
    intro i
    exact Or.inl (hmem i)
  exact slotPrivate_of_slotProfile (slotProfile_topSlots (privateBase w T) T htr) hmem

/-- Convert edge covering to slot covering. -/
lemma slotCover_of_edgeCover_top {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (h : EdgeCover (topEdgeList q) w T) :
    ∀ i, w (topLeft i) ∈ T ∨ w (topRight i) ∈ T := by
  intro i
  have hi := h (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact hi

/-- Convert slot transversality to edge covering. -/
lemma edgeCover_top_of_slotTransversal {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (h : SlotTransversal (topSlots q) w T) :
    EdgeCover (topEdgeList q) w T := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  rcases h i with hi | hi
  · exact Or.inl hi.1
  · exact Or.inr hi.2

/-- At a private block, every covered top cube has only its value at the
private word as its block sum. -/
lemma partSum_topCube_eq_apply_of_slotPrivate {q : ℕ}
    (w v : Equiv.Perm (Fin (2 * q))) (T : Finset (Fin (2 * q)))
    (hp : SlotPrivate (topSlots q) v T) (hT : T.card = q)
    (hcover : EdgeCover (topEdgeList q) w T) :
    partSum (topCube (F := F) w) T v = topCube (F := F) w v := by
  apply partSum_eq_base_of_support_unique
  intro σ hsame hne
  have hw : SlotTransversal (topSlots q) w T :=
    slotTransversal_of_card_eq_and_cover w T hT (slotCover_of_edgeCover_top w T hcover)
  have hσ : SlotTransversal (topSlots q) σ T := by
    intro i
    have hor := cubeVec_support_pairOrientation (topEdgeList q) (disjointEdges_topEdgeList q)
      w σ hne (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hwi := hw i
    change w (topLeft i) ∈ T ∧ w (topRight i) ∉ T ∨
      w (topLeft i) ∉ T ∧ w (topRight i) ∈ T at hwi
    change (σ (topLeft i) = w (topLeft i) ∧ σ (topRight i) = w (topRight i)) ∨
      (σ (topLeft i) = w (topRight i) ∧ σ (topRight i) = w (topLeft i)) at hor
    change (σ (topLeft i) ∈ T ∧ σ (topRight i) ∉ T) ∨
      (σ (topLeft i) ∉ T ∧ σ (topRight i) ∈ T)
    rcases hor with h | h
    · rw [h.1, h.2]
      exact hwi
    · rw [h.1, h.2]
      rcases hwi with hi | hi
      · exact Or.inr ⟨hi.2, hi.1⟩
      · exact Or.inl ⟨hi.2, hi.1⟩
  have hvp := slotProfile_topSlots σ T hσ
  exact eq_of_sameBlock_slotPrivate hp hσ hvp hsame

/-- `privateSign` is always `1` or `-1`. -/
lemma privateSign_eq_one_or_neg (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) : privateSign (F := F) l w T = 1 ∨ privateSign (F := F) l w T = -1 := by
  induction l generalizing w with
  | nil => exact Or.inl rfl
  | cons e rest ih =>
      rcases ih w with hrest | hrest
      · by_cases h : w e.pos ∈ T
        · left
          simp only [privateSign, h, hrest, ↓reduceIte, mul_one]
        · right
          simp only [privateSign, h, hrest, ↓reduceIte, mul_neg, mul_one]
      · by_cases h : w e.pos ∈ T
        · right
          simp only [privateSign, h, hrest, ↓reduceIte, mul_neg, mul_one]
        · left
          simp only [privateSign, h, hrest, ↓reduceIte, neg_mul, mul_neg, mul_one, neg_neg]

/-- The value of a cube at its constructed private base is its `privateSign`. -/
lemma topCube_privateBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (hv : SlotTransversal (topSlots q) w T) :
    topCube (F := F) w (privateBase w T) = privateSign (topEdgeList q) w T := by
  have hrel := cubeVec_privateWord (F := F) (topEdgeList q) (disjointEdges_topEdgeList q)
    w w T (privateBase w T)
  change cubeVec (topEdgeList q) (privateBase w T) (privateBase w T) = _ at hrel
  rw [cubeVec_base (F := F) (topEdgeList q) (disjointEdges_topEdgeList q) (privateBase w T)] at hrel
  rcases privateSign_eq_one_or_neg (F := F) (topEdgeList q) w T with hs | hs
  · rw [hs, one_mul] at hrel
    rw [hs]
    exact hrel.symm
  · rw [hs] at hrel ⊢
    have h := hrel
    change 1 = -1 * topCube (F := F) w (privateBase w T) at h
    have hval : topCube (F := F) w (privateBase w T) = -1 := by
      calc
        topCube (F := F) w (privateBase w T) = -((-1) * topCube (F := F) w (privateBase w T)) := by ring
        _ = -1 := by rw [← h]
    exact hval

/-- The block sum of a cube at its private base is exactly `privateSign`. -/
lemma partSum_topCube_privateBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (T : Finset (Fin (2 * q))) (hT : T.card = q)
    (hv : SlotTransversal (topSlots q) w T) :
    partSum (topCube (F := F) w) T (privateBase w T) = privateSign (topEdgeList q) w T := by
  rw [partSum_topCube_eq_apply_of_slotPrivate w (privateBase w T) T
    (slotPrivate_privateBase w T hv) hT (edgeCover_top_of_slotTransversal w T hv)]
  exact topCube_privateBase w T hv

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- The ordered label matching determined by the consecutive slots of a word. -/
def slotKey (w : Equiv.Perm (Fin (2 * q))) : Fin q → Finset (Fin (2 * q)) :=
  fun i => {w (topLeft i), w (topRight i)}

/-- The label matching determined by the consecutive slots of a word. -/
def slotPairs (w : Equiv.Perm (Fin (2 * q))) : Finset (Finset (Fin (2 * q))) :=
  Finset.univ.image (fun i : Fin q => {w (topLeft i), w (topRight i)})

/-- Every nonzero support word of a cube determines the same label matching as
its base word. -/
lemma slotPairs_eq_of_topCube_ne_zero {q : ℕ}
    (w σ : Equiv.Perm (Fin (2 * q))) (hne : topCube (F := F) w σ ≠ 0) :
    slotPairs σ = slotPairs w := by
  ext p
  simp only [slotPairs, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hor := cubeVec_support_pairOrientation (topEdgeList q) (disjointEdges_topEdgeList q)
      w σ hne (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change (σ (topLeft i) = w (topLeft i) ∧ σ (topRight i) = w (topRight i)) ∨
      (σ (topLeft i) = w (topRight i) ∧ σ (topRight i) = w (topLeft i)) at hor
    rcases hor with h | h
    · exact ⟨i, Finset.mem_univ i, by rw [h.1, h.2]⟩
    · exact ⟨i, Finset.mem_univ i, by rw [h.1, h.2, Finset.pair_comm]⟩
  · rintro ⟨i, hi, rfl⟩
    have hor := cubeVec_support_pairOrientation (topEdgeList q) (disjointEdges_topEdgeList q)
      w σ hne (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change (σ (topLeft i) = w (topLeft i) ∧ σ (topRight i) = w (topRight i)) ∨
      (σ (topLeft i) = w (topRight i) ∧ σ (topRight i) = w (topLeft i)) at hor
    rcases hor with h | h
    · exact ⟨i, Finset.mem_univ i, by rw [h.1, h.2]⟩
    · exact ⟨i, Finset.mem_univ i, by rw [h.1, h.2, Finset.pair_comm]⟩

/-- Every nonzero support word determines the same ordered slot matching as
its base word. -/
lemma slotKey_eq_of_topCube_ne_zero {q : ℕ}
    (w σ : Equiv.Perm (Fin (2 * q))) (hne : topCube (F := F) w σ ≠ 0) :
    slotKey σ = slotKey w := by
  funext i
  have hor := cubeVec_support_pairOrientation (topEdgeList q) (disjointEdges_topEdgeList q)
    w σ hne (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  change (σ (topLeft i) = w (topLeft i) ∧ σ (topRight i) = w (topRight i)) ∨
    (σ (topLeft i) = w (topRight i) ∧ σ (topRight i) = w (topLeft i)) at hor
  change {σ (topLeft i), σ (topRight i)} = {w (topLeft i), w (topRight i)}
  rcases hor with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, Finset.pair_comm]

/-- Scalar multiplication commutes with staircase block sums. -/
lemma partSum_smul (c : F) (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (c • α) U σ = c * partSum α U σ := by
  unfold partSum
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

/-- Staircase block sums commute with finite sums of coefficient vectors. -/
lemma partSum_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (∑ i ∈ s, f i) U σ = ∑ i ∈ s, partSum (f i) U σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact partSum_zero U σ
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, partSum_add, ih, Finset.sum_insert ha]

/-- A finite top-cube combination on a specified set of base words. -/
def TopExpansion (α : Equiv.Perm (Fin (2 * q)) → F)
    (B : Finset (Equiv.Perm (Fin (2 * q)))) : Prop :=
  ∃ a : {w // w ∈ B} → F, α = ∑ w, a w • topCube (F := F) w

/-- At a private block, a different cube index contributes zero unless its
label matching agrees with the private cube's matching. -/
lemma partSum_topCube_privateBase_of_ne {q : ℕ}
    (w v : Equiv.Perm (Fin (2 * q))) (T : Finset (Fin (2 * q)))
    (hT : T.card = q) (hvw : slotKey w ≠ slotKey v)
    (hv : SlotTransversal (topSlots q) v T) :
    partSum (topCube (F := F) w) T (privateBase v T) = 0 := by
  by_cases hcover : EdgeCover (topEdgeList q) w T
  · have hw : SlotTransversal (topSlots q) w T :=
      slotTransversal_of_card_eq_and_cover w T hT (slotCover_of_edgeCover_top w T hcover)
    rw [partSum_topCube_eq_apply_of_slotPrivate w (privateBase v T) T
      (slotPrivate_privateBase v T hv) hT hcover]
    by_contra hne
    have h₁ : slotKey (privateBase v T) = slotKey w :=
      slotKey_eq_of_topCube_ne_zero (F := F) w (privateBase v T) hne
    have h₂ : slotKey (privateBase v T) = slotKey v := by
      apply slotKey_eq_of_topCube_ne_zero (F := F)
      rw [topCube_privateBase v T hv]
      exact privateSign_ne_zero (F := F) (topEdgeList q) v T
    exact hvw (h₁.symm.trans h₂)
  · unfold EdgeCover at hcover
    push Not at hcover
    obtain ⟨f, hf, hmiss⟩ := hcover
    exact partSum_cubeVec_eq_zero_of_missing (topEdgeList q) (disjointEdges_topEdgeList q)
      w T f hf hmiss (privateBase v T)

/-- At a private block, only the private index contributes to a top-cube
combination whose base words have pairwise distinct label matchings. -/
lemma partSum_topExpansion_privateBase {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {B : Finset (Equiv.Perm (Fin (2 * q)))}
    {a : {w // w ∈ B} → F} (hα : α = ∑ w, a w • topCube (F := F) w)
    (hunique : ∀ w ∈ B, ∀ v ∈ B, slotKey w = slotKey v → w = v)
    (w : Equiv.Perm (Fin (2 * q))) (hw : w ∈ B)
    (T : Finset (Fin (2 * q))) (hT : T.card = q)
    (hv : SlotTransversal (topSlots q) w T) :
    partSum α T (privateBase w T) = a ⟨w, hw⟩ * privateSign (topEdgeList q) w T := by
  rw [hα, partSum_sum]
  rw [Finset.sum_eq_single (⟨w, hw⟩ : {w // w ∈ B})]
  · rw [partSum_smul, partSum_topCube_privateBase w T hT hv]
  · intro v hvB hne
    have hnePairs : slotKey v.val ≠ slotKey w := by
      intro hpairs
      apply hne
      apply Subtype.ext
      exact (hunique w hw v.val v.property hpairs.symm).symm
    rw [partSum_smul, partSum_topCube_privateBase_of_ne v.val w T hT hnePairs hv, mul_zero]
  · intro hwB
    exfalso
    apply hwB
    exact Finset.mem_univ _

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- A cover of the slot matching gives a cover of every cube edge. -/
lemma edgeCover_top_of_pairCover_slotPairs {q : ℕ}
    (w : Equiv.Perm (Fin (2 * q))) (T : Finset (Fin (2 * q)))
    (h : PairCover (slotPairs w) T) : EdgeCover (topEdgeList q) w T := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  obtain ⟨x, hx⟩ := h {w (topLeft i), w (topRight i)} (by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ i, rfl⟩)
  have hxpair := (Finset.mem_inter.mp hx).1
  have hxT := (Finset.mem_inter.mp hx).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
  rcases hxpair with rfl | rfl
  · exact Or.inl hxT
  · exact Or.inr hxT

/-- A cube-edge cover gives a cover of the slot matching. -/
lemma pairCover_slotPairs_of_edgeCover {q : ℕ}
    (w : Equiv.Perm (Fin (2 * q))) (T : Finset (Fin (2 * q)))
    (h : EdgeCover (topEdgeList q) w T) : PairCover (slotPairs w) T := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  have hiT := slotCover_of_edgeCover_top w T h i
  rcases hiT with hiT | hiT
  · exact ⟨w (topLeft i), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiT⟩⟩
  · exact ⟨w (topRight i), Finset.mem_inter.mpr ⟨
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hiT⟩⟩

/-- The nonzero base words of an expansion. -/
noncomputable def nonzeroBases {q : ℕ} (B : Finset (Equiv.Perm (Fin (2 * q))))
    (a : {w // w ∈ B} → F) : Finset {w // w ∈ B} :=
  Finset.univ.filter (fun w => a w ≠ 0)

/-- The matchings with nonzero coefficient in an expansion. -/
noncomputable def expansionMatchings {q : ℕ} (B : Finset (Equiv.Perm (Fin (2 * q))))
    (a : {w // w ∈ B} → F) : Finset (Finset (Finset (Fin (2 * q)))) :=
  (nonzeroBases B a).image (fun w => slotPairs w.val)

/-- Exact detection at middle sets for a top-cube combination. -/
theorem detected_topExpansion_of_card_eq {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {B : Finset (Equiv.Perm (Fin (2 * q)))}
    {a : {w // w ∈ B} → F} (hα : α = ∑ w, a w • topCube (F := F) w)
    (hunique : ∀ w ∈ B, ∀ v ∈ B, slotKey w = slotKey v → w = v)
    (T : Finset (Fin (2 * q))) (hT : T.card = q) :
    Detected α T ↔ ∃ w : {w // w ∈ B}, a w ≠ 0 ∧ PairCover (slotPairs w.val) T := by
  constructor
  · intro hdet
    obtain ⟨σ, hσ⟩ := hdet
    rw [hα, partSum_sum] at hσ
    simp only [partSum_smul] at hσ
    by_contra hno
    push Not at hno
    have hzero : (∑ w, a w * partSum (topCube (F := F) w.val) T σ) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      by_cases haw : a w = 0
      · rw [haw, zero_mul]
      · have hpart : partSum (topCube (F := F) w.val) T σ = 0 := by
          by_contra hne
          have hcov : PairCover (slotPairs w.val) T := by
            apply pairCover_slotPairs_of_edgeCover
            apply (detected_cubeVec_iff_edgeCover (F := F) (topEdgeList q)
              (disjointEdges_topEdgeList q) w.val T).mp
            exact ⟨σ, hne⟩
          exact hno w haw hcov
        rw [hpart, mul_zero]
    exact hσ hzero
  · rintro ⟨w, haw, hcov⟩
    have hT' := hT
    have hv : SlotTransversal (topSlots q) w.val T :=
      slotTransversal_of_card_eq_and_cover w.val T hT'
        (slotCover_of_edgeCover_top w.val T (edgeCover_top_of_pairCover_slotPairs w.val T hcov))
    refine ⟨privateBase w.val T, ?_⟩
    rw [partSum_topExpansion_privateBase hα hunique w.val w.property T hT hv]
    exact mul_ne_zero haw (privateSign_ne_zero (topEdgeList q) w.val T)

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]

/-- Every cover of a slot matching contains a middle transversal. -/
lemma exists_transversal_subset_of_pairCover_slotPairs {q : ℕ}
    (w : Equiv.Perm (Fin (2 * q))) (U : Finset (Fin (2 * q)))
    (h : PairCover (slotPairs w) U) :
    ∃ T : Finset (Fin (2 * q)), T ⊆ U ∧ T.card = q ∧ PairCover (slotPairs w) T := by
  let r := slotChoice (topSlots q) w U
  let T := Finset.univ.image r
  have hrmem : ∀ i, r i ∈ U := by
    intro i
    unfold r slotChoice
    change (if w (topLeft i) ∈ U then w (topLeft i) else w (topRight i)) ∈ U
    by_cases hi : w (topLeft i) ∈ U
    · rw [if_pos hi]
      exact hi
    · rw [if_neg hi]
      exact (slotCover_of_edgeCover_top w U (edgeCover_top_of_pairCover_slotPairs w U h) i).resolve_left hi
  have hTcard : T.card = q := by
    change (Finset.univ.image r).card = q
    rw [Finset.card_image_of_injective _ (slotChoice_injective w U),
      Finset.card_univ, Fintype.card_fin]
  have hTsub : T ⊆ U := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hrmem i
  refine ⟨T, hTsub, hTcard, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨r i, Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
  unfold r slotChoice
  change (if w (topLeft i) ∈ U then w (topLeft i) else w (topRight i)) ∈ {w (topLeft i), w (topRight i)}
  by_cases hiT : w (topLeft i) ∈ U
  · rw [if_pos hiT]
    exact Finset.mem_insert_self _ _
  · rw [if_neg hiT]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A cube-edge cover has at least `q` labels. -/
lemma card_le_of_edgeCover_top {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (U : Finset (Fin (2 * q))) (h : EdgeCover (topEdgeList q) w U) : q ≤ U.card := by
  let r := slotChoice (topSlots q) w U
  let T := Finset.univ.image r
  have hTcard : T.card = q := by
    change (Finset.univ.image r).card = q
    rw [Finset.card_image_of_injective _ (slotChoice_injective w U),
      Finset.card_univ, Fintype.card_fin]
  have hTsub : T ⊆ U := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    unfold r slotChoice
    change (if w (topLeft i) ∈ U then w (topLeft i) else w (topRight i)) ∈ U
    by_cases hiT : w (topLeft i) ∈ U
    · rw [if_pos hiT]
      exact hiT
    · rw [if_neg hiT]
      exact (slotCover_of_edgeCover_top w U h i).resolve_left hiT
  calc
    q = T.card := hTcard.symm
    _ ≤ U.card := Finset.card_le_card hTsub

/-- Exact detection for a top-cube combination at every retained set. -/
theorem matchingFamilyDetected_topExpansion {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {B : Finset (Equiv.Perm (Fin (2 * q)))}
    {a : {w // w ∈ B} → F} (hα : α = ∑ w, a w • topCube (F := F) w)
    (hunique : ∀ w ∈ B, ∀ v ∈ B, slotKey w = slotKey v → w = v) :
    MatchingFamilyDetected α (expansionMatchings B a) := by
  intro U
  constructor
  · intro hUdet
    by_cases hq : q ≤ U.card
    · obtain ⟨T, hTU, hTcard, hTdet⟩ := exists_detected_q_subset_even hUdet hq
      obtain ⟨w, haw, hcov⟩ := (detected_topExpansion_of_card_eq hα hunique T hTcard).mp hTdet
      refine ⟨slotPairs w.val, ?_, pairCover_mono hTU hcov⟩
      apply Finset.mem_image.mpr
      refine ⟨w, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ w, haw⟩
    · have hlt : U.card < q := by omega
      obtain ⟨σ, hσ⟩ := hUdet
      rw [hα, partSum_sum] at hσ
      simp only [partSum_smul] at hσ
      have hzero : (∑ w, a w * partSum (topCube (F := F) w.val) U σ) = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        have hpart : partSum (topCube (F := F) w.val) U σ = 0 := by
          by_contra hne
          have hcov : EdgeCover (topEdgeList q) w.val U := by
            apply (detected_cubeVec_iff_edgeCover (F := F) (topEdgeList q)
              (disjointEdges_topEdgeList q) w.val U).mp
            exact ⟨σ, hne⟩
          have hqle := card_le_of_edgeCover_top w.val U hcov
          exact by omega
        rw [hpart, mul_zero]
      exact (hσ hzero).elim
  · intro hP
    obtain ⟨P, hP, hPU⟩ := hP
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    have haw : a w ≠ 0 := (Finset.mem_filter.mp hw).2
    obtain ⟨T, hTU, hTcard, hTcov⟩ :=
      exists_transversal_subset_of_pairCover_slotPairs w.val U hPU
    have hTdet : Detected α T :=
      (detected_topExpansion_of_card_eq hα hunique T hTcard).mpr ⟨w, haw, hTcov⟩
    exact Detected.mono hTU hTdet

/-- Slot matchings of words are spanning pair matchings. -/
lemma spanningPairMatching_slotPairs {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    SpanningPairMatching (slotPairs w) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      apply Finset.card_pair
      intro heq
      exact (topSlots q).left_ne_right i i (w.injective heq)
    · intro p hp r hr hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      apply Finset.disjoint_left.mpr
      intro x hxp hxr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp hxr
      rcases hxp with rfl | rfl <;> rcases hxr with hx | hx
      · have hij : i = j := (topSlots q).left_inj (w.injective hx)
        exact hne (by rw [hij])
      · exact (topSlots q).left_ne_right i j (w.injective hx)
      · exact (topSlots q).left_ne_right j i (w.injective hx.symm)
      · have hij : i = j := (topSlots q).right_inj (w.injective hx)
        exact hne (by rw [hij])
  · intro x
    obtain ⟨p, rfl⟩ := w.surjective x
    rcases (topSlots q).complete p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨{w (topLeft i), w (topRight i)}, ?_, Finset.mem_insert_self _ _⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · refine ⟨{w (topLeft i), w (topRight i)}, ?_,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ i, rfl⟩

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {q : ℕ} {F : Type*} [Field F]

/-- A finite top-cube combination with pairwise distinct label matchings has
connected detected middle graph. -/
theorem middleConnected_of_topExpansion
    {α : Equiv.Perm (Fin (2 * q)) → F} {B : Finset (Equiv.Perm (Fin (2 * q)))}
    {a : {w // w ∈ B} → F} (hα : α = ∑ w, a w • topCube (F := F) w)
    (hunique : ∀ w ∈ B, ∀ v ∈ B, slotKey w = slotKey v → w = v) :
    MiddleConnected α q (q + 1) := by
  apply middleConnected_of_spanningMatchingFamilyDetected
    (Ms := expansionMatchings B a)
  · intro P hP
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    exact spanningPairMatching_slotPairs w.val
  · exact matchingFamilyDetected_topExpansion hα hunique

end Zpd.PaperM2.CubeFiltration
