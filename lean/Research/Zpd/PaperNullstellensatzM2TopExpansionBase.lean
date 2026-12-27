import Research.Zpd.PaperNullstellensatzM2TopStratum

/-
Adapted from the abandoned m10/d1 workspace `TopCover.lean` in this swarm.
The path-cover and reduced-kernel arguments below are m10's work; the
expansion/finrank finish and all subsequent changes are m9's.
-/


namespace Zpd.PaperM2.CubeFiltration

/-- Disjointness of two natural-number position edges. -/
def NatEdgeDisjoint (e₁ e₂ : ℕ × ℕ) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

lemma natEdgeDisjoint_symm {e₁ e₂ : ℕ × ℕ}
    (h : NatEdgeDisjoint e₁ e₂) : NatEdgeDisjoint e₂ e₁ := by
  exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

lemma natEdgeDisjoint_head {i a b : ℕ} (ha : i + 2 ≤ a) (hb : b = a + 1) :
    NatEdgeDisjoint (i, i + 1) (a, b) := by
  unfold NatEdgeDisjoint
  exact by omega

/-- Greedy path cover and matching, with fuel making the recursion structural. -/
def pathCoverAux (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → List ℕ × List (ℕ × ℕ)
  | 0, _ => ([], [])
  | fuel + 1, i =>
      if i + 1 < n then
        if f (i + 1) < f i then
          let r := pathCoverAux f n fuel (i + 2)
          ((i + 1) :: r.1, (i, i + 1) :: r.2)
        else
          pathCoverAux f n fuel (i + 1)
      else
        ([], [])

/-- The greedy path cover and matching started at position zero. -/
def pathCover (f : ℕ → ℕ) (n : ℕ) : List ℕ × List (ℕ × ℕ) :=
  pathCoverAux f n n 0

structure MatchingSpec (f : ℕ → ℕ) (n i : ℕ) (l : List (ℕ × ℕ)) : Prop where
  lower : ∀ e ∈ l, i ≤ e.1
  succ : ∀ e ∈ l, e.2 = e.1 + 1
  lt : ∀ e ∈ l, e.2 < n
  descent : ∀ e ∈ l, f e.2 < f e.1
  disjoint : ∀ e ∈ l, ∀ e' ∈ l, e ≠ e' → NatEdgeDisjoint e e'
  nodup : l.Nodup

structure CoverSpec (f : ℕ → ℕ) (n i : ℕ) (l : List ℕ) : Prop where
  lower : ∀ c ∈ l, i < c
  lt : ∀ c ∈ l, c < n
  covers : ∀ j : ℕ, i ≤ j → j + 1 < n → f (j + 1) < f j →
    ∃ c ∈ l, c = j ∨ c = j + 1

lemma matchingSpec_nil (f : ℕ → ℕ) (n i : ℕ) : MatchingSpec f n i [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.not_mem_nil] at he
  · intro e he
    simp only [List.not_mem_nil] at he
  · intro e he
    simp only [List.not_mem_nil] at he
  · intro e he
    simp only [List.not_mem_nil] at he
  · intro e he
    simp only [List.not_mem_nil] at he
  · exact List.nodup_nil

lemma coverSpec_nil_of_le (f : ℕ → ℕ) {n i : ℕ} (h : n ≤ i + 1) :
    CoverSpec f n i [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [List.not_mem_nil] at hc
  · intro c hc
    simp only [List.not_mem_nil] at hc
  · intro j hij hj hd
    have hfalse : j + 1 < j + 1 := by omega
    exact (Nat.lt_irrefl _ hfalse).elim

lemma pathCoverAux_length (f : ℕ → ℕ) (n : ℕ) :
    ∀ fuel i : ℕ, (pathCoverAux f n fuel i).1.length =
      (pathCoverAux f n fuel i).2.length := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
      intro i
      by_cases hi : i + 1 < n
      · by_cases hd : f (i + 1) < f i
        · simp only [pathCoverAux, if_pos hi, if_pos hd, List.length_cons, ih]
        · simp only [pathCoverAux, if_pos hi, if_neg hd, ih]
      · simp only [pathCoverAux, if_neg hi]
        rfl

lemma pathCoverAux_matching (f : ℕ → ℕ) (n : ℕ) :
    ∀ fuel i : ℕ, n ≤ i + fuel →
      MatchingSpec f n i (pathCoverAux f n fuel i).2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hn
      exact matchingSpec_nil f n i
  | succ fuel ih =>
      intro i hn
      by_cases hi : i + 1 < n
      · by_cases hd : f (i + 1) < f i
        · have hrec : n ≤ i + 2 + fuel := by omega
          have hs := ih (i + 2) hrec
          simp only [pathCoverAux, if_pos hi, if_pos hd]
          let r := pathCoverAux f n fuel (i + 2)
          change MatchingSpec f n i ((i, i + 1) :: r.2)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact by omega
            · have hlower := hs.lower e he
              exact by omega
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · rfl
            · exact hs.succ e he
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hi
            · exact hs.lt e he
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hd
            · exact hs.descent e he
          · intro e he e' he' hene
            rcases List.mem_cons.mp he with rfl | he
            · rcases List.mem_cons.mp he' with rfl | he'
              · exact (hene rfl).elim
              · exact natEdgeDisjoint_head (hs.lower e' he') (hs.succ e' he')
            · rcases List.mem_cons.mp he' with rfl | he'
              · exact natEdgeDisjoint_symm
                  (natEdgeDisjoint_head (hs.lower e he) (hs.succ e he))
              · exact hs.disjoint e he e' he' hene
          · rw [List.nodup_cons]
            constructor
            · intro hhead
              have hlower := hs.lower (i, i + 1) hhead
              exact by omega
            · exact hs.nodup
        · have hrec : n ≤ i + 1 + fuel := by omega
          have hs := ih (i + 1) hrec
          simp only [pathCoverAux, if_pos hi, if_neg hd]
          refine ⟨?_, hs.succ, hs.lt, hs.descent, hs.disjoint, hs.nodup⟩
          intro e he
          have hlower := hs.lower e he
          exact by omega
      · simp only [pathCoverAux, if_neg hi]
        exact matchingSpec_nil f n i

lemma pathCoverAux_cover (f : ℕ → ℕ) (n : ℕ) :
    ∀ fuel i : ℕ, n ≤ i + fuel →
      CoverSpec f n i (pathCoverAux f n fuel i).1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hn
      apply coverSpec_nil_of_le
      exact by omega
  | succ fuel ih =>
      intro i hn
      by_cases hi : i + 1 < n
      · by_cases hd : f (i + 1) < f i
        · have hrec : n ≤ i + 2 + fuel := by omega
          have hs := ih (i + 2) hrec
          simp only [pathCoverAux, if_pos hi, if_pos hd]
          let r := pathCoverAux f n fuel (i + 2)
          change CoverSpec f n i ((i + 1) :: r.1)
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact by omega
            · have hlower := hs.lower c hc
              exact by omega
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hi
            · exact hs.lt c hc
          · intro j hij hj hdj
            by_cases hji : j = i
            · subst j
              exact ⟨i + 1, List.mem_cons_self, Or.inr rfl⟩
            · by_cases hji1 : j = i + 1
              · subst j
                exact ⟨i + 1, List.mem_cons_self, Or.inl rfl⟩
              · have hj2 : i + 2 ≤ j := by omega
                obtain ⟨c, hc, hcj⟩ := hs.covers j (by omega) hj hdj
                exact ⟨c, List.mem_cons_of_mem _ hc, hcj⟩
        · have hrec : n ≤ i + 1 + fuel := by omega
          have hs := ih (i + 1) hrec
          simp only [pathCoverAux, if_pos hi, if_neg hd]
          refine ⟨?_, hs.lt, ?_⟩
          · intro c hc
            have hlower := hs.lower c hc
            exact by omega
          · intro j hij hj hdj
            by_cases hji : j = i
            · subst j
              exact (hd hdj).elim
            · have hj1 : i + 1 ≤ j := by omega
              exact hs.covers j hj1 hj hdj
      · have hn' : n ≤ i + 1 := by omega
        simp only [pathCoverAux, if_neg hi]
        exact coverSpec_nil_of_le f hn'

lemma pathCover_spec (f : ℕ → ℕ) (n : ℕ) :
    (pathCover f n).1.length = (pathCover f n).2.length ∧
      CoverSpec f n 0 (pathCover f n).1 ∧
      MatchingSpec f n 0 (pathCover f n).2 := by
  refine ⟨pathCoverAux_length f n n 0, ?_, ?_⟩
  · apply pathCoverAux_cover
    exact by omega
  · apply pathCoverAux_matching
    exact by omega

lemma MatchingSpec.sublist {f : ℕ → ℕ} {n i : ℕ} {l₁ l₂ : List (ℕ × ℕ)}
    (h : l₁.Sublist l₂) (hs : MatchingSpec f n i l₂) : MatchingSpec f n i l₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact hs.lower e (h.subset he)
  · intro e he
    exact hs.succ e (h.subset he)
  · intro e he
    exact hs.lt e (h.subset he)
  · intro e he
    exact hs.descent e (h.subset he)
  · intro e he e' he' hene
    exact hs.disjoint e (h.subset he) e' (h.subset he') hene
  · exact h.nodup hs.nodup

/-- The two endpoints of every natural-position edge, in order. -/
def edgeEndpoints : List (ℕ × ℕ) → List ℕ
  | [] => []
  | e :: l => e.1 :: e.2 :: edgeEndpoints l

lemma mem_edgeEndpoints_iff {x : ℕ} {l : List (ℕ × ℕ)} :
    x ∈ edgeEndpoints l ↔ ∃ e ∈ l, x = e.1 ∨ x = e.2 := by
  induction l with
  | nil => simp [edgeEndpoints]
  | cons e l ih =>
      simp only [edgeEndpoints, List.mem_cons, ih]
      constructor
      · rintro (hx | hx | hx)
        · exact ⟨e, Or.inl rfl, Or.inl hx⟩
        · exact ⟨e, Or.inl rfl, Or.inr hx⟩
        · obtain ⟨e', he', hx'⟩ := hx
          exact ⟨e', Or.inr he', hx'⟩
      · rintro ⟨e', he', hx'⟩
        rcases he' with rfl | he'
        · rcases hx' with hx | hx
          · exact Or.inl hx
          · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr ⟨e', he', hx'⟩)

lemma edgeEndpoints_length (l : List (ℕ × ℕ)) :
    (edgeEndpoints l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [edgeEndpoints, List.length_cons, ih, List.length_nil]
      exact by omega

lemma nodup_edgeEndpoints_of_disjoint {l : List (ℕ × ℕ)}
    (hnodup : l.Nodup)
    (hdisj : ∀ e ∈ l, ∀ e' ∈ l, e ≠ e' → NatEdgeDisjoint e e')
    (hsucc : ∀ e ∈ l, e.2 = e.1 + 1) : (edgeEndpoints l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons e l ih =>
      have hcons := List.nodup_cons.mp hnodup
      have hene : ∀ e' : ℕ × ℕ, e' ∈ l → e ≠ e' := by
        intro e' he' heq
        subst e'
        exact hcons.1 he'
      have hhead1 : e.1 ∉ edgeEndpoints l := by
        intro hx
        obtain ⟨e', he', hx' | hx'⟩ := mem_edgeEndpoints_iff.mp hx
        · have hd := hdisj e (by simp) e' (by simp [he']) (hene e' he')
          exact hd.1 hx'
        · have hd := hdisj e (by simp) e' (by simp [he']) (hene e' he')
          exact hd.2.1 hx'
      have hhead2 : e.2 ∉ edgeEndpoints l := by
        intro hx
        obtain ⟨e', he', hx' | hx'⟩ := mem_edgeEndpoints_iff.mp hx
        · have hd := hdisj e (by simp) e' (by simp [he']) (hene e' he')
          exact hd.2.2.1 hx'
        · have hd := hdisj e (by simp) e' (by simp [he']) (hene e' he')
          exact hd.2.2.2 hx'
      have htail : (edgeEndpoints l).Nodup := by
        apply ih hcons.2
        · intro e' he' e'' he'' hene'
          exact hdisj e' (by simp [he']) e'' (by simp [he'']) hene'
        · intro e' he'
          exact hsucc e' (by simp [he'])
      have he12 : e.1 ≠ e.2 := by
        have hs := hsucc e (by simp)
        exact by omega
      rw [edgeEndpoints, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hhead2, htail⟩
      simp only [List.mem_cons, not_or]
      exact ⟨he12, hhead1⟩

lemma mem_of_length_edgeEndpoints {q : ℕ} {l : List (ℕ × ℕ)}
    (hnodup : (edgeEndpoints l).Nodup) (hlen : l.length = q)
    (hbound : ∀ x ∈ edgeEndpoints l, x < 2 * q) :
    ∀ x : Fin (2 * q), x.val ∈ edgeEndpoints l := by
  have hsub : (edgeEndpoints l).toFinset ⊆ Finset.range (2 * q) := by
    intro x hx
    rw [Finset.mem_range]
    exact hbound x (List.mem_toFinset.mp hx)
  have hcard : (Finset.range (2 * q)).card ≤ (edgeEndpoints l).toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodup,
      edgeEndpoints_length, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x
  have hx : x.val ∈ Finset.range (2 * q) := Finset.mem_range.mpr x.isLt
  rw [← heq] at hx
  exact List.mem_toFinset.mp hx

lemma top_natEdge_mem_of_endpoint_cover {q : ℕ} {l : List (ℕ × ℕ)}
    (hcover : ∀ x : Fin (2 * q), x.val ∈ edgeEndpoints l)
    (hnodup : l.Nodup)
    (hdisj : ∀ e ∈ l, ∀ e' ∈ l, e ≠ e' → NatEdgeDisjoint e e')
    (hsucc : ∀ e ∈ l, e.2 = e.1 + 1) :
    ∀ i : Fin q, (2 * i.val, 2 * i.val + 1) ∈ l := by
  have main : ∀ i : ℕ, i < q → (2 * i, 2 * i + 1) ∈ l := by
    intro i
    induction i with
    | zero =>
        intro hi
        have h0 := hcover ⟨0, by omega⟩
        obtain ⟨⟨a, b⟩, he, ha | hb⟩ := mem_edgeEndpoints_iff.mp h0
        · dsimp at ha
          have ha0 : a = 0 := by omega
          have hb1 : b = 1 := by
            have hs := hsucc (a, b) he
            dsimp at hs
            exact by omega
          subst a
          subst b
          exact he
        · have hs := hsucc (a, b) he
          dsimp at hb hs
          exact by omega
    | succ i ih =>
        intro hi
        have hiq : i < q := by omega
        have hprev := ih hiq
        have htarget := hcover ⟨2 * (i + 1), by omega⟩
        obtain ⟨⟨a, b⟩, he, ha | hb⟩ := mem_edgeEndpoints_iff.mp htarget
        · dsimp at ha
          have ha' : a = 2 * (i + 1) := by omega
          have hb' : b = 2 * (i + 1) + 1 := by
            have hs := hsucc (a, b) he
            dsimp at hs
            exact by omega
          subst a
          subst b
          exact he
        · have hs := hsucc (a, b) he
          dsimp at hb hs
          have hene : (a, b) ≠ (2 * i, 2 * i + 1) := by
            intro heq
            have hfirst := congrArg Prod.fst heq
            dsimp at hfirst
            exact by omega
          have hd := hdisj (a, b) he (2 * i, 2 * i + 1) hprev hene
          exfalso
          apply hd.2.1
          dsimp
          exact by omega
  intro i
  exact main i.val i.isLt

end Zpd.PaperM2.CubeFiltration


open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {m : ℕ}

/-- Ordered label pairs which are inverted by a permutation word. -/
noncomputable def InvSet (w : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p =>
    p.2.val < p.1.val ∧ (w.symm p.1).val < (w.symm p.2).val)

/-- The inversion count of a permutation word. -/
noncomputable def invCount (w : Equiv.Perm (Fin m)) : ℕ :=
  (InvSet w).card

/-- A label set meeting every adjacent descent of a word. -/
def DescentCover (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) : Prop :=
  ∀ e : Edge m, IsDescent w e → w e.pos ∈ U ∨ w e.succ ∈ U

lemma mem_InvSet {w : Equiv.Perm (Fin m)} (a b : Fin m) :
    (a, b) ∈ InvSet w ↔
      b.val < a.val ∧ (w.symm a).val < (w.symm b).val := by
  unfold InvSet
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma before_mono_of_pos_lt {U : Finset (Fin m)} {w : Equiv.Perm (Fin m)}
    {a b : Fin m} (h : (w.symm a).val < (w.symm b).val) :
    before U w a ≤ before U w b := by
  unfold before
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_trans hx.2 h⟩

lemma before_lt_of_pos_lt_of_mem_left {U : Finset (Fin m)} {w : Equiv.Perm (Fin m)}
    {a b : Fin m} (ha : a ∈ U) (h : (w.symm a).val < (w.symm b).val) :
    before U w a < before U w b := by
  unfold before
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  · intro heq
    have hmem : a ∈ U.filter (fun u => (w.symm u).val < (w.symm b).val) := by
      simp only [Finset.mem_filter]
      exact ⟨ha, h⟩
    rw [← heq] at hmem
    exact (Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2).elim

lemma pos_lt_iff_of_sameBlock_of_before_ne {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hblock : SameBlock U w v) {a b : Fin m}
    (ha : a ∉ U) (hb : b ∉ U) (hgap : before U w a ≠ before U w b) :
    (w.symm a).val < (w.symm b).val ↔ (v.symm a).val < (v.symm b).val := by
  have hkey := sameBlock_iff_blockKey.mp hblock
  have hka := congrFun hkey a
  have hkb := congrFun hkey b
  have hab : a ≠ b := by
    intro heq
    subst b
    exact hgap rfl
  constructor
  · intro hw
    have hle := before_mono_of_pos_lt (U := U) hw
    have hlt : before U w a < before U w b := lt_of_le_of_ne hle hgap
    rcases lt_trichotomy (v.symm a).val (v.symm b).val with hv | hv | hv
    · exact hv
    · exact (hab (v.symm.injective (Fin.ext hv))).elim
    · have hle' : before U w b ≤ before U w a := by
        rw [hka, hkb]
        exact before_mono_of_pos_lt (U := U) hv
      have hfalse : before U w a < before U w a := lt_of_lt_of_le hlt hle'
      exact (Nat.lt_irrefl _ hfalse).elim
  · intro hv
    have hle : before U w a ≤ before U w b := by
      rw [hka, hkb]
      exact before_mono_of_pos_lt (U := U) hv
    have hlt : before U w a < before U w b := lt_of_le_of_ne hle hgap
    rcases lt_trichotomy (w.symm a).val (w.symm b).val with hw | hw | hw
    · exact hw
    · exact (hab (w.symm.injective (Fin.ext hw))).elim
    · have hle' := before_mono_of_pos_lt (U := U) hw
      have hfalse : before U w a < before U w a := lt_of_lt_of_le hlt hle'
      exact (Nat.lt_irrefl _ hfalse).elim

lemma pos_lt_iff_of_sameBlock_of_not_sameGap {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hblock : SameBlock U w v) {a b : Fin m}
    (hnot : ¬(a ∉ U ∧ b ∉ U ∧ before U w a = before U w b)) :
    (w.symm a).val < (w.symm b).val ↔ (v.symm a).val < (v.symm b).val := by
  have hkey := sameBlock_iff_blockKey.mp hblock
  have hka := congrFun hkey a
  have hkb := congrFun hkey b
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U
    · exact hblock.1 a ha b hb
    · rw [lt_iff_before_lt (σ := w) ha hb, lt_iff_before_lt (σ := v) ha hb,
        hka, hkb]
  · by_cases hb : b ∈ U
    · rw [lt_iff_before_le (σ := w) ha hb, lt_iff_before_le (σ := v) ha hb,
        hka, hkb]
    · apply pos_lt_iff_of_sameBlock_of_before_ne hblock ha hb
      intro heq
      exact hnot ⟨ha, hb, heq⟩

/-- A strict drop between two positions forces an adjacent descent between them. -/
lemma exists_adjacent_descent_nat (f : ℕ → ℕ) (d p q : ℕ)
    (hd : q - p = d) (hpq : p < q) (hlabel : f q < f p) :
    ∃ i : ℕ, p ≤ i ∧ i + 1 ≤ q ∧ f (i + 1) < f i := by
  induction d using Nat.strong_induction_on generalizing p q with
  | ind d ih =>
      by_cases hq : q = p + 1
      · have hi : p + 1 ≤ q := by omega
        refine ⟨p, Nat.le_refl p, hi, ?_⟩
        rw [hq] at hlabel
        exact hlabel
      · have hp1q : p + 1 < q := by omega
        by_cases hstep : f (p + 1) < f p
        · have hi : p + 1 ≤ q := by omega
          exact ⟨p, Nat.le_refl p, hi, hstep⟩
        · have hlabel' : f q < f (p + 1) :=
            lt_of_lt_of_le hlabel (Nat.le_of_not_gt hstep)
          have hdist : q - (p + 1) < d := by omega
          obtain ⟨i, hpi, hiq, hi⟩ :=
            ih (q - (p + 1)) hdist (p + 1) q rfl hp1q hlabel'
          have hpi' : p ≤ i := by omega
          exact ⟨i, hpi', hiq, hi⟩

lemma before_mono_of_pos_le {U : Finset (Fin m)} {w : Equiv.Perm (Fin m)}
    {a b : Fin m} (h : (w.symm a).val ≤ (w.symm b).val) :
    before U w a ≤ before U w b := by
  unfold before
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, le_trans hx.2 h⟩

lemma exists_adjacent_descent_fin (w : Equiv.Perm (Fin m)) {p q : Fin m}
    (hpq : p.val < q.val) (hlabel : w q < w p) :
    ∃ e : Edge m, p.val ≤ e.pos.val ∧ e.succ.val ≤ q.val ∧ IsDescent w e := by
  let f : ℕ → ℕ := fun i => if hi : i < m then (w ⟨i, hi⟩).val else 0
  have hfp : f p.val = (w p).val := by
    unfold f
    rw [dif_pos p.isLt]
  have hfq : f q.val = (w q).val := by
    unfold f
    rw [dif_pos q.isLt]
  have hlabel' : f q.val < f p.val := by
    rw [hfp, hfq]
    exact hlabel
  obtain ⟨i, hpi, hiq, hi⟩ := exists_adjacent_descent_nat f (q.val - p.val)
    p.val q.val rfl hpq hlabel'
  have him : i < m := by omega
  have hisucc : i + 1 < m := by omega
  let e : Edge m := ⟨⟨i, him⟩, hisucc⟩
  have hfi : f i = (w e.pos).val := by
    unfold f
    rw [dif_pos him]
  have hfis : f (i + 1) = (w e.succ).val := by
    unfold f
    rw [dif_pos hisucc]
    rfl
  refine ⟨e, hpi, hiq, ?_⟩
  rw [hfi, hfis] at hi
  exact hi

/-- Within one outside gap, a descent-covered word has no inverted pair. -/
lemma not_mem_InvSet_of_sameGap_of_descentCover {U : Finset (Fin m)}
    {w : Equiv.Perm (Fin m)} {a b : Fin m}
    (ha : a ∉ U) (hb : b ∉ U) (hgap : before U w a = before U w b)
    (hcover : DescentCover w U) : (a, b) ∉ InvSet w := by
  intro hp
  rw [mem_InvSet] at hp
  rcases hp with ⟨hab, hpos⟩
  let p : Fin m := w.symm a
  let q : Fin m := w.symm b
  have hpword : w p = a := Equiv.apply_symm_apply w a
  have hqword : w q = b := Equiv.apply_symm_apply w b
  have hpq : p.val < q.val := hpos
  have hlabel : w q < w p := by
    rw [hpword, hqword]
    exact hab
  obtain ⟨e, hpe, heq, hedesc⟩ := exists_adjacent_descent_fin w hpq hlabel
  have hes : e.succ.val = e.pos.val + 1 := rfl
  have outside : ∀ r : ℕ, ∀ hr : r < m, p.val ≤ r → r ≤ q.val →
      w ⟨r, hr⟩ ∉ U := by
    intro r hr hpr hrq hxU
    let x : Fin m := w ⟨r, hr⟩
    have hxpos : (w.symm x).val = r := by
      exact congrArg Fin.val (Equiv.symm_apply_apply w ⟨r, hr⟩)
    have hax : before U w a ≤ before U w x := by
      apply before_mono_of_pos_le
      rw [hxpos]
      exact hpr
    have hrne : r ≠ q.val := by
      intro heq
      have hposeq : (⟨r, hr⟩ : Fin m) = q := by
        apply Fin.ext
        exact heq
      have hxeq : x = b := by
        rw [show x = w ⟨r, hr⟩ from rfl, hposeq, hqword]
      exact hb (hxeq ▸ hxU)
    have hrlt : r < q.val := lt_of_le_of_ne hrq hrne
    have hxb : before U w x < before U w b := by
      apply before_lt_of_pos_lt_of_mem_left hxU
      rw [hxpos]
      exact hrlt
    have hlt : before U w a < before U w b := lt_of_le_of_lt hax hxb
    have hfalse : before U w b < before U w b := by
      rwa [hgap] at hlt
    exact (Nat.lt_irrefl _ hfalse).elim
  have hposU : w e.pos ∉ U := by
    have hleft : p.val ≤ e.pos.val := hpe
    have hright : e.pos.val ≤ q.val := by omega
    exact outside e.pos.val e.pos.isLt hleft hright
  have hsuccU : w e.succ ∉ U := by
    have hleft : p.val ≤ e.succ.val := by omega
    have hright : e.succ.val ≤ q.val := heq
    exact outside e.succ.val e.succ.isLt hleft hright
  rcases hcover e hedesc with hmem | hmem
  · exact hposU hmem
  · exact hsuccU hmem

lemma InvSet_subset_of_sameBlock_of_descentCover {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hblock : SameBlock U w v)
    (hcover : DescentCover w U) : InvSet w ⊆ InvSet v := by
  rintro ⟨a, b⟩ hp
  rw [mem_InvSet] at hp ⊢
  rcases hp with ⟨hab, hwpos⟩
  refine ⟨hab, ?_⟩
  by_contra hvnot
  have habne : a ≠ b := by
    intro heq
    subst b
    exact (Nat.lt_irrefl _ hab).elim
  have hvne : (v.symm a).val ≠ (v.symm b).val := by
    intro heq
    exact habne (v.symm.injective (Fin.ext heq))
  have hvle : (v.symm b).val ≤ (v.symm a).val := Nat.le_of_not_gt hvnot
  have hvpos : (v.symm b).val < (v.symm a).val :=
    lt_of_le_of_ne hvle (Ne.symm hvne)
  by_cases hgap : a ∉ U ∧ b ∉ U ∧ before U w a = before U w b
  · rcases hgap with ⟨ha, hb, hbefore⟩
    exact not_mem_InvSet_of_sameGap_of_descentCover ha hb hbefore hcover
      (mem_InvSet a b |>.mpr ⟨hab, hwpos⟩)
  · have hfixed := pos_lt_iff_of_sameBlock_of_not_sameGap hblock hgap
    exact (lt_asymm (hfixed.mp hwpos) hvpos).elim

lemma pos_lt_iff_of_InvSet_eq {w v : Equiv.Perm (Fin m)}
    (hset : InvSet w = InvSet v) (a b : Fin m) :
    (w.symm a).val < (w.symm b).val ↔ (v.symm a).val < (v.symm b).val := by
  have forward : ∀ {x y : Fin m},
      (w.symm x).val < (w.symm y).val → (v.symm x).val < (v.symm y).val := by
    intro x y hw
    by_contra hv
    have hxyne : x ≠ y := by
      intro heq
      subst y
      exact (Nat.lt_irrefl _ hw).elim
    have hvne : (v.symm y).val ≠ (v.symm x).val := by
      intro heq
      apply hxyne
      exact v.symm.injective (Fin.ext heq.symm)
    have hvle : (v.symm y).val ≤ (v.symm x).val := Nat.le_of_not_gt hv
    have hvpos : (v.symm y).val < (v.symm x).val :=
      lt_of_le_of_ne hvle hvne
    rcases lt_trichotomy x.val y.val with hxy | hxy | hxy
    · have hmemv : (y, x) ∈ InvSet v := (mem_InvSet y x).mpr ⟨hxy, hvpos⟩
      have hmemw : (y, x) ∈ InvSet w := by rwa [hset]
      have hw' := (mem_InvSet y x).mp hmemw
      exact (lt_asymm hw hw'.2).elim
    · exact hxyne (Fin.ext hxy)
    · have hmemw : (x, y) ∈ InvSet w := (mem_InvSet x y).mpr ⟨hxy, hw⟩
      have hmemv : (x, y) ∈ InvSet v := by rwa [hset] at hmemw
      have hv' := (mem_InvSet x y).mp hmemv
      exact (lt_asymm hvpos hv'.2).elim
  constructor
  · exact forward
  · intro hv
    have hsetsymm : InvSet v = InvSet w := hset.symm
    have backward : ∀ {x y : Fin m},
        (v.symm x).val < (v.symm y).val → (w.symm x).val < (w.symm y).val := by
      intro x y hxy
      by_contra hw
      have hxyne : x ≠ y := by
        intro heq
        subst y
        exact (Nat.lt_irrefl _ hxy).elim
      have hwne : (w.symm y).val ≠ (w.symm x).val := by
        intro heq
        apply hxyne
        exact w.symm.injective (Fin.ext heq.symm)
      have hwle : (w.symm y).val ≤ (w.symm x).val := Nat.le_of_not_gt hw
      have hwpos : (w.symm y).val < (w.symm x).val :=
        lt_of_le_of_ne hwle hwne
      rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · have hmemw : (y, x) ∈ InvSet w := (mem_InvSet y x).mpr ⟨hlt, hwpos⟩
        have hmemv : (y, x) ∈ InvSet v := by rwa [hsetsymm]
        have hxy' := (mem_InvSet y x).mp hmemv
        exact (lt_asymm hxy hxy'.2).elim
      · exact hxyne (Fin.ext heq)
      · have hmemv : (x, y) ∈ InvSet v := (mem_InvSet x y).mpr ⟨hgt, hxy⟩
        have hmemw : (x, y) ∈ InvSet w := by rwa [hsetsymm] at hmemv
        have hw' := (mem_InvSet x y).mp hmemw
        exact (lt_asymm hwpos hw'.2).elim
    exact backward hv

lemma eq_of_sameBlock_of_descentCover_of_invCount_eq {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hblock : SameBlock U w v)
    (hcover : DescentCover w U) (hinv : invCount w = invCount v) : w = v := by
  have hsub := InvSet_subset_of_sameBlock_of_descentCover hblock hcover
  have hcard : (InvSet v).card ≤ (InvSet w).card := by
    exact hinv.ge
  have hset : InvSet w = InvSet v := Finset.eq_of_subset_of_card_le hsub hcard
  exact perm_eq_of_lt_iff (fun y x => pos_lt_iff_of_InvSet_eq hset y x)

lemma invCount_le_of_sameBlock_of_descentCover {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hblock : SameBlock U w v)
    (hcover : DescentCover w U) : invCount w ≤ invCount v := by
  exact Finset.card_le_card (InvSet_subset_of_sameBlock_of_descentCover hblock hcover)

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

/-- If the standard top slots are not all descents, the greedy path construction
supplies a descent cover of cardinality strictly below `q`. -/
lemma exists_descentCover_card_lt_of_not_allDescents_top {q : ℕ}
    (w : Equiv.Perm (Fin (2 * q))) (hred : ¬ AllDescents w (topEdgeList q)) :
    ∃ U : Finset (Fin (2 * q)), DescentCover w U ∧ U.card < q := by
  let f : ℕ → ℕ := fun i => if hi : i < 2 * q then (w ⟨i, hi⟩).val else 0
  let C := (pathCover f (2 * q)).1
  let M := (pathCover f (2 * q)).2
  have hspec := pathCover_spec f (2 * q)
  have hlen : C.length = M.length := hspec.1
  have hC : CoverSpec f (2 * q) 0 C := hspec.2.1
  have hM : MatchingSpec f (2 * q) 0 M := hspec.2.2
  have hMlen : M.length < q := by
    by_contra hnot
    have hqM : q ≤ M.length := by omega
    let N := M.take q
    have hN : MatchingSpec f (2 * q) 0 N :=
      MatchingSpec.sublist (List.take_sublist q M) hM
    have hNlen : N.length = q := by
      dsimp [N]
      rw [List.length_take, min_eq_left hqM]
    have hendnodup : (edgeEndpoints N).Nodup :=
      nodup_edgeEndpoints_of_disjoint hN.nodup hN.disjoint hN.succ
    have hbound : ∀ x ∈ edgeEndpoints N, x < 2 * q := by
      intro x hx
      obtain ⟨e, he, hx | hx⟩ := mem_edgeEndpoints_iff.mp hx
      · rw [hx]
        have hlt := hN.lt e he
        have hs := hN.succ e he
        exact by omega
      · rw [hx]
        exact hN.lt e he
    have hcoverpos : ∀ x : Fin (2 * q), x.val ∈ edgeEndpoints N :=
      mem_of_length_edgeEndpoints hendnodup hNlen hbound
    have htopmem : ∀ i : Fin q, (2 * i.val, 2 * i.val + 1) ∈ N :=
      top_natEdge_mem_of_endpoint_cover hcoverpos hN.nodup hN.disjoint hN.succ
    apply hred
    unfold AllDescents
    intro e he
    rw [topEdgeList, List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    have hmemN := htopmem i
    have hmemM : (2 * i.val, 2 * i.val + 1) ∈ M :=
      List.mem_of_mem_take hmemN
    have hd := hM.descent _ hmemM
    have hfi : f (topLeft i).val = (w (topLeft i)).val := by
      unfold f
      rw [dif_pos (topLeft i).isLt]
    have hfis : f (topRight i).val = (w (topRight i)).val := by
      unfold f
      rw [dif_pos (topRight i).isLt]
    have hfi' : f (2 * i.val) = (w (topLeft i)).val := by
      simpa only [topLeft] using hfi
    have hfis' : f (2 * i.val + 1) = (w (topRight i)).val := by
      simpa only [topRight] using hfis
    dsimp only [Prod.fst, Prod.snd] at hd
    rw [hfi', hfis'] at hd
    exact hd
  let U : Finset (Fin (2 * q)) := C.toFinset.attach.image (fun c =>
    w ⟨c.val, hC.lt c.val (List.mem_toFinset.mp c.property)⟩)
  have mem_U_of_pos : ∀ r : ℕ, ∀ hr : r < 2 * q, r ∈ C →
      w ⟨r, hr⟩ ∈ U := by
    intro r hr hc
    apply Finset.mem_image.mpr
    let c : {x // x ∈ C.toFinset} := ⟨r, List.mem_toFinset.mpr hc⟩
    refine ⟨c, Finset.mem_attach _ _, ?_⟩
    rfl
  refine ⟨U, ?_, ?_⟩
  · intro e he
    have hdescf : f e.succ.val < f e.pos.val := by
      have hfp : f e.pos.val = (w e.pos).val := by
        unfold f
        rw [dif_pos e.pos.isLt]
      have hfs : f e.succ.val = (w e.succ).val := by
        unfold f
        rw [dif_pos e.succ.isLt]
      rw [hfp, hfs]
      exact he
    obtain ⟨c, hc, hce | hce⟩ :=
      hC.covers e.pos.val (Nat.zero_le _) e.lt hdescf
    · left
      have hc' : e.pos.val ∈ C := by rwa [← hce]
      simpa only [Fin.eta] using mem_U_of_pos e.pos.val e.pos.isLt hc'
    · right
      have hc' : e.succ.val ∈ C := by
        change e.pos.val + 1 ∈ C
        rwa [← hce]
      simpa only [Fin.eta] using mem_U_of_pos e.succ.val e.succ.isLt hc'
  · have hUcard : U.card ≤ C.length := by
      calc
        U.card ≤ C.toFinset.attach.card := Finset.card_image_le
        _ = C.toFinset.card := Finset.card_attach
        _ ≤ C.length := List.toFinset_card_le C
    have hCl : C.length < q := by
      rw [hlen]
      exact hMlen
    exact lt_of_le_of_lt hUcard hCl

end Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]

/-- Vanishing of every staircase block sum below the top level. -/
def LowMarginalKernel {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F) : Prop :=
  ∀ U : Finset (Fin (2 * q)), U.card < q →
    ∀ σ : Equiv.Perm (Fin (2 * q)), partSum α U σ = 0

/-- A word is top-reduced when at least one standard slot is not a descent. -/
def TopReduced {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) : Prop :=
  ¬ AllDescents w (topEdgeList q)

/-- The maximal-inversion argument kills every reduced low-kernel vector. -/
lemma eq_zero_of_lowMarginalKernel_of_topReducedSupport
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hker : LowMarginalKernel α)
    (hred : ∀ w : Equiv.Perm (Fin (2 * q)), α w ≠ 0 → TopReduced w) : α = 0 := by
  by_contra hα
  let S : Finset (Equiv.Perm (Fin (2 * q))) :=
    Finset.univ.filter (fun w => α w ≠ 0)
  have hex : ∃ w : Equiv.Perm (Fin (2 * q)), α w ≠ 0 := by
    by_contra hn
    apply hα
    funext w
    by_contra hw
    exact hn ⟨w, hw⟩
  have hS : S.Nonempty := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨w, hwS, hmax⟩ := Finset.exists_max_image S invCount hS
  have hwα : α w ≠ 0 := (Finset.mem_filter.mp hwS).2
  have hwred : TopReduced w := hred w hwα
  obtain ⟨U, hUcover, hUcard⟩ :=
    exists_descentCover_card_lt_of_not_allDescents_top w hwred
  have hunique : ∀ σ : Equiv.Perm (Fin (2 * q)),
      SameBlock U w σ → α σ ≠ 0 → σ = w := by
    intro σ hblock hσα
    have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσα⟩
    have hle₁ : invCount w ≤ invCount σ :=
      invCount_le_of_sameBlock_of_descentCover (w := w) (v := σ) hblock hUcover
    have hle₂ : invCount σ ≤ invCount w := hmax σ hσS
    have heq : invCount w = invCount σ := le_antisymm hle₁ hle₂
    exact (eq_of_sameBlock_of_descentCover_of_invCount_eq
      (w := w) (v := σ) hblock hUcover heq).symm
  have hpart : partSum α U w = α w :=
    partSum_eq_base_of_support_unique hunique
  have hzero := hker U hUcard w
  rw [hpart] at hzero
  exact hwα hzero

end Zpd.PaperM2.CubeFiltration
