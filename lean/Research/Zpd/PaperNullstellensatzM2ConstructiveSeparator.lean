import Research.Zpd.PaperNullstellensatzM2UniformTarget

/-!
# A constructive common position cover for a word and a top cube

The proof three-colors the union of a word path and the cube's slot matching.
A color class of size four is then placed on the left side of the cube slots.
No finite enumeration or relabelling is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.UniformTarget

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.TargetIncidence

universe u
variable {F : Type u} [Field F]

/-- Two labels are matched when they occupy the two positions of one top slot. -/
def SlotEdge {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) (x y : Fin (2 * q)) : Prop :=
  ∃ i : Fin q,
    (x = w (topLeft i) ∧ y = w (topRight i)) ∨
      (x = w (topRight i) ∧ y = w (topLeft i))

/-- A label has at most one partner in the top-slot matching. -/
lemma slotEdge_unique {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) {x y z : Fin (2 * q)}
    (hy : SlotEdge w x y) (hz : SlotEdge w x z) : y = z := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hz
  rcases hi with ⟨hxi, hyi⟩ | ⟨hxi, hyi⟩ <;>
    rcases hj with ⟨hxj, hzj⟩ | ⟨hxj, hzj⟩
  · have hij : i = j := (topSlots q).left_inj (w.injective (hxi.symm.trans hxj))
    subst j
    exact hyi.trans hzj.symm
  · have hpos : topLeft i = topRight j := w.injective (hxi.symm.trans hxj)
    exact ((topSlots q).left_ne_right i j hpos).elim
  · have hpos : topRight i = topLeft j := w.injective (hxi.symm.trans hxj)
    exact ((topSlots q).left_ne_right j i hpos.symm).elim
  · have hij : i = j := (topSlots q).right_inj (w.injective (hxi.symm.trans hxj))
    subst j
    exact hyi.trans hzj.symm

/-- A coloring is proper on the consecutive edges of a word. -/
def PathProper {n q : ℕ} (τ : Fin n → Fin (2 * q)) (c : Fin (2 * q) → Fin 3) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n),
    c (τ i) ≠ c (τ (⟨i.val + 1, hi⟩ : Fin n))

/-- A coloring is proper when the two labels in every top slot differ. -/
def SlotProper {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (c : Fin (2 * q) → Fin 3) : Prop :=
  ∀ i : Fin q, c (w (topLeft i)) ≠ c (w (topRight i))

/-- Every label has a partner in its top slot. -/
lemma exists_slotEdge {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) (x : Fin (2 * q)) :
    ∃ y, SlotEdge w x y := by
  rcases (topSlots q).complete (w.symm x) with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨w (topRight i), i, Or.inl ⟨?_, rfl⟩⟩
    change w.symm x = topLeft i at hi
    rw [← hi, Equiv.apply_symm_apply]
  · refine ⟨w (topLeft i), i, Or.inr ⟨?_, rfl⟩⟩
    change w.symm x = topRight i at hi
    rw [← hi, Equiv.apply_symm_apply]

/-- Three colors suffice for a word path together with a fixed slot matching.
The induction adds the first word vertex; only its successor and slot partner
can already forbid a color. -/
theorem exists_pathSlot_coloring {q : ℕ} (w : Equiv.Perm (Fin (2 * q))) :
    ∀ {n : ℕ} (τ : Fin n → Fin (2 * q)), Function.Injective τ →
      ∃ c : Fin (2 * q) → Fin 3, PathProper τ c ∧ SlotProper w c := by
  intro n
  induction n with
  | zero =>
      intro τ _hτ
      let c : Fin (2 * q) → Fin 3 := fun x =>
        if (w.symm x).val % 2 = 0 then 0 else 1
      have hpath : PathProper τ c := by
        intro i hi
        have hfalse : i.val + 1 < 0 := hi
        exact (Nat.not_lt_zero _ hfalse).elim
      have hslot : SlotProper w c := by
        intro i
        simp only [c, Equiv.symm_apply_apply, topLeft, topRight]
        have heven : (2 * i.val) % 2 = 0 := Nat.mul_mod_right 2 i.val
        have hodd : (2 * i.val + 1) % 2 = 1 := by omega
        rw [heven, hodd]
        exact zero_ne_one
      exact ⟨c, hpath, hslot⟩
  | succ n ih =>
      intro τ hτ
      let tail : Fin n → Fin (2 * q) := fun j => τ j.succ
      have htail : Function.Injective tail := by
        intro i j hij
        apply Fin.ext
        have hsucc := congrArg Fin.val (hτ hij)
        simp only [Fin.val_succ] at hsucc
        exact Nat.succ.inj hsucc
      obtain ⟨c, hcpath, hcslot⟩ := ih tail htail
      let x : Fin (2 * q) := τ 0
      obtain ⟨y, hy⟩ := exists_slotEdge w x
      let nextColor : Fin 3 := if hn : 0 < n then
        c (τ (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1))) else 0
      let forbidden : Finset (Fin 3) := {nextColor, c y}
      have hforbidden : forbidden.card < (Finset.univ : Finset (Fin 3)).card := by
        calc
          forbidden.card ≤ 2 := Finset.card_le_two
          _ < 3 := by omega
          _ = Finset.univ.card := by simp
      obtain ⟨k, _hkuniv, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hforbidden
      have hknext : k ≠ nextColor := by
        intro heq
        apply hk
        simp only [forbidden, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl heq
      have hkmate : k ≠ c y := by
        intro heq
        apply hk
        simp only [forbidden, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr heq
      let c' : Fin (2 * q) → Fin 3 := Function.update c x k
      refine ⟨c', ?_, ?_⟩
      · intro i hi
        revert hi
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          by_cases hn : 0 < n
          · let jone : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
            have hidx : (⟨(0 : Fin (n + 1)).val + 1, hi⟩ : Fin (n + 1)) = jone :=
              Fin.ext rfl
            rw [hidx]
            have hjnex : τ jone ≠ x := by
              intro heq
              have hzero := hτ heq
              have hval := congrArg Fin.val hzero
              have hfalse : 1 = 0 := hval
              exact one_ne_zero hfalse
            change Function.update c x k (τ 0) ≠ Function.update c x k (τ jone)
            rw [show τ 0 = x from rfl, Function.update_self,
              Function.update_of_ne hjnex]
            have hcolor : nextColor = c (τ jone) := by
              unfold nextColor
              rw [dite_eq_left hn]
            rw [← hcolor]
            exact hknext
          · have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn
            subst n
            have hfalse : (0 : Fin 1).val + 1 < 1 := hi
            exact (Nat.lt_irrefl 1 hfalse).elim
        · intro hi
          have hj : j.val + 1 < n := by
            have hi' := hi
            simp only [Fin.val_succ] at hi'
            exact Nat.succ_lt_succ_iff.mp hi'
          let jnext : Fin n := ⟨j.val + 1, hj⟩
          have hidx : (⟨j.succ.val + 1, hi⟩ : Fin (n + 1)) = jnext.succ :=
            Fin.ext rfl
          rw [hidx]
          have hjne : tail j ≠ x := by
            intro heq
            have hzero := hτ heq
            exact Fin.succ_ne_zero j hzero
          have hjnextne : tail jnext ≠ x := by
            intro heq
            have hzero := hτ heq
            exact Fin.succ_ne_zero jnext hzero
          change Function.update c x k (tail j) ≠ Function.update c x k (tail jnext)
          rw [Function.update_of_ne hjne, Function.update_of_ne hjnextne]
          exact hcpath j hj
      · intro i
        change Function.update c x k (w (topLeft i)) ≠
          Function.update c x k (w (topRight i))
        by_cases hl : w (topLeft i) = x
        · have hrne : w (topRight i) ≠ x := by
            intro hr
            have hpos : topRight i = topLeft i := w.injective (hr.trans hl.symm)
            exact (topSlots q).left_ne_right i i hpos.symm
          have hyi : y = w (topRight i) := slotEdge_unique w hy
            ⟨i, Or.inl ⟨hl.symm, rfl⟩⟩
          rw [hl, Function.update_self, Function.update_of_ne hrne, ← hyi]
          exact hkmate
        · by_cases hr : w (topRight i) = x
          · have hyi : y = w (topLeft i) := slotEdge_unique w hy
              ⟨i, Or.inr ⟨hr.symm, rfl⟩⟩
            rw [hr, Function.update_self, Function.update_of_ne hl, ← hyi]
            exact hkmate.symm
          · rw [Function.update_of_ne hl, Function.update_of_ne hr]
            exact hcslot i


/-- At depth five, some four labels are independent in both the word path and
the slot matching. -/
lemma exists_four_pathSlot_independent (w τ : Equiv.Perm (Fin 10)) :
    ∃ Q : Finset (Fin 10), Q.card = 4 ∧
      (∀ (i : Fin 10) (hi : i.val + 1 < 10),
        τ i ∉ Q ∨ τ (⟨i.val + 1, hi⟩ : Fin 10) ∉ Q) ∧
      (∀ i : Fin 5, ¬ (w (topLeft i) ∈ Q ∧ w (topRight i) ∈ Q)) := by
  obtain ⟨c, hpath, hslot⟩ := exists_pathSlot_coloring (q := 5) w τ τ.injective
  have hnine : Fintype.card (Fin 3) * 3 < Fintype.card (Fin 10) := by
    exact of_decide_eq_true rfl
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c hnine
  have hfour : 4 ≤ ({x | c x = k} : Finset (Fin 10)).card := Nat.succ_le_iff.mpr hk
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hfour
  have hQcolor : ∀ x ∈ Q, c x = k := by
    intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hQsub hx
  refine ⟨Q, hQcard, ?_, ?_⟩
  · intro i hi
    by_cases hleft : τ i ∈ Q
    · right
      intro hright
      have hne := hpath i hi
      apply hne
      rw [hQcolor _ hleft, hQcolor _ hright]
    · exact Or.inl hleft
  · intro i hboth
    have hne := hslot i
    apply hne
    rw [hQcolor _ hboth.1, hQcolor _ hboth.2]

/-- In the retained-first private word, every right slot position is outside
the retained set, provided the set meets each slot at most once. -/
lemma privateBase_right_notMem {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (Q : Finset (Fin (2 * q)))
    (hQ : ∀ i : Fin q, ¬ (w (topLeft i) ∈ Q ∧ w (topRight i) ∈ Q)) (i : Fin q) :
    privateBase w Q (topRight i) ∉ Q := by
  have h := privateWord_on_edge (topEdgeList q) (disjointEdges_topEdgeList q)
    w w Q (topEdge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  change (privateBase w Q (topLeft i) =
      if w (topLeft i) ∈ Q then w (topLeft i) else w (topRight i)) ∧
    (privateBase w Q (topRight i) =
      if w (topLeft i) ∈ Q then w (topRight i) else w (topLeft i)) at h
  rw [h.2]
  by_cases hl : w (topLeft i) ∈ Q
  · rw [ite_eq_left hl]
    intro hr
    exact hQ i ⟨hl, hr⟩
  · rw [ite_eq_right hl]
    exact hl

/-- The complement of the retained set is a position cover of its private
word, because every adjacent pair contains a right slot position. -/
lemma positionCover_compl_privateBase {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (Q : Finset (Fin (2 * q)))
    (hQ : ∀ i : Fin q, ¬ (w (topLeft i) ∈ Q ∧ w (topRight i) ∈ Q)) :
    PositionCover (privateBase w Q) Qᶜ := by
  intro p hp
  rcases (topSlots q).complete p with ⟨i, hi⟩ | ⟨i, hi⟩
  · change p = topLeft i at hi
    subst p
    right
    have hidx : (⟨(topLeft i).val + 1, hp⟩ : Fin (2 * q)) = topRight i := by
      apply Fin.ext
      simp only [topLeft, topRight]
    rw [hidx]
    exact Finset.mem_compl.mpr (privateBase_right_notMem w Q hQ i)
  · change p = topRight i at hi
    subst p
    left
    exact Finset.mem_compl.mpr (privateBase_right_notMem w Q hQ i)

/-- A path-independent label set has a complementary position cover. -/
lemma positionCover_compl_of_path_independent {q : ℕ} (τ : Equiv.Perm (Fin (2 * q)))
    (Q : Finset (Fin (2 * q)))
    (hQ : ∀ (i : Fin (2 * q)) (hi : i.val + 1 < 2 * q),
      τ i ∉ Q ∨ τ (⟨i.val + 1, hi⟩ : Fin (2 * q)) ∉ Q) :
    PositionCover τ Qᶜ := by
  intro i hi
  rcases hQ i hi with hl | hr
  · exact Or.inl (Finset.mem_compl.mpr hl)
  · exact Or.inr (Finset.mem_compl.mpr hr)

/-- The retained-first private word is always in the support of its cube. -/
lemma topCube_privateBase_ne_zero {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    (Q : Finset (Fin (2 * q))) :
    topCube (F := F) w (privateBase w Q) ≠ 0 := by
  have hrel := cubeVec_privateWord (F := F) (topEdgeList q)
    (disjointEdges_topEdgeList q) w w Q (privateBase w Q)
  change topCube (F := F) (privateBase w Q) (privateBase w Q) =
    privateSign (F := F) (topEdgeList q) w Q *
      topCube (F := F) w (privateBase w Q) at hrel
  unfold topCube at hrel
  rw [cubeVec_base (F := F) (topEdgeList q) (disjointEdges_topEdgeList q)] at hrel
  intro hzero
  unfold topCube at hzero
  rw [hzero, mul_zero] at hrel
  exact one_ne_zero hrel

/-- Every word and every depth-five top cube have a common six-label
isolating partition at some support word of the cube. -/
theorem exists_common_isolating_cover (w τ : Equiv.Perm (Fin 10)) :
    ∃ (σ : Equiv.Perm (Fin 10)) (U : Finset (Fin 10)),
      topCube (F := F) (q := 5) w σ ≠ 0 ∧ U.card < 7 ∧
        Isolates U σ ∧ Isolates U τ := by
  obtain ⟨Q, hQcard, hτQ, hwQ⟩ := exists_four_pathSlot_independent w τ
  let σ : Equiv.Perm (Fin 10) := privateBase (q := 5) w Q
  have hσcover : PositionCover σ Qᶜ := by
    dsimp only [σ]
    exact positionCover_compl_privateBase (q := 5) w Q hwQ
  have hτcover : PositionCover τ Qᶜ :=
    positionCover_compl_of_path_independent (q := 5) τ Q hτQ
  have hcard : Qᶜ.card = 6 := by
    rw [Finset.card_compl, hQcard, Fintype.card_fin]
  have hlt : Qᶜ.card < 7 := by
    rw [hcard]
    exact of_decide_eq_true rfl
  have hσne : topCube (F := F) (q := 5) w σ ≠ 0 := by
    dsimp only [σ]
    exact topCube_privateBase_ne_zero (F := F) (q := 5) w Q
  exact ⟨σ, Qᶜ, hσne, hlt,
    isolates_of_positionCover hσcover, isolates_of_positionCover hτcover⟩

/-- The uniform-target separator holds unconditionally, for arbitrary label
sets. Its proof does not use the run-pattern hypotheses. -/
theorem topCubeSeparatorCertificate (A T : Finset (Fin 10)) :
    TopCubeSeparatorCertificate F A T := by
  intro w _htarget τ _hTbound _hTodd _hTCbound _hTCodd
  exact exists_common_isolating_cover w.val τ

/-- The uniform-target branch is impossible without any finite-certificate
premise. -/
theorem false_of_uniform_target
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4) : False := by
  exact false_of_uniform_target_of_topCubeSeparatorCertificate hP hK hconfig hno
    (topCubeSeparatorCertificate A T)

end Zpd.PaperM2.UniformTarget
