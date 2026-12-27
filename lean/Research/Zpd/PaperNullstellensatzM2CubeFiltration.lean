import Research.Zpd.PaperNullstellensatzM2TopStratum

open scoped BigOperators
open Classical

open Zpd.PaperM2.CubeFiltration

namespace Zpd.PaperM2.CubeFiltrationKernel

/-- Two path-edge indices are disjoint when their edges share no vertex. -/
def EdgeIdxDisjoint {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 < j.val ∨ j.val + 1 < i.val

/-- Path vertex-cover / matching lemma: every set of edges of the path on
`n + 1` vertices indexed by `Fin n` admits a vertex cover `C` and a
pairwise-disjoint subset `M` of the edges with `|C| = |M|`. -/
theorem path_vertex_cover_matching :
    ∀ n : ℕ, ∀ D : Finset (Fin n),
      ∃ C : Finset (Fin (n + 1)), ∃ M : Finset (Fin n),
        M ⊆ D ∧
        (∀ i ∈ D, (i.castSucc : Fin (n + 1)) ∈ C ∨ i.succ ∈ C) ∧
        (∀ i ∈ M, ∀ j ∈ M, i ≠ j → EdgeIdxDisjoint i j) ∧
        M.card = C.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro D
      cases n with
      | zero =>
          refine ⟨∅, ∅, ?_, ?_, ?_, ?_⟩
          · exact Finset.empty_subset _
          · intro i hi
            exact Fin.elim0 i
          · intro i hi
            exact Fin.elim0 i
          · rfl
      | succ k =>
          let last : Fin (k + 1) := Fin.last k
          by_cases hlast : last ∈ D
          · cases k with
            | zero =>
                refine ⟨{(0 : Fin 2)}, {0}, ?_, ?_, ?_, ?_⟩
                · intro i hi
                  have hiEq : i = 0 := Fin.ext (by omega)
                  have hzero : (0 : Fin (0 + 1)) = last := Fin.ext rfl
                  rw [hiEq, hzero]
                  exact hlast
                · intro i hi
                  have hiEq : i = 0 := Fin.ext (by omega)
                  rw [hiEq]
                  exact Or.inl (Finset.mem_singleton_self 0)
                · intro i hi j hj hij
                  have hiEq : i = 0 := Fin.ext (by omega)
                  have hjEq : j = 0 := Fin.ext (by omega)
                  exact absurd (hiEq.trans hjEq.symm) hij
                · rw [Finset.card_singleton, Finset.card_singleton]
            | succ k' =>
                -- total edges k'+2, vertices Fin (k'+3); last edge index k'+1
                let embE : Fin k' → Fin (k' + 2) := fun i => i.castSucc.castSucc
                let D0 : Finset (Fin k') :=
                  Finset.univ.filter (fun i : Fin k' => embE i ∈ D)
                obtain ⟨C0, M0, hM0sub, hC0cov, hM0disj, hcard0⟩ :=
                  ih k' (by omega) D0
                let embC : Fin (k' + 1) → Fin (k' + 3) := fun x => x.castSucc.castSucc
                let vadd : Fin (k' + 3) := ⟨k' + 1, by omega⟩
                let embM : Fin k' → Fin (k' + 2) := fun i => i.castSucc.castSucc
                let C : Finset (Fin (k' + 3)) :=
                  C0.image embC ∪ {vadd}
                let M : Finset (Fin (k' + 2)) :=
                  M0.image embM ∪ {Fin.last (k' + 1)}
                refine ⟨C, M, ?_, ?_, ?_, ?_⟩
                · -- M ⊆ D
                  intro i hi
                  rcases Finset.mem_union.mp hi with him | hiLast
                  · rcases Finset.mem_image.mp him with ⟨i0, hi0, rfl⟩
                    have hi0D0 : i0 ∈ D0 := hM0sub hi0
                    exact (Finset.mem_filter.mp hi0D0).2
                  · rw [Finset.mem_singleton.mp hiLast]
                    exact hlast
                · -- cover
                  intro i hi
                  by_cases hLastCase : i = Fin.last (k' + 1)
                  · apply Or.inl
                    have hcast : (Fin.castSucc (Fin.last (k' + 1)) : Fin (k' + 3)) = vadd := Fin.ext rfl
                    rw [hLastCase, hcast]
                    exact Finset.mem_union_right _ (Finset.mem_singleton_self vadd)
                  · -- i.val < k'+1
                    have hlt : i.val < k' + 1 := by
                      have hne : i.val ≠ k' + 1 := by
                        intro hval
                        apply hLastCase
                        exact Fin.ext hval
                      have hlt' := i.isLt
                      exact by omega
                    by_cases hEq : i.val = k'
                    · -- i = castSucc (last k'), edge k' covered by vadd
                      apply Or.inr
                      have hsucc : (i.succ : Fin (k' + 3)) = vadd := by
                        apply Fin.ext
                        change i.val + 1 = k' + 1
                        exact by omega
                      rw [hsucc]
                      exact Finset.mem_union_right _ (Finset.mem_singleton_self vadd)
                    · have hltk' : i.val < k' := by omega
                      let i0 : Fin k' := ⟨i.val, hltk'⟩
                      have hi0memD0 : i0 ∈ D0 := by
                        apply Finset.mem_filter.mpr
                        refine ⟨Finset.mem_univ i0, ?_⟩
                        have : embE i0 = i := Fin.ext rfl
                        rw [this]
                        exact hi
                      have hcov0 := hC0cov i0 hi0memD0
                      rcases hcov0 with hc | hc
                      · apply Or.inl
                        apply Finset.mem_union_left
                        apply Finset.mem_image.mpr
                        refine ⟨i0.castSucc, hc, ?_⟩
                        apply Fin.ext
                        change (i0.castSucc.castSucc.castSucc : Fin (k' + 3)).val =
                          (i.castSucc : Fin (k' + 3)).val
                        rfl
                      · apply Or.inr
                        apply Finset.mem_union_left
                        apply Finset.mem_image.mpr
                        refine ⟨i0.succ, hc, ?_⟩
                        apply Fin.ext
                        change (i0.succ.castSucc.castSucc : Fin (k' + 3)).val =
                          (i.succ : Fin (k' + 3)).val
                        change i0.val + 1 = i.val + 1
                        rw [show i0.val = i.val from rfl]
                · -- disjoint
                  intro i hi j hj hij
                  rcases Finset.mem_union.mp hi with him | hiLast <;>
                    rcases Finset.mem_union.mp hj with hjm | hjLast
                  · rcases Finset.mem_image.mp him with ⟨i0, hi0, rfl⟩
                    rcases Finset.mem_image.mp hjm with ⟨j0, hj0, rfl⟩
                    have hne0 : i0 ≠ j0 := by
                      intro h
                      apply hij
                      rw [h]
                    exact hM0disj i0 hi0 j0 hj0 hne0
                  · rcases Finset.mem_image.mp him with ⟨i0, hi0, rfl⟩
                    rw [Finset.mem_singleton.mp hjLast]
                    left
                    change (i0.castSucc.castSucc).val + 1 < (Fin.last (k' + 1)).val
                    change i0.val + 1 < k' + 1
                    have := i0.isLt
                    exact by omega
                  · rcases Finset.mem_image.mp hjm with ⟨j0, hj0, rfl⟩
                    rw [Finset.mem_singleton.mp hiLast]
                    right
                    change (j0.castSucc.castSucc).val + 1 < (Fin.last (k' + 1)).val
                    change j0.val + 1 < k' + 1
                    have := j0.isLt
                    exact by omega
                  · have hiEq : i = Fin.last (k' + 1) := Finset.mem_singleton.mp hiLast
                    have hjEq : j = Fin.last (k' + 1) := Finset.mem_singleton.mp hjLast
                    exact absurd (hiEq.trans hjEq.symm) hij
                · -- card equality
                  have hlastNotM : Fin.last (k' + 1) ∉ M0.image embM := by
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨i0, _, hi0⟩
                    have hval : (embM i0).val = k' + 1 := by rw [hi0]; exact Fin.val_last (k' + 1)
                    change i0.val = k' + 1 at hval
                    have := i0.isLt
                    exact by omega
                  have hvaddNotC : vadd ∉ C0.image embC := by
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
                    have hval : (embC x).val = k' + 1 := by rw [hx]
                    change x.val = k' + 1 at hval
                    have := x.isLt
                    exact by omega
                  have hMc : M.card = M0.card + 1 := by
                    change (M0.image embM ∪ {Fin.last (k' + 1)}).card = M0.card + 1
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hlastNotM),
                      Finset.card_singleton]
                    have hinj : Function.Injective embM := by
                      intro a b hab
                      apply Fin.ext
                      have := congrArg Fin.val hab
                      exact this
                    rw [Finset.card_image_of_injective _ hinj]
                  have hCc : C.card = C0.card + 1 := by
                    change (C0.image embC ∪ {vadd}).card = C0.card + 1
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hvaddNotC),
                      Finset.card_singleton]
                    have hinj : Function.Injective embC := by
                      intro a b hab
                      apply Fin.ext
                      have := congrArg Fin.val hab
                      exact this
                    rw [Finset.card_image_of_injective _ hinj]
                  rw [hMc, hCc, hcard0]
          · -- hlast : last ∉ D
            let D0 : Finset (Fin k) :=
              Finset.univ.filter (fun i : Fin k => (i.castSucc : Fin (k + 1)) ∈ D)
            obtain ⟨C0, M0, hM0sub, hC0cov, hM0disj, hcard0⟩ :=
              ih k (by omega) D0
            let C : Finset (Fin (k + 2)) := C0.image (fun x : Fin (k + 1) => x.castSucc)
            let M : Finset (Fin (k + 1)) := M0.image (fun i : Fin k => i.castSucc)
            refine ⟨C, M, ?_, ?_, ?_, ?_⟩
            · intro i hi
              rcases Finset.mem_image.mp hi with ⟨i0, hi0, rfl⟩
              have hi0D0 : i0 ∈ D0 := hM0sub hi0
              exact (Finset.mem_filter.mp hi0D0).2
            · intro i hi
              have hne : i ≠ Fin.last k := by
                intro h
                apply hlast
                change Fin.last k ∈ D
                exact h ▸ hi
              obtain ⟨i0, hi0eq⟩ := Fin.eq_castSucc_of_ne_last hne
              have hi0memD0 : i0 ∈ D0 := by
                apply Finset.mem_filter.mpr
                refine ⟨Finset.mem_univ i0, ?_⟩
                rw [hi0eq]
                exact hi
              have hcov0 := hC0cov i0 hi0memD0
              rcases hcov0 with hc | hc
              · apply Or.inl
                apply Finset.mem_image.mpr
                refine ⟨i0.castSucc, hc, ?_⟩
                rw [← hi0eq]
              · apply Or.inr
                apply Finset.mem_image.mpr
                refine ⟨i0.succ, hc, ?_⟩
                rw [← hi0eq]
                exact (Fin.succ_castSucc i0).symm
            · intro i hi j hj hij
              rcases Finset.mem_image.mp hi with ⟨i0, hi0, rfl⟩
              rcases Finset.mem_image.mp hj with ⟨j0, hj0, rfl⟩
              have hne0 : i0 ≠ j0 := by
                intro h
                apply hij
                rw [h]
              exact hM0disj i0 hi0 j0 hj0 hne0
            · have hinjM : Function.Injective (fun i : Fin k => (i.castSucc : Fin (k + 1))) := by
                intro a b hab
                exact Fin.castSucc_injective _ hab
              have hinjC : Function.Injective (fun x : Fin (k + 1) => (x.castSucc : Fin (k + 2))) := by
                intro a b hab
                exact Fin.castSucc_injective _ hab
              have hMc : M.card = M0.card := Finset.card_image_of_injective _ hinjM
              have hCc : C.card = C0.card := Finset.card_image_of_injective _ hinjC
              rw [hMc, hCc, hcard0]

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

/-- A retained label set covers every adjacent descent of the word `w`. -/
def DescentCover {m : ℕ} (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) : Prop :=
  ∀ e : Edge m, IsDescent w e → w e.pos ∈ U ∨ w e.succ ∈ U

/-- `w` has `t` pairwise disjoint adjacent descent edges. -/
def HasDisjointDescents {m : ℕ} (w : Equiv.Perm (Fin m)) (t : ℕ) : Prop :=
  ∃ M : Finset (Edge m), M.card = t ∧
    (∀ e ∈ M, IsDescent w e) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → EdgeDisjoint e f)

/-- The path edge at index `i : Fin (m - 1)`. -/
def edgeOfIdx {m : ℕ} (i : Fin (m - 1)) : Edge m :=
  ⟨⟨i.val, lt_of_le_of_lt (Nat.le_succ i.val) (Nat.add_lt_of_lt_sub i.isLt)⟩,
    Nat.add_lt_of_lt_sub i.isLt⟩

lemma edgeOfIdx_pos_val {m : ℕ} (i : Fin (m - 1)) : (edgeOfIdx i).pos.val = i.val := rfl

lemma edgeOfIdx_succ_val {m : ℕ} (i : Fin (m - 1)) : (edgeOfIdx i).succ.val = i.val + 1 := rfl

lemma edgeOfIdx_injective {m : ℕ} : Function.Injective (edgeOfIdx (m := m)) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun e : Edge m => e.pos.val) h

/-- If a word has no `t` pairwise disjoint adjacent descents, then it has a
descent cover of size strictly less than `t`. -/
theorem exists_descentCover_of_not_hasDisjointDescents {m t : ℕ}
    (ht : 1 ≤ t) (w : Equiv.Perm (Fin m)) (hw : ¬ HasDisjointDescents w t) :
    ∃ U : Finset (Fin m), U.card < t ∧ DescentCover w U := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, ?_, ?_⟩
    · have hcard : (∅ : Finset (Fin 0)).card = 0 := rfl
      rw [hcard]
      exact by omega
    · intro e he
      exact Fin.elim0 e.pos
  · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hn : (m - 1) + 1 = m := Nat.sub_add_cancel hmpos
    let D : Finset (Fin (m - 1)) :=
      Finset.univ.filter (fun i : Fin (m - 1) => IsDescent w (edgeOfIdx i))
    obtain ⟨C, M, hMsub, hCcov, hMdisj, hcard⟩ :=
      path_vertex_cover_matching (m - 1) D
    have hMlt : M.card < t := by
      by_contra hnot
      have htle : t ≤ M.card := Nat.le_of_not_gt hnot
      obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq htle
      let E : Finset (Edge m) := M'.image (edgeOfIdx (m := m))
      have hEcard : E.card = t := by
        rw [Finset.card_image_of_injective _ (edgeOfIdx_injective (m := m))]
        exact hM'card
      have hEdesc : ∀ e ∈ E, IsDescent w e := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, hiM', rfl⟩
        have hiM : i ∈ M := hM'sub hiM'
        have hiD : i ∈ D := hMsub hiM
        exact (Finset.mem_filter.mp hiD).2
      have hEdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → EdgeDisjoint e f := by
        intro e he f hf hef
        rcases Finset.mem_image.mp he with ⟨i, hiM', rfl⟩
        rcases Finset.mem_image.mp hf with ⟨j, hjM', rfl⟩
        have hiM : i ∈ M := hM'sub hiM'
        have hjM : j ∈ M := hM'sub hjM'
        have hij : i ≠ j := by
          intro h
          apply hef
          rw [h]
        have hdisj := hMdisj i hiM j hjM hij
        exact hdisj
      exact hw ⟨E, hEcard, hEdesc, hEdisj⟩
    have hClt : C.card < t := by
      rw [← hcard]
      exact hMlt
    let posEmb : Fin ((m - 1) + 1) → Fin m := fun x => Fin.cast hn x
    let U : Finset (Fin m) :=
      C.image (fun x : Fin ((m - 1) + 1) => w (posEmb x))
    have hUcard : U.card < t := by
      have hinj : Function.Injective (fun x : Fin ((m - 1) + 1) => w (posEmb x)) := by
        intro a b hab
        have hcast : posEmb a = posEmb b := w.injective hab
        exact Fin.cast_injective hn hcast
      rw [Finset.card_image_of_injective _ hinj]
      exact hClt
    refine ⟨U, hUcard, ?_⟩
    intro e hdesc
    have hpplus : e.pos.val + 1 < m := e.lt
    have hp_lt : e.pos.val < m - 1 := Nat.lt_sub_of_add_lt hpplus
    let i : Fin (m - 1) := ⟨e.pos.val, hp_lt⟩
    have hiD : i ∈ D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ i, ?_⟩
      have hEdgeEq : edgeOfIdx i = e := by
        apply Edge.ext
        apply Fin.ext
        rfl
      rw [hEdgeEq]
      exact hdesc
    have hcov := hCcov i hiD
    rcases hcov with hc | hc
    · left
      apply Finset.mem_image.mpr
      refine ⟨i.castSucc, hc, ?_⟩
      · apply congrArg w
        apply Fin.ext
        rfl
    · right
      apply Finset.mem_image.mpr
      refine ⟨i.succ, hc, ?_⟩
      · apply congrArg w
        apply Fin.ext
        change i.val + 1 = e.succ.val
        rfl

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

/-- Every adjacent position pair whose two labels are outside `U` is
increasing in `w`. -/
def GapIncreasing {m : ℕ} (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) : Prop :=
  ∀ e : Edge m, w e.pos ∉ U → w e.succ ∉ U → w e.pos < w e.succ

lemma gapIncreasing_of_descentCover {m : ℕ} {w : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    (hcov : DescentCover w U) : GapIncreasing w U := by
  intro e hpos hsucc
  have hnotdesc : ¬ IsDescent w e := by
    intro hdesc
    rcases hcov e hdesc with h | h
    · exact hpos h
    · exact hsucc h
  have hne : w e.pos ≠ w e.succ := by
    intro h
    exact Edge.pos_ne_succ e (w.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  · exact absurd h hnotdesc

lemma before_eq_all_of_sameBlock {m : ℕ} {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (h : SameBlock U w v) (j : Fin m) :
    before U w j = before U v j := by
  by_cases hj : j ∈ U
  · exact before_eq_of_mem h hj
  · exact h.2 j hj

lemma position_lt_of_before_lt_outside {m : ℕ} {U : Finset (Fin m)}
    {ψ : Equiv.Perm (Fin m)} {x y : Fin m} (_hx : x ∉ U) (_hy : y ∉ U)
    (hblt : before U ψ x < before U ψ y) :
    ψ.symm x < ψ.symm y := by
  by_contra hnot
  have hxy : x ≠ y := by
    intro hxy
    rw [hxy] at hblt
    exact lt_irrefl _ hblt
  have hne : ψ.symm x ≠ ψ.symm y := by
    intro h
    exact hxy (ψ.symm.injective h)
  have hyx : ψ.symm y < ψ.symm x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h hnot
    · exact h
  have hle : before U ψ y ≤ before U ψ x := by
    unfold before
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, lt_trans hu.2 hyx⟩
  exact absurd hblt (not_lt_of_ge hle)

lemma no_mem_between_of_before_eq {m : ℕ} {U : Finset (Fin m)}
    {ψ : Equiv.Perm (Fin m)} {x y : Fin m} (_hx : x ∉ U) (_hy : y ∉ U)
    (hpos : ψ.symm x < ψ.symm y) (hbeq : before U ψ x = before U ψ y) :
    ∀ r : Fin m, ψ.symm x < r → r < ψ.symm y → ψ r ∉ U := by
  intro r hrx hry hmem
  have hsub : (U.filter (fun u => (ψ.symm u).val < (ψ.symm x).val)) ⊆
      (U.filter (fun u => (ψ.symm u).val < (ψ.symm y).val)) := by
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, lt_trans hu.2 (by simpa using hpos)⟩
  have hlt : (U.filter (fun u => (ψ.symm u).val < (ψ.symm x).val)).card <
      (U.filter (fun u => (ψ.symm u).val < (ψ.symm y).val)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hmemY : ψ r ∈ U.filter (fun u => (ψ.symm u).val < (ψ.symm y).val) := by
      apply Finset.mem_filter.mpr
      refine ⟨hmem, ?_⟩
      have : ψ.symm (ψ r) = r := Equiv.symm_apply_apply ψ r
      rw [this]
      exact hry
    rw [← heq] at hmemY
    have hltval := (Finset.mem_filter.mp hmemY).2
    rw [Equiv.symm_apply_apply] at hltval
    exact absurd hltval (not_lt_of_ge (le_of_lt hrx))
  unfold before at hbeq
  exact by omega

lemma gapIncreasing_lt_of_positions {m : ℕ} {w : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    (hgap : GapIncreasing w U) {p q : Fin m} (hpq : p.val < q.val)
    (hout : ∀ r : Fin m, p.val ≤ r.val → r.val ≤ q.val → w r ∉ U) :
    w p < w q := by
  have aux : ∀ d : ℕ, ∀ p q : Fin m, q.val = p.val + (d + 1) →
      (∀ r : Fin m, p.val ≤ r.val → r.val ≤ q.val → w r ∉ U) → w p < w q := by
    intro d
    induction d with
    | zero =>
        intro p q hq hout
        let e : Edge m := ⟨p, by omega⟩
        have hsuccEq : (e.succ : Fin m) = q := by
          apply Fin.ext
          change p.val + 1 = q.val
          exact by omega
        have hstep := hgap e (by
          apply hout p (le_rfl) (by omega)) (by
          rw [show e.succ = q from hsuccEq]
          apply hout q (by omega) le_rfl)
        rw [show e.succ = q from hsuccEq] at hstep
        exact hstep
    | succ d ih =>
        intro p q hq hout
        let q' : Fin m := ⟨p.val + (d + 1), by omega⟩
        have hqq' : q'.val < q.val := by
          change p.val + (d + 1) < q.val
          exact by omega
        have hqeq : q.val = q'.val + 1 := by
          change q.val = p.val + (d + 1) + 1
          exact by omega
        have h1 : w p < w q' := by
          apply ih p q'
          · rfl
          · intro r hrp hrq'
            exact hout r hrp (by change r.val ≤ q'.val at hrq'; omega)
        let e : Edge m := ⟨q', by omega⟩
        have hsuccEq : (e.succ : Fin m) = q := by
          apply Fin.ext
          change q'.val + 1 = q.val
          exact by omega
        have h2 : w q' < w q := by
          have hstep := hgap e (by
            apply hout q' (by omega) (by omega)) (by
            rw [show e.succ = q from hsuccEq]
            apply hout q (by omega) le_rfl)
          rwa [show e.succ = q from hsuccEq] at hstep
        exact lt_trans h1 h2
  let d := q.val - p.val - 1
  have hd : q.val = p.val + (d + 1) := by
    change q.val = p.val + (q.val - p.val - 1 + 1)
    have : p.val ≤ q.val := le_of_lt hpq
    exact by omega
  exact aux d p q hd hout

lemma sameBlock_eq_of_gapIncreasing {m : ℕ} {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hwg : GapIncreasing w U) (hvg : GapIncreasing v U)
    (h : SameBlock U w v) : w = v := by
  apply perm_eq_of_lt_iff
  intro y x
  have hbw : before U w y = before U v y := before_eq_all_of_sameBlock h y
  have hbx : before U w x = before U v x := before_eq_all_of_sameBlock h x
  by_cases hyU : y ∈ U <;> by_cases hxU : x ∈ U
  · exact h.1 y hyU x hxU
  · have hltW := lt_iff_before_lt (U := U) (σ := w) hyU hxU
    have hltV := lt_iff_before_lt (U := U) (σ := v) hyU hxU
    rw [hltW, hltV, hbw, hbx]
  · have hleW := lt_iff_before_le (U := U) (σ := w) hyU hxU
    have hleV := lt_iff_before_le (U := U) (σ := v) hyU hxU
    rw [hleW, hleV, hbw, hbx]
  · have hgapOrder : ∀ (ψ : Equiv.Perm (Fin m)) (a b : Fin m),
        a ∉ U → b ∉ U → GapIncreasing ψ U → before U ψ a = before U ψ b →
        ((ψ.symm a).val < (ψ.symm b).val ↔ a < b) := by
      intro ψ a b haU hbU hψ hbeq
      constructor
      · intro hposab
        have hpos : ψ.symm a < ψ.symm b := hposab
        have hout : ∀ r : Fin m, (ψ.symm a).val ≤ r.val → r.val ≤ (ψ.symm b).val → ψ r ∉ U := by
          intro r h1 h2
          by_cases h12 : r = ψ.symm a
          · subst h12
            simpa using haU
          · have hlt1 : ψ.symm a < r := by
              apply lt_of_le_of_ne (Fin.le_def.mpr h1)
              exact Ne.symm h12
            have hle2 : r ≤ ψ.symm b := Fin.le_def.mpr h2
            by_cases h22 : r = ψ.symm b
            · subst h22
              simpa using hbU
            · have hlt2 : r < ψ.symm b := lt_of_le_of_ne hle2 h22
              exact no_mem_between_of_before_eq haU hbU hpos hbeq r hlt1 hlt2
        have hval := gapIncreasing_lt_of_positions hψ hposab hout
        simpa using hval
      · intro hab
        by_contra hnot
        have hne : ψ.symm a ≠ ψ.symm b := by
          intro hh
          have : a = b := ψ.symm.injective hh
          exact (lt_asymm hab) (this ▸ hab)
        have hpos : ψ.symm b < ψ.symm a := by
          rcases lt_or_gt_of_ne hne with hh | hh
          · exact absurd hh hnot
          · exact hh
        have hposval : (ψ.symm b).val < (ψ.symm a).val := hpos
        have hout : ∀ r : Fin m, (ψ.symm b).val ≤ r.val → r.val ≤ (ψ.symm a).val → ψ r ∉ U := by
          intro r h1 h2
          by_cases h12 : r = ψ.symm b
          · subst h12
            simpa using hbU
          · have hlt1 : ψ.symm b < r := by
              apply lt_of_le_of_ne (Fin.le_def.mpr h1)
              exact Ne.symm h12
            have hle2 : r ≤ ψ.symm a := Fin.le_def.mpr h2
            by_cases h22 : r = ψ.symm a
            · subst h22
              simpa using haU
            · have hlt2 : r < ψ.symm a := lt_of_le_of_ne hle2 h22
              exact no_mem_between_of_before_eq hbU haU hpos hbeq.symm r hlt1 hlt2
        have hval := gapIncreasing_lt_of_positions hψ hposval hout
        have hba : b < a := by simpa using hval
        exact absurd hab (not_lt_of_gt hba)
    by_cases hlt1 : before U w y < before U w x
    · have hlt2 : before U v y < before U v x := by rw [← hbw, ← hbx]; exact hlt1
      have h1 : (w.symm y).val < (w.symm x).val :=
        position_lt_of_before_lt_outside hyU hxU hlt1
      have h2 : (v.symm y).val < (v.symm x).val :=
        position_lt_of_before_lt_outside hyU hxU hlt2
      exact iff_of_true h1 h2
    · by_cases hlt2 : before U w x < before U w y
      · have hlt3 : before U v x < before U v y := by rw [← hbx, ← hbw]; exact hlt2
        have h1 : ¬ (w.symm y).val < (w.symm x).val := by
          intro hpos
          have hle : before U w y ≤ before U w x := by
            unfold before
            apply Finset.card_le_card
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, lt_trans hu.2 hpos⟩
          exact absurd hlt2 (not_lt_of_ge hle)
        have h2 : ¬ (v.symm y).val < (v.symm x).val := by
          intro hpos
          have hle : before U v y ≤ before U v x := by
            unfold before
            apply Finset.card_le_card
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, lt_trans hu.2 hpos⟩
          exact absurd hlt3 (not_lt_of_ge hle)
        exact iff_of_false h1 h2
      · have hbeqW : before U w x = before U w y :=
          le_antisymm (Nat.le_of_not_gt hlt1) (Nat.le_of_not_gt hlt2)
        have hbeqV : before U v x = before U v y := by
          rw [← hbx, ← hbw]
          exact hbeqW
        have hW := hgapOrder w y x hyU hxU hwg hbeqW.symm
        have hV := hgapOrder v y x hyU hxU hvg hbeqV.symm
        exact hW.trans hV.symm

lemma wgt_le_sum_wgt {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    wgt σ ≤ ∑ τ : Equiv.Perm (Fin m), wgt τ := by
  apply Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin m) => wgt τ)
    (s := Finset.univ) (fun τ _ => Nat.zero_le (wgt τ)) (Finset.mem_univ σ)

/-- If `w` is gap-increasing for `U`, then its position weight is maximal in its
`SameBlock U` class, uniquely. -/
theorem sameBlock_wgt_le_of_gapIncreasing {m : ℕ} {U : Finset (Fin m)}
    {w v : Equiv.Perm (Fin m)} (hwg : GapIncreasing w U) (h : SameBlock U w v) :
    wgt v ≤ wgt w ∧ (wgt v = wgt w → v = w) := by
  let W : ℕ := ∑ τ : Equiv.Perm (Fin m), wgt τ
  have hW : ∀ σ : Equiv.Perm (Fin m), wgt σ ≤ W := fun σ => wgt_le_sum_wgt σ
  have hmain : ∀ n : ℕ, ∀ u : Equiv.Perm (Fin m),
      SameBlock U w u → W - wgt u = n →
      wgt u ≤ wgt w ∧ (wgt u = wgt w → u = w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro u hu_same hu
        by_cases hgu : GapIncreasing u U
        · have huw : u = w :=
            sameBlock_eq_of_gapIncreasing hgu hwg (sameBlock_symm hu_same)
          subst huw
          exact ⟨le_rfl, fun _ => rfl⟩
        · unfold GapIncreasing at hgu
          push Not at hgu
          obtain ⟨e, hpos, hsucc, hnotlt⟩ := hgu
          have hne : u e.pos ≠ u e.succ := by
            intro hh
            exact Edge.pos_ne_succ e (u.injective hh)
          have hdesc : IsDescent u e := lt_of_le_of_ne hnotlt (Ne.symm hne)
          let u' : Equiv.Perm (Fin m) := u * edgePerm e
          have hsameuu' : SameBlock U u u' := sameBlock_mul_edgePerm_of_outside e hpos hsucc
          have hsamewu' : SameBlock U w u' := sameBlock_trans hu_same hsameuu'
          have hgt : wgt u < wgt u' := wgt_lt_mul_edgePerm_of_isDescent hdesc
          have hsub : W - wgt u' < n := by
            rw [← hu]
            have := hW u'
            exact by omega
          have ih' := ih (W - wgt u') hsub u' hsamewu' rfl
          have hle : wgt u ≤ wgt w := le_of_lt (lt_of_lt_of_le hgt ih'.1)
          refine ⟨hle, ?_⟩
          intro heq
          have hu'le : wgt u' ≤ wgt w := ih'.1
          rw [← heq] at hu'le
          exact absurd hu'le (not_le_of_gt hgt)
  exact hmain (W - wgt v) v h rfl

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

variable {m t : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- No staircase partition of size `< t` is detected by `α`. -/
def LowMarginKernel (α : Equiv.Perm (Fin m) → F) (t : ℕ) : Prop :=
  ∀ U : Finset (Fin m), U.card < t → ∀ σ : Equiv.Perm (Fin m), partSum α U σ = 0

/-- Support of `α`. -/
noncomputable def coeffSupport (α : Equiv.Perm (Fin m) → F) :
    Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun σ => α σ ≠ 0)

/-- All support words have `t` pairwise disjoint adjacent descents. -/
def SupportHasDescents (α : Equiv.Perm (Fin m) → F) (t : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), α σ ≠ 0 → HasDisjointDescents σ t

/-- No support word has `t` pairwise disjoint adjacent descents. -/
def SupportReduced (α : Equiv.Perm (Fin m) → F) (t : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), α σ ≠ 0 → ¬ HasDisjointDescents σ t

lemma lowMarginKernel_zero (t : ℕ) :
    LowMarginKernel (0 : Equiv.Perm (Fin m) → F) t := by
  intro U hU σ
  exact partSum_zero U σ

/-- If a low-margin kernel vector is supported on words without `t` disjoint
descents, it vanishes. -/
theorem eq_zero_of_lowMarginKernel_of_supportReduced {t : ℕ} (ht : 1 ≤ t)
    (hK : LowMarginKernel α t) (hred : SupportReduced α t) : α = 0 := by
  by_contra hαne
  have hsuppNonempty : (coeffSupport α).Nonempty := by
    by_contra hempty
    apply hαne
    funext σ
    by_contra hσ
    have hmem : σ ∈ coeffSupport α := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩
    exact hempty ⟨σ, hmem⟩
  obtain ⟨w, hwmem, hwmin⟩ := Finset.exists_min_image (coeffSupport α) wgt hsuppNonempty
  have hwne : α w ≠ 0 := (Finset.mem_filter.mp hwmem).2
  have hwred : ¬ HasDisjointDescents w t := hred w hwne
  obtain ⟨U, hUcard, hcov⟩ :=
    exists_descentCover_of_not_hasDisjointDescents ht w hwred
  have hgap : GapIncreasing w U := gapIncreasing_of_descentCover hcov
  have hsum : partSum α U w = α w := by
    unfold partSum
    apply Finset.sum_eq_single w
    · intro b hb hbne
      have hsame : SameBlock U w b := (Finset.mem_filter.mp hb).2
      have hleinfo := sameBlock_wgt_le_of_gapIncreasing hgap hsame
      have hlt : wgt b < wgt w := by
        have hle : wgt b ≤ wgt w := hleinfo.1
        have hne : wgt b ≠ wgt w := by
          intro heq
          exact hbne (hleinfo.2 heq)
        exact by omega
      by_contra hbnecoef
      have hbmin : wgt w ≤ wgt b := hwmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbnecoef⟩)
      exact by omega
    · intro hnotmem
      exfalso
      apply hnotmem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ w, ?_⟩
      exact sameBlock_refl U w
  have hzero := hK U hUcard w
  rw [hsum] at hzero
  exact hwne hzero

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

/-- A cube edge cover of a disjoint matching needs at least `l.length` retained
labels. -/
lemma length_le_card_of_edgeCover :
    ∀ {m : ℕ} {l : List (Edge m)}, DisjointEdges l →
      ∀ {w : Equiv.Perm (Fin m)} {U : Finset (Fin m)},
        EdgeCover l w U → l.length ≤ U.card := by
  intro m l
  induction l with
  | nil =>
      intro hl w U hcov
      simp only [List.length_nil]
      exact Nat.zero_le U.card
  | cons e rest ih =>
      intro hl w U hcov
      obtain ⟨hrest, hfrest⟩ := hl
      have he := hcov e (List.mem_cons_self)
      rcases he with hepos | hesuc
      · let x : Fin m := w e.pos
        have hxU : x ∈ U := hepos
        have hcov' : EdgeCover rest w (U.erase x) := by
          intro f hf
          have hfdisj : EdgeDisjoint e f := hfrest f hf
          unfold EdgeDisjoint at hfdisj
          rcases hcov f (List.mem_cons_of_mem e hf) with hfp | hfs
          · have hne : w f.pos ≠ x := by
              intro hh
              have hfe : f.pos = e.pos := w.injective hh
              have hv := congrArg Fin.val hfe
              change f.pos.val = e.pos.val at hv
              exact by omega
            exact Or.inl (Finset.mem_erase.mpr ⟨hne, hfp⟩)
          · have hne : w f.succ ≠ x := by
              intro hh
              have hfe : f.succ = e.pos := w.injective hh
              have hv := congrArg Fin.val hfe
              change f.pos.val + 1 = e.pos.val at hv
              exact by omega
            exact Or.inr (Finset.mem_erase.mpr ⟨hne, hfs⟩)
        have hrec := ih hrest (w := w) (U := U.erase x) hcov'
        have hcardErase : (U.erase x).card = U.card - 1 :=
          Finset.card_erase_of_mem hxU
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
        simp only [List.length_cons]
        exact by omega
      · let x : Fin m := w e.succ
        have hxU : x ∈ U := hesuc
        have hcov' : EdgeCover rest w (U.erase x) := by
          intro f hf
          have hfdisj : EdgeDisjoint e f := hfrest f hf
          unfold EdgeDisjoint at hfdisj
          rcases hcov f (List.mem_cons_of_mem e hf) with hfp | hfs
          · have hne : w f.pos ≠ x := by
              intro hh
              have hfe : f.pos = e.succ := w.injective hh
              have hv := congrArg Fin.val hfe
              change f.pos.val = e.pos.val + 1 at hv
              exact by omega
            exact Or.inl (Finset.mem_erase.mpr ⟨hne, hfp⟩)
          · have hne : w f.succ ≠ x := by
              intro hh
              have hfe : f.succ = e.succ := w.injective hh
              have hv := congrArg Fin.val hfe
              change f.pos.val + 1 = e.pos.val + 1 at hv
              exact by omega
            exact Or.inr (Finset.mem_erase.mpr ⟨hne, hfs⟩)
        have hrec := ih hrest (w := w) (U := U.erase x) hcov'
        have hcardErase : (U.erase x).card = U.card - 1 :=
          Finset.card_erase_of_mem hxU
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
        simp only [List.length_cons]
        exact by omega

/-- A cube of a matching with at least `t` edges has all block sums vanishing on
sets of size `< t`. -/
lemma partSum_cubeVec_eq_zero_of_card_lt {m t : ℕ} {F : Type*} [Field F]
    {l : List (Edge m)} (hl : DisjointEdges l) (hlen : l.length = t)
    (w : Equiv.Perm (Fin m)) {U : Finset (Fin m)} (hU : U.card < t)
    (σ : Equiv.Perm (Fin m)) :
    partSum (cubeVec (F := F) l w) U σ = 0 := by
  by_contra hne
  have hcov : EdgeCover l w U := by
    by_contra hno
    unfold EdgeCover at hno
    push Not at hno
    obtain ⟨f, hf, hmiss⟩ := hno
    exact hne (partSum_cubeVec_eq_zero_of_missing l hl w U f hf hmiss σ)
  have hle := length_le_card_of_edgeCover hl hcov
  exact by omega

/-- The set of `t`-cubes on `m` positions. -/
def cubeFamily (F : Type*) [Field F] (m t : ℕ) :
    Set (Equiv.Perm (Fin m) → F) :=
  {γ | ∃ (l : List (Edge m)) (w : Equiv.Perm (Fin m)),
      l.length = t ∧ DisjointEdges l ∧ γ = cubeVec (F := F) l w}

/-- The span of all `t`-cubes. -/
noncomputable def cubeSpan (F : Type*) [Field F] (m t : ℕ) :
    Submodule F (Equiv.Perm (Fin m) → F) :=
  Submodule.span F (cubeFamily F m t)

lemma cubeVec_mem_cubeSpan {m t : ℕ} {F : Type*} [Field F]
    {l : List (Edge m)} (hl : DisjointEdges l) (hlen : l.length = t)
    (w : Equiv.Perm (Fin m)) :
    cubeVec (F := F) l w ∈ cubeSpan F m t := by
  apply Submodule.subset_span
  exact ⟨l, w, hlen, hl, rfl⟩

/-- The low-margin kernel as a submodule. -/
noncomputable def lowMarginSubmodule (F : Type*) [Field F] (m t : ℕ) :
    Submodule F (Equiv.Perm (Fin m) → F) where
  carrier := {α | LowMarginKernel α t}
  zero_mem' := lowMarginKernel_zero t
  add_mem' := by
    intro α β hα hβ
    intro U hU σ
    rw [partSum_add, hα U hU σ, hβ U hU σ, add_zero]
  smul_mem' := by
    intro c α hα
    intro U hU σ
    change partSum (c • α) U σ = 0
    rw [partSum_smul, hα U hU σ, mul_zero]

lemma cubeSpan_le_lowMarginKernel {m t : ℕ} {F : Type*} [Field F] :
    cubeSpan F m t ≤ lowMarginSubmodule F m t := by
  apply Submodule.span_le.mpr
  rintro γ ⟨l, w, hlen, hl, rfl⟩
  intro U hU σ
  exact partSum_cubeVec_eq_zero_of_card_lt hl hlen w hU σ

lemma lowMarginKernel_of_cubeVec_mem {m t : ℕ} {F : Type*} [Field F]
    {l : List (Edge m)} (hl : DisjointEdges l) (hlen : l.length = t)
    (w : Equiv.Perm (Fin m)) :
    LowMarginKernel (cubeVec (F := F) l w) t := by
  intro U hU σ
  exact partSum_cubeVec_eq_zero_of_card_lt hl hlen w hU σ

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

lemma disjointEdges_of_nodup_pairwise {m : ℕ} :
    ∀ (l : List (Edge m)), l.Nodup →
      (∀ e ∈ l, ∀ f ∈ l, e ≠ f → EdgeDisjoint e f) → DisjointEdges l := by
  intro l
  induction l with
  | nil =>
      intro hnod hpair
      trivial
  | cons e rest ih =>
      intro hnod hpair
      rw [List.nodup_cons] at hnod
      obtain ⟨hnotmem, hnodrest⟩ := hnod
      apply disjointEdges_cons
      · apply ih hnodrest
        intro f hf g hg hfg
        exact hpair f (List.mem_cons_of_mem e hf) g (List.mem_cons_of_mem e hg) hfg
      · intro f hf
        apply hpair e (List.mem_cons_self) f (List.mem_cons_of_mem e hf)
        intro hef
        exact hnotmem (hef ▸ hf)

/-- From a finite matching of descents extract a disjoint descent list of the
same length. -/
lemma exists_descentList_of_hasDisjointDescents {m : ℕ} {w : Equiv.Perm (Fin m)}
    {t : ℕ} (hw : HasDisjointDescents w t) :
    ∃ l : List (Edge m), l.length = t ∧ DisjointEdges l ∧ AllDescents w l := by
  obtain ⟨M, hcard, hdesc, hdisj⟩ := hw
  let l : List (Edge m) := M.toList
  have hlen : l.length = t := by
    change M.toList.length = t
    rw [Finset.length_toList]
    exact hcard
  have hnod : l.Nodup := Finset.nodup_toList M
  have hall : AllDescents w l := by
    intro e he
    exact hdesc e (Finset.mem_toList.mp he)
  have hpairwise : ∀ e ∈ l, ∀ f ∈ l, e ≠ f → EdgeDisjoint e f := by
    intro e he f hf hne
    exact hdisj e (Finset.mem_toList.mp he) f (Finset.mem_toList.mp hf) hne
  have hdis : DisjointEdges l := disjointEdges_of_nodup_pairwise l hnod hpairwise
  exact ⟨l, hlen, hdis, hall⟩

end Zpd.PaperM2.CubeFiltrationKernel

namespace Zpd.PaperM2.CubeFiltrationKernel

open Zpd.PaperM2.PartitionKernel

/-- The weight threshold condition on support words with `t` disjoint descents. -/
abbrev outsideWgtGe {m t : ℕ} {F : Type*} [Field F]
    (α : Equiv.Perm (Fin m) → F) (c : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), α σ ≠ 0 → HasDisjointDescents σ t → c ≤ wgt σ

/-- Number of support words with `t` disjoint descents and weight exactly `c`. -/
noncomputable abbrev outsideCountAt {m : ℕ} {F : Type*} [Field F]
    (α : Equiv.Perm (Fin m) → F) (t c : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
    α σ ≠ 0 ∧ HasDisjointDescents σ t ∧ wgt σ = c)).card

/-- Every low-margin kernel vector is a linear combination of `t`-cubes. -/
theorem lowMarginKernel_le_cubeSpan {m t : ℕ} {F : Type*} [Field F]
    (ht : 1 ≤ t) {α : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel α t) :
    α ∈ cubeSpan F m t := by
  let W : ℕ := ∑ τ : Equiv.Perm (Fin m), (wgt τ + 1)
  have hW : ∀ σ : Equiv.Perm (Fin m), wgt σ < W := by
    intro σ
    have hle : wgt σ + 1 ≤ W := by
      apply Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin m) => wgt τ + 1)
        (s := Finset.univ) (fun τ _ => Nat.zero_le (wgt τ + 1)) (Finset.mem_univ σ)
    exact by omega
  have outer : ∀ k : ℕ, k ≤ W →
      ∀ β : Equiv.Perm (Fin m) → F, LowMarginKernel β t →
        outsideWgtGe (t := t) β (W - k) → β ∈ cubeSpan F m t := by
    intro k
    induction k with
    | zero =>
        intro hk β hKβ hGeβ
        have hred : SupportReduced β t := by
          intro σ hne hdis
          have hle : W - 0 ≤ wgt σ := hGeβ σ hne hdis
          have hlt := hW σ
          exact by omega
        have hβ0 : β = 0 := eq_zero_of_lowMarginKernel_of_supportReduced ht hKβ hred
        rw [hβ0]
        exact (cubeSpan F m t).zero_mem
    | succ k ih =>
        intro hk β hKβ hGeβ
        have hkW : k ≤ W := by omega
        have hck : W - (k + 1) + 1 = W - k := by omega
        let c : ℕ := W - (k + 1)
        have hWk : W - k = c + 1 := by omega
        have hGeβc : outsideWgtGe (t := t) β c := hGeβ
        have inner : ∀ n : ℕ, ∀ γ : Equiv.Perm (Fin m) → F,
            LowMarginKernel γ t → outsideWgtGe (t := t) γ c →
            outsideCountAt γ t c = n → γ ∈ cubeSpan F m t := by
          intro n
          induction n with
          | zero =>
              intro γ hKγ hGeγ hcount
              apply ih hkW γ hKγ
              intro σ hne hdis
              have hge := hGeγ σ hne hdis
              have hne_c : wgt σ ≠ c := by
                intro heq
                have hmem : σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin m) =>
                    γ τ ≠ 0 ∧ HasDisjointDescents τ t ∧ wgt τ = c) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨hne, hdis, heq⟩⟩
                have hpos : 0 < outsideCountAt γ t c := by
                  unfold outsideCountAt
                  exact Finset.card_pos.mpr ⟨σ, hmem⟩
                rw [hcount] at hpos
                exact by omega
              have hlt : c < wgt σ := lt_of_le_of_ne hge (Ne.symm hne_c)
              exact by omega
          | succ n ihN =>
              intro γ hKγ hGeγ hcount
              have hcardpos : 0 < outsideCountAt γ t c := by omega
              unfold outsideCountAt at hcardpos
              obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hcardpos
              have hwprops := (Finset.mem_filter.mp hwmem).2
              obtain ⟨hwne, hwdis, hwwgt⟩ := hwprops
              obtain ⟨l, hlen, hlDisj, hlDesc⟩ :=
                exists_descentList_of_hasDisjointDescents hwdis
              let q : Equiv.Perm (Fin m) → F := cubeVec (F := F) l w
              let cval : F := γ w
              let γ' : Equiv.Perm (Fin m) → F := γ + (-cval) • q
              have hqK : LowMarginKernel q t :=
                lowMarginKernel_of_cubeVec_mem (F := F) hlDisj hlen w
              have hγ'apply : ∀ σ : Equiv.Perm (Fin m), γ' σ = γ σ + (-cval) * q σ := by
                intro σ
                change (γ + (-cval) • q) σ = γ σ + (-cval) * q σ
                rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hγ'K : LowMarginKernel γ' t := by
                intro U hU σ
                change partSum (γ + (-cval) • q) U σ = 0
                rw [partSum_add, partSum_smul, hKγ U hU σ, hqK U hU σ, mul_zero, add_zero]
              have hqw : q w = 1 := cubeVec_base (F := F) l hlDisj w
              have hγ'w : γ' w = 0 := by
                rw [hγ'apply w, hqw, mul_one]
                exact add_neg_cancel cval
              have hγ'Ge : outsideWgtGe (t := t) γ' c := by
                intro σ hne hdis
                have hqzero : q σ = 0 → c ≤ wgt σ := by
                  intro hqσ
                  have hσeq : γ' σ = γ σ := by
                    rw [hγ'apply σ, hqσ, mul_zero]
                    exact add_zero (γ σ)
                  have hγσ : γ σ ≠ 0 := by
                    intro h0
                    apply hne
                    rw [hσeq, h0]
                  exact hGeγ σ hγσ hdis
                by_cases hqσ : q σ = 0
                · exact hqzero hqσ
                · have hsup := cubeVec_support_wgt (F := F) l hlDisj w σ hlDesc hqσ
                  have hle : wgt w ≤ wgt σ := hsup.1
                  exact by omega
              have hcount' : outsideCountAt γ' t c = n := by
                have hfilt :
                    Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
                        γ' σ ≠ 0 ∧ HasDisjointDescents σ t ∧ wgt σ = c) =
                      (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
                        γ σ ≠ 0 ∧ HasDisjointDescents σ t ∧ wgt σ = c)).erase w := by
                  ext σ
                  by_cases hσw : σ = w
                  · subst hσw
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_erase]
                    constructor
                    · intro h
                      exact (h.1 hγ'w).elim
                    · intro h
                      exact absurd rfl h.1
                  · by_cases hwgt : wgt σ = c
                    · have hqσ0 : q σ = 0 := by
                        by_contra hq0
                        have hsup := cubeVec_support_wgt (F := F) l hlDisj w σ hlDesc hq0
                        have heqw : wgt w = wgt σ := by omega
                        exact hσw (hsup.2 heqw.symm)
                      have hγ'σ : γ' σ = γ σ := by
                        rw [hγ'apply σ, hqσ0, mul_zero]
                        exact add_zero (γ σ)
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_erase]
                      constructor
                      · intro h
                        refine ⟨hσw, ?_, h.2.1, h.2.2⟩
                        intro h0
                        apply h.1
                        rw [hγ'σ, h0]
                      · intro h
                        refine ⟨?_, h.2.2.1, h.2.2.2⟩
                        rw [hγ'σ]
                        exact h.2.1
                    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_erase]
                      constructor
                      · intro h
                        exact absurd h.2.2 hwgt
                      · intro h
                        exact absurd h.2.2.2 hwgt
                unfold outsideCountAt at hcount ⊢
                rw [hfilt, Finset.card_erase_of_mem hwmem, hcount]
                exact by omega
              have hγ'mem := ihN γ' hγ'K hγ'Ge hcount'
              have hqmem : q ∈ cubeSpan F m t := cubeVec_mem_cubeSpan hlDisj hlen w
              have hγeq : γ = γ' + cval • q := by
                funext σ
                change γ σ = γ' σ + cval * q σ
                rw [hγ'apply σ]
                have hsum : (-cval) * q σ + cval * q σ = 0 := by
                  rw [← add_mul, neg_add_cancel, zero_mul]
                rw [add_assoc, hsum, add_zero]
              rw [hγeq]
              exact (cubeSpan F m t).add_mem hγ'mem
                (Submodule.smul_mem (cubeSpan F m t) cval hqmem)
        have hcountα : outsideCountAt β t c =
            outsideCountAt β t c := rfl
        exact inner (outsideCountAt β t c) β hKβ hGeβc rfl
  have h0 : outsideWgtGe (t := t) α (W - W) := by
    intro σ _h1 _h2
    rw [Nat.sub_self]
    exact Nat.zero_le (wgt σ)
  exact outer W le_rfl α hK h0

end Zpd.PaperM2.CubeFiltrationKernel
