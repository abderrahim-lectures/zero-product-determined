import Research.Zpd.AffineRankMonomialS2Cert

/-!
# The compression lemma over `F₂` in the actual matrix/vector model

This module proves `lem:compression` of
`papers/zpd-affine-rank-monomial.tex` directly for the actual definitions
`BMat`, `BVec`, `orthCol`, and `vecPerp` of `AffineRankMonomialF2`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank.MonomialS2

open ZpdAffineRank.Monomial

/-! ## Elementary vector-space facts over `F₂` -/

lemma v5_add_self (x : V5) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma v5_eq_of_add_eq_zero {x y : V5} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [v5_add_self y]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

lemma v5_add_ne_zero {x y : V5} (h : x ≠ y) : x + y ≠ 0 := by
  intro hzero
  exact h (v5_eq_of_add_eq_zero hzero)

lemma v5_add_left_cancel {x y z : V5} (h : x + y = x + z) : y = z := by
  funext i
  have hi := congrFun h i
  change x i + y i = x i + z i at hi
  calc
    y i = 0 + y i := (zero_add (y i)).symm
    _ = (x i + x i) + y i := by rw [CharTwo.add_self_eq_zero (x i)]
    _ = x i + (x i + y i) := by abel
    _ = x i + (x i + z i) := by rw [hi]
    _ = (x i + x i) + z i := by abel
    _ = z i := by rw [CharTwo.add_self_eq_zero (x i), zero_add]

lemma range_fin2_pair (p q : V5) :
    Set.range (fun k : Fin 2 => if k.val = 0 then p else q) = ({p, q} : Set V5) := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · simp only [Fin.val_zero, ite_true]; exact Set.mem_insert _ _
    · simp only [Fin.val_one, Nat.one_ne_zero, ite_false]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hz
    rcases hz with hz | hz
    · refine ⟨0, ?_⟩
      simp only [Fin.val_zero, ite_true]; exact hz.symm
    · rw [Set.mem_singleton_iff] at hz
      subst z
      refine ⟨1, ?_⟩
      simp only [Fin.val_one, Nat.one_ne_zero, ite_false]

lemma isPlane2_span_pair {p q : V5} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    IsPlane2 (Submodule.span F2 ({p, q} : Set V5)) := by
  unfold IsPlane2
  have hli : LinearIndependent F2
      (fun k : Fin 2 => if k.val = 0 then p else q) := by
    rw [linearIndependent_fin2]
    constructor
    · change q ≠ 0
      exact hq
    · intro c hc
      change c • q = p at hc
      rcases f2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul] at hc
        exact hp hc.symm
      · rw [one_smul] at hc
        exact hpq hc.symm
  rw [← range_fin2_pair p q]
  rw [finrank_span_eq_card hli]
  simp only [Fintype.card_fin]

lemma dot_comm_v5 (x y : V5) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma orthCol_iff_dot {w : Mat52 F2} {l : V5} :
    orthCol w l ↔ dot l (fun i => w i 0) = 0 ∧ dot l (fun i => w i 1) = 0 := by
  unfold orthCol dot
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · exact h0
    · exact h1

/-! ## Columns of `5 × 2` matrices and plane containment -/

/-- The first column of a `5 × 2` matrix. -/
def c0 (M : Mat52 F2) : V5 := fun i => M i 0
/-- The second column of a `5 × 2` matrix. -/
def c1 (M : Mat52 F2) : V5 := fun i => M i 1

@[simp] lemma c0_add (M N : Mat52 F2) : c0 (M + N) = c0 M + c0 N := rfl
@[simp] lemma c1_add (M N : Mat52 F2) : c1 (M + N) = c1 M + c1 N := rfl
@[simp] lemma c0_zero : c0 (0 : Mat52 F2) = 0 := rfl
@[simp] lemma c1_zero : c1 (0 : Mat52 F2) = 0 := rfl

lemma mat52_ext_cols {M N : Mat52 F2} (h0 : c0 M = c0 N) (h1 : c1 M = c1 N) :
    M = N := by
  funext i j
  fin_cases j
  · exact congrFun h0 i
  · exact congrFun h1 i

lemma mat52_eq_zero_iff (M : Mat52 F2) : M = 0 ↔ c0 M = 0 ∧ c1 M = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply mat52_ext_cols
    · rw [h0, c0_zero]
    · rw [h1, c1_zero]

/-- Membership in the `F₂`-span of two vectors. -/
def InSpanVecF (x y z : V5) : Prop :=
  z = 0 ∨ z = x ∨ z = y ∨ z = x + y

/-- Membership in the `F₂`-span of two generators of a plane. -/
def InPlaneF (p q z : V5) : Prop :=
  z = 0 ∨ z = p ∨ z = q ∨ z = p + q

/-- Membership in the `F₂`-span of two `5 × 2` matrices. -/
def MInSpanF (M1 M2 w : Mat52 F2) : Prop :=
  w = 0 ∨ w = M1 ∨ w = M2 ∨ w = M1 + M2

def unitV0 : V5 := vecOfNat 1
def unitV1 : V5 := vecOfNat 2

lemma unitV0_ne_zero : unitV0 ≠ 0 :=
  vecOfNat_ne_zero_of_lt (by norm_num) (by norm_num)

lemma unitV1_ne_zero : unitV1 ≠ 0 :=
  vecOfNat_ne_zero_of_lt (by norm_num) (by norm_num)

lemma unitV0_ne_unitV1 : unitV0 ≠ unitV1 :=
  vecOfNat_ne_of_lt (by norm_num) (by norm_num) (by norm_num)

/-- Over `F₂`, any nonzero vector and any second vector are contained in a
2-plane. -/
lemma complete_plane_F (x y : V5) (hx : x ≠ 0) :
    ∃ p q : V5, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧
      ∀ z : V5, InSpanVecF x y z → InPlaneF p q z := by
  by_cases hy0 : y = 0
  · subst y
    by_cases hxb : x = unitV0
    · refine ⟨x, unitV1, hx, unitV1_ne_zero, ?_, ?_⟩
      · rw [hxb]; exact unitV0_ne_unitV1
      · intro z hz
        rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inl hz
        · rw [hz, add_zero]; exact Or.inr (Or.inl rfl)
    · refine ⟨x, unitV0, hx, unitV0_ne_zero, ?_, ?_⟩
      · intro h; exact hxb h
      · intro z hz
        rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inl hz
        · rw [hz, add_zero]; exact Or.inr (Or.inl rfl)
  · by_cases hyx : y = x
    · subst y
      by_cases hxb : x = unitV0
      · refine ⟨x, unitV1, hx, unitV1_ne_zero, ?_, ?_⟩
        · rw [hxb]; exact unitV0_ne_unitV1
        · intro z hz
          rcases hz with hz | hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inl hz)
          · rw [hz, v5_add_self]; exact Or.inl rfl
      · refine ⟨x, unitV0, hx, unitV0_ne_zero, ?_, ?_⟩
        · intro h; exact hxb h
        · intro z hz
          rcases hz with hz | hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inl hz)
          · rw [hz, v5_add_self]; exact Or.inl rfl
    · refine ⟨x, y, hx, hy0, ?_, ?_⟩
      · intro h; exact hyx h.symm
      · intro z hz
        rcases hz with hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inr (Or.inr hz))

/-- The combinatorial core of the compression lemma over `F₂`: for two `5 × 2`
matrices there is a 2-plane meeting the column space of every nonzero element
of their span. -/
lemma exists_plane_witness (M1 M2 : Mat52 F2) :
    ∃ p q : V5, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧
      ∀ w : Mat52 F2, MInSpanF M1 M2 w → w ≠ 0 →
        ∃ u : V5, u ≠ 0 ∧ InPlaneF p q u ∧ (u = c0 w ∨ u = c1 w) := by
  let x1 := c0 M1
  let y1 := c1 M1
  let x2 := c0 M2
  let y2 := c1 M2
  by_cases hx1 : x1 = 0
  · by_cases hx2 : x2 = 0
    · by_cases hy1 : y1 = 0
      · by_cases hy2 : y2 = 0
        · have hM1 : M1 = 0 := (mat52_eq_zero_iff M1).mpr ⟨hx1, hy1⟩
          have hM2 : M2 = 0 := (mat52_eq_zero_iff M2).mpr ⟨hx2, hy2⟩
          refine ⟨unitV0, unitV1, unitV0_ne_zero, unitV1_ne_zero,
            unitV0_ne_unitV1, ?_⟩
          intro w hw hne
          rcases hw with hw | hw | hw | hw
          all_goals rw [hw] at hne ⊢
          · exact (hne rfl).elim
          · rw [hM1] at hne; exact (hne rfl).elim
          · rw [hM2] at hne; exact (hne rfl).elim
          · exact (hne (by rw [hM1, hM2, add_zero])).elim
        · have hM1 : M1 = 0 := (mat52_eq_zero_iff M1).mpr ⟨hx1, hy1⟩
          obtain ⟨p, q, hp, hq, hpq, hspan⟩ := complete_plane_F y2 y1 hy2
          refine ⟨p, q, hp, hq, hpq, ?_⟩
          intro w hw hne
          rcases hw with hw | hw | hw | hw
          all_goals rw [hw] at hne ⊢
          · exact (hne rfl).elim
          · rw [hM1] at hne; exact (hne rfl).elim
          · refine ⟨y2, hy2, ?_, Or.inr rfl⟩
            exact hspan y2 (Or.inr (Or.inl rfl))
          · have hc1 : c1 (M1 + M2) = y2 := by
              change c1 M1 + c1 M2 = y2
              rw [show c1 M1 = 0 from hy1, zero_add]
            refine ⟨y2, hy2, ?_, Or.inr hc1.symm⟩
            exact hspan y2 (Or.inr (Or.inl rfl))
      · obtain ⟨p, q, hp, hq, hpq, hspan⟩ := complete_plane_F y1 y2 hy1
        refine ⟨p, q, hp, hq, hpq, ?_⟩
        intro w hw hne
        rcases hw with hw | hw | hw | hw
        all_goals rw [hw] at hne ⊢
        · exact (hne rfl).elim
        · refine ⟨y1, hy1, ?_, Or.inr rfl⟩
          exact hspan y1 (Or.inr (Or.inl rfl))
        · have hy2ne : y2 ≠ 0 := by
            intro h0
            exact hne ((mat52_eq_zero_iff M2).mpr ⟨hx2, h0⟩)
          refine ⟨y2, hy2ne, ?_, Or.inr rfl⟩
          exact hspan y2 (Or.inr (Or.inr (Or.inl rfl)))
        · have hcol1 : c1 (M1 + M2) = y1 + y2 := rfl
          have hy12 : y1 + y2 ≠ 0 := by
            intro h0
            have hzero : M1 + M2 = 0 := by
              apply (mat52_eq_zero_iff _).mpr
              constructor
              · change c0 M1 + c0 M2 = 0
                rw [show c0 M1 = 0 from hx1, show c0 M2 = 0 from hx2, add_zero]
              · change c1 M1 + c1 M2 = 0
                exact h0
            exact hne hzero
          refine ⟨y1 + y2, hy12, ?_, Or.inr hcol1⟩
          exact hspan (y1 + y2) (Or.inr (Or.inr (Or.inr rfl)))
    · obtain ⟨p, q, hp, hq, hpq, hspan⟩ := complete_plane_F x2 y1 hx2
      refine ⟨p, q, hp, hq, hpq, ?_⟩
      intro w hw hne
      rcases hw with hw | hw | hw | hw
      all_goals rw [hw] at hne ⊢
      · exact (hne rfl).elim
      · have hy1ne : y1 ≠ 0 := by
          intro h0
          exact hne ((mat52_eq_zero_iff M1).mpr ⟨hx1, h0⟩)
        refine ⟨y1, hy1ne, ?_, Or.inr rfl⟩
        exact hspan y1 (Or.inr (Or.inr (Or.inl rfl)))
      · refine ⟨x2, hx2, ?_, Or.inl rfl⟩
        exact hspan x2 (Or.inr (Or.inl rfl))
      · have hc0 : c0 (M1 + M2) = x2 := by
          change c0 M1 + c0 M2 = x2
          rw [show c0 M1 = 0 from hx1, zero_add]
        refine ⟨x2, hx2, ?_, Or.inl hc0.symm⟩
        exact hspan x2 (Or.inr (Or.inl rfl))
  · by_cases hx2 : x2 = 0
    · obtain ⟨p, q, hp, hq, hpq, hspan⟩ := complete_plane_F x1 y2 hx1
      refine ⟨p, q, hp, hq, hpq, ?_⟩
      intro w hw hne
      rcases hw with hw | hw | hw | hw
      all_goals rw [hw] at hne ⊢
      · exact (hne rfl).elim
      · refine ⟨x1, hx1, ?_, Or.inl rfl⟩
        exact hspan x1 (Or.inr (Or.inl rfl))
      · have hy2ne : y2 ≠ 0 := by
          intro h0
          exact hne ((mat52_eq_zero_iff M2).mpr ⟨hx2, h0⟩)
        refine ⟨y2, hy2ne, ?_, Or.inr rfl⟩
        exact hspan y2 (Or.inr (Or.inr (Or.inl rfl)))
      · have hc0 : c0 (M1 + M2) = x1 := by
          change c0 M1 + c0 M2 = x1
          rw [show c0 M2 = 0 from hx2, add_zero]
        refine ⟨x1, hx1, ?_, Or.inl hc0.symm⟩
        exact hspan x1 (Or.inr (Or.inl rfl))
    · by_cases hx12 : x1 = x2
      · obtain ⟨p, q, hp, hq, hpq, hspan⟩ := complete_plane_F x1 (y1 + y2) hx1
        refine ⟨p, q, hp, hq, hpq, ?_⟩
        intro w hw hne
        rcases hw with hw | hw | hw | hw
        all_goals rw [hw] at hne ⊢
        · exact (hne rfl).elim
        · refine ⟨x1, hx1, ?_, Or.inl rfl⟩
          exact hspan x1 (Or.inr (Or.inl rfl))
        · refine ⟨x1, hx1, ?_, Or.inl ?_⟩
          · exact hspan x1 (Or.inr (Or.inl rfl))
          · change x1 = x2
            exact hx12
        · have hcol1 : c1 (M1 + M2) = y1 + y2 := rfl
          have hy12 : y1 + y2 ≠ 0 := by
            intro h0
            have hzero : M1 + M2 = 0 := by
              apply (mat52_eq_zero_iff _).mpr
              constructor
              · change c0 M1 + c0 M2 = 0
                rw [show c0 M1 = x1 from rfl, show c0 M2 = x2 from rfl, ← hx12,
                  v5_add_self]
              · change c1 M1 + c1 M2 = 0
                exact h0
            exact hne hzero
          refine ⟨y1 + y2, hy12, ?_, Or.inr hcol1⟩
          exact hspan (y1 + y2) (Or.inr (Or.inr (Or.inl rfl)))
      · refine ⟨x1, x2, hx1, hx2, hx12, ?_⟩
        intro w hw hne
        rcases hw with hw | hw | hw | hw
        all_goals rw [hw] at hne ⊢
        · exact (hne rfl).elim
        · refine ⟨x1, hx1, ?_, Or.inl rfl⟩
          exact Or.inr (Or.inl rfl)
        · refine ⟨x2, hx2, ?_, Or.inl rfl⟩
          exact Or.inr (Or.inr (Or.inl rfl))
        · have hsum_ne : x1 + x2 ≠ 0 := v5_add_ne_zero hx12
          have hc0 : c0 (M1 + M2) = x1 + x2 := rfl
          refine ⟨x1 + x2, hsum_ne, ?_, Or.inl hc0.symm⟩
          exact Or.inr (Or.inr (Or.inr rfl))

lemma mem_span_pair_vec_iff (p q z : V5) :
    z ∈ Submodule.span F2 ({p, q} : Set V5) ↔ InPlaneF p q z := by
  constructor
  · intro hz
    rw [Submodule.mem_span_pair] at hz
    rcases hz with ⟨a, b, hab⟩
    rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl
    · rw [zero_smul, zero_smul, add_zero] at hab
      exact Or.inl hab.symm
    · rw [zero_smul, one_smul, zero_add] at hab
      exact Or.inr (Or.inr (Or.inl hab.symm))
    · rw [one_smul, zero_smul, add_zero] at hab
      exact Or.inr (Or.inl hab.symm)
    · rw [one_smul, one_smul] at hab
      exact Or.inr (Or.inr (Or.inr hab.symm))
  · intro hz
    rw [Submodule.mem_span_pair]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by rw [zero_smul, zero_smul, add_zero]⟩
    · exact ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
    · exact ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
    · exact ⟨1, 1, by rw [one_smul, one_smul]⟩

lemma mem_span_pair_mats_iff (M1 M2 w : Mat52 F2) :
    w ∈ Submodule.span F2 ({M1, M2} : Set (Mat52 F2)) ↔ MInSpanF M1 M2 w := by
  constructor
  · intro hw
    rw [Submodule.mem_span_pair] at hw
    rcases hw with ⟨a, b, hab⟩
    rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl
    · rw [zero_smul, zero_smul, add_zero] at hab
      exact Or.inl hab.symm
    · rw [zero_smul, one_smul, zero_add] at hab
      exact Or.inr (Or.inr (Or.inl hab.symm))
    · rw [one_smul, zero_smul, add_zero] at hab
      exact Or.inr (Or.inl hab.symm)
    · rw [one_smul, one_smul] at hab
      exact Or.inr (Or.inr (Or.inr hab.symm))
  · intro hw
    rw [Submodule.mem_span_pair]
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by rw [zero_smul, zero_smul, add_zero]⟩
    · exact ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
    · exact ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
    · exact ⟨1, 1, by rw [one_smul, one_smul]⟩

/-- The compression lemma for two `5 × 2` matrices over `F₂` in the actual
`BMat`/`BVec` model. -/
theorem compression_BMat_pair (M1 M2 : Mat52 F2) :
    ∃ V : Submodule F2 V5,
      IsPlane2 V ∧
        BMat (Submodule.span F2 ({M1, M2} : Set (Mat52 F2))) ⊆ BVec V := by
  obtain ⟨p, q, hp, hq, hpq, hwit⟩ := exists_plane_witness M1 M2
  let V : Submodule F2 V5 := Submodule.span F2 ({p, q} : Set V5)
  have hV : IsPlane2 V := isPlane2_span_pair hp hq hpq
  refine ⟨V, hV, ?_⟩
  intro L hL
  unfold BMat at hL
  rcases hL with ⟨hLplane, w, hwW, hwne, horth⟩
  have hwSpan : MInSpanF M1 M2 w := (mem_span_pair_mats_iff M1 M2 w).mp hwW
  obtain ⟨u, hu0, huplane, hucol⟩ := hwit w hwSpan hwne
  unfold BVec
  refine ⟨hLplane, u, ?_, hu0, ?_⟩
  · exact (mem_span_pair_vec_iff p q u).mpr huplane
  · intro l hl
    rw [mem_vecPerp]
    rcases hucol with hucol | hucol
    · have hl0 : dot l (c0 w) = 0 := (horth l hl) 0
      rw [hucol, dot_comm_v5]
      exact hl0
    · have hl1 : dot l (c1 w) = 0 := (horth l hl) 1
      rw [hucol, dot_comm_v5]
      exact hl1

lemma exists_pair_span_of_finrank_le_two (W : Submodule F2 (Mat52 F2))
    (hW : Module.finrank F2 W ≤ 2) :
    ∃ M1 M2 : Mat52 F2,
      W = Submodule.span F2 ({M1, M2} : Set (Mat52 F2)) := by
  let n := Module.finrank F2 W
  let b : Module.Basis (Fin n) F2 W := Module.finBasis F2 W
  let M1 : Mat52 F2 :=
    if h0 : 0 < n then (b ⟨0, h0⟩ : Mat52 F2) else 0
  let M2 : Mat52 F2 :=
    if h1 : 1 < n then (b ⟨1, h1⟩ : Mat52 F2) else 0
  refine ⟨M1, M2, ?_⟩
  apply le_antisymm
  · intro z hz
    have hrep : (∑ i : Fin n, (b.repr ⟨z, hz⟩) i • (b i : Mat52 F2)) = z := by
      have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Subtype.coe_eta]
        using h2
    rw [← hrep]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have hilt2 : i.val < 2 := lt_of_lt_of_le i.isLt (by simpa only [n] using hW)
    have hle1 : i.val ≤ 1 := Nat.lt_succ_iff.mp hilt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hi0 | hi1
    · have h0 : 0 < n := by rw [← hi0]; exact i.isLt
      have hbieq : b i = b ⟨0, h0⟩ := congrArg b (Fin.ext hi0)
      rw [show (b i : Mat52 F2) = (b ⟨0, h0⟩ : Mat52 F2) from congrArg Subtype.val hbieq]
      apply Submodule.subset_span
      left
      unfold M1
      rw [dif_pos h0]
    · have h1 : 1 < n := by rw [← hi1]; exact i.isLt
      have hbieq : b i = b ⟨1, h1⟩ := congrArg b (Fin.ext hi1)
      rw [show (b i : Mat52 F2) = (b ⟨1, h1⟩ : Mat52 F2) from congrArg Subtype.val hbieq]
      apply Submodule.subset_span
      right
      unfold M2
      rw [dif_pos h1]
      exact Set.mem_singleton _
  · apply Submodule.span_le.mpr
    rintro z (rfl | rfl)
    · unfold M1
      by_cases h0 : 0 < n
      · rw [dif_pos h0]
        exact (b ⟨0, h0⟩).2
      · rw [dif_neg h0]
        exact W.zero_mem
    · unfold M2
      by_cases h1 : 1 < n
      · rw [dif_pos h1]
        exact (b ⟨1, h1⟩).2
      · rw [dif_neg h1]
        exact W.zero_mem

/-- The compression lemma of `lem:compression` in the actual `BMat`/`BVec`
model over `F₂`, for any subspace `W ≤ M_{5×2}(F₂)` of dimension at most two. -/
theorem compression_BMat_of_finrank_le_two (W : Submodule F2 (Mat52 F2))
    (hW : Module.finrank F2 W ≤ 2) :
    ∃ V : Submodule F2 V5, IsPlane2 V ∧ BMat W ⊆ BVec V := by
  rcases exists_pair_span_of_finrank_le_two W hW with ⟨M1, M2, rfl⟩
  exact compression_BMat_pair M1 M2

end ZpdAffineRank.MonomialS2
