import Research.Zpd.Dim7Upper

/-!
# The codimension-three exclusion for `K_B` (`thm:typeB`)

We formalize the upper-bound argument of Theorem `thm:typeB`:
any surjective linear map `π : V_{K_B} → K^3` and any `b ∈ K^3` have
a preimage in `V_{K_B}` of matrix rank at most two.  The proof uses the
reciprocal-pair lemma `reciprocal_lemma` already proved in `Dim7Upper.lean`.
-/

open Matrix
open scoped Matrix

set_option maxHeartbeats 800000

namespace ZpdDim7Exact

open ZpdPaper

variable {K : Type*} [Field K]

/-! ## Matrix units and the allowed support of `K_B` -/

/-- The set of allowed positions of the `K_B` kernel normal form. -/
noncomputable def ΩB7 : Finset (Fin 7 × Fin 7) := by
  classical
  exact Finset.univ.filter (fun p => AllowedB p.1 p.2)

@[simp] lemma mem_ΩB7 {p : Fin 7 × Fin 7} :
    p ∈ ΩB7 ↔ AllowedB p.1 p.2 := by
  simp only [ΩB7, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A position of the top-left `3 × 3` block lies in `ZKB` exactly when it is
not allowed. -/
lemma mem_ZKB_image_iff {i j : Fin 7} :
    (i, j) ∈ ZKB.image emb3 ↔ ¬ AllowedB i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [ZKB, emb3, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, AllowedB]
  all_goals norm_num

lemma VK_KB_eq_coordZero7 :
    VK (KB (K := K)) = coordZero7 (K := K) (ZKB.image emb3) :=
  VK_coordSub_eq_coordZero7 ZKB

/-- Membership in `V_{K_B}` in terms of allowed positions. -/
lemma mem_VK_KB_iff_allowed {M : Mat7 K} :
    M ∈ VK (KB (K := K)) ↔ ∀ i j : Fin 7, ¬ AllowedB i j → M i j = 0 := by
  rw [VK_KB_eq_coordZero7, mem_coordZero7]
  constructor
  · intro h i j hna
    exact h (i, j) (mem_ZKB_image_iff.mpr hna)
  · intro h p hp
    exact h p.1 p.2 (mem_ZKB_image_iff.mp hp)

/-- An allowed matrix unit lies in `V_{K_B}`. -/
lemma single_mem_VK_KB {p : Fin 7 × Fin 7} (hp : AllowedB p.1 p.2) (a : K) :
    Matrix.single p.1 p.2 a ∈ VK (KB (K := K)) := by
  rw [mem_VK_KB_iff_allowed]
  intro i j hna
  have hne : ¬ (p.1 = i ∧ p.2 = j) := by
    intro h
    apply hna
    rw [← h.1, ← h.2]
    exact hp
  simp only [Matrix.single_apply, hne, ite_false]

/-- The span of the allowed matrix units is exactly `V_{K_B}`. -/
noncomputable def EsubB : Submodule K (Mat7 K) :=
  Submodule.span K (Set.range fun p : ΩB7 =>
    Matrix.single (p.1.1) (p.1.2) (1 : K))

lemma EsubB_le_VK : EsubB (K := K) ≤ VK (KB (K := K)) := by
  intro M hM
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · intro x hx
    rcases hx with ⟨p, rfl⟩
    exact single_mem_VK_KB (mem_ΩB7.mp p.2) 1
  · exact (VK (KB (K := K))).zero_mem
  · intro x y hx hy hxv hyv
    exact (VK (KB (K := K))).add_mem hxv hyv
  · intro c x hx hxv
    exact (VK (KB (K := K))).smul_mem c hxv

lemma eq_sum_ΩB (M : Mat7 K) (hM : M ∈ VK (KB (K := K))) :
    M = ∑ p : ΩB7, M (p.1.1) (p.1.2) • Matrix.single (p.1.1) (p.1.2) (1 : K) := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  by_cases hallow : AllowedB i j
  · let p0 : ΩB7 := ⟨(i, j), mem_ΩB7.mpr hallow⟩
    rw [Finset.sum_eq_single p0]
    · simp only [Matrix.smul_apply, Matrix.single_apply, p0, and_self, if_true,
        smul_eq_mul, mul_one]
    · intro p _ hpne
      simp only [Matrix.smul_apply, Matrix.single_apply]
      have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
        intro h
        apply hpne
        apply Subtype.ext
        exact Prod.ext h.1 h.2
      simp only [hne, ite_false, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ p0) hnot
  · have hzero : M i j = 0 := (mem_VK_KB_iff_allowed (K := K)).mp hM i j hallow
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro p _
    simp only [Matrix.smul_apply, Matrix.single_apply]
    have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
      intro h
      apply hallow
      rw [← h.1, ← h.2]
      exact mem_ΩB7.mp p.2
    simp only [hne, ite_false, smul_zero]

lemma VK_KB_eq_EsubB : VK (KB (K := K)) = EsubB (K := K) := by
  apply le_antisymm
  · intro M hM
    have hsum := eq_sum_ΩB (K := K) M hM
    rw [hsum]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨p, rfl⟩
  · exact EsubB_le_VK

/-! ## The ambient extension of `π` and its row/column spans -/

/-- Abbreviation for the ambient space `V_{K_B}`. -/
noncomputable abbrev VB (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  VK (KB (K := K))

/-- Row coordinate of an allowed position. -/
def prow (p : ΩB7) : Fin 7 := (p : Fin 7 × Fin 7).1

/-- Column coordinate of an allowed position. -/
def pcol (p : ΩB7) : Fin 7 := (p : Fin 7 × Fin 7).2

/-- The allowed matrix unit as an element of `V_{K_B}`. -/
noncomputable def Ep (p : ΩB7) : VB K :=
  ⟨Matrix.single (prow p) (pcol p) (1 : K),
    single_mem_VK_KB (mem_ΩB7.mp p.2) 1⟩

@[simp] lemma Ep_val (p : ΩB7) :
    (Ep (K := K) p).1 = Matrix.single (prow p) (pcol p) (1 : K) := rfl

/-- The image of an allowed matrix unit under `π`. -/
noncomputable def vOf (π : VB K →ₗ[K] (Fin 3 → K)) (p : ΩB7) : Fin 3 → K :=
  π (Ep p)

/-- The ambient linear map extending `π` through the coordinate decomposition
of `V_{K_B}`. -/
noncomputable def Lambda (π : VB K →ₗ[K] (Fin 3 → K)) :
    Mat7 K →ₗ[K] (Fin 3 → K) where
  toFun M := ∑ p : ΩB7, M (prow p) (pcol p) • vOf (K := K) π p
  map_add' M N := by
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    ext i
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

lemma pi_eq_Lambda (π : VB K →ₗ[K] (Fin 3 → K)) (M : VB K) :
    π M = Lambda π M.1 := by
  have hsum := eq_sum_ΩB (K := K) M.1 M.2
  have hV : M = ∑ p : ΩB7, M.1 (prow p) (pcol p) • Ep p := by
    apply Subtype.ext
    change M.1 = (∑ p : ΩB7, M.1 (prow p) (pcol p) • Ep p).1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Ep_val]
    exact hsum
  calc
    π M = π (∑ p : ΩB7, M.1 (prow p) (pcol p) • Ep p) := congrArg π hV
    _ = ∑ p : ΩB7, M.1 (prow p) (pcol p) • π (Ep p) := by
      simp only [map_sum, map_smul]
    _ = Lambda π M.1 := rfl

/-- The row span of the images of allowed units in row `i`. -/
def rowSpan (π : VB K →ₗ[K] (Fin 3 → K)) (i : Fin 7) : Submodule K (Fin 3 → K) :=
  Submodule.span K {x | ∃ p : ΩB7, prow p = i ∧ x = vOf π p}

/-- The column span of the images of allowed units in column `j`. -/
def colSpan (π : VB K →ₗ[K] (Fin 3 → K)) (j : Fin 7) : Submodule K (Fin 3 → K) :=
  Submodule.span K {x | ∃ p : ΩB7, pcol p = j ∧ x = vOf π p}

lemma vOf_mem_rowSpan (π : VB K →ₗ[K] (Fin 3 → K)) (p : ΩB7) :
    vOf π p ∈ rowSpan π (prow p) :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

lemma vOf_mem_colSpan (π : VB K →ₗ[K] (Fin 3 → K)) (p : ΩB7) :
    vOf π p ∈ colSpan π (pcol p) :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

/-- A matrix whose rows are supported in a set `s` of cardinal at most two
has rank at most two. -/
lemma rank_le_two_of_row_support {M : Mat7 K} {s : Finset (Fin 7)}
    (h : ∀ r j : Fin 7, r ∉ s → M r j = 0) (hs : s.card ≤ 2) :
    M.rank ≤ 2 := by
  classical
  have hsub : Function.support M.row ⊆ (s : Set (Fin 7)) := by
    intro r hr
    simp only [Function.mem_support, Matrix.row] at hr
    by_contra hrs
    apply hr
    funext j
    exact h r j hrs
  have hle := Matrix.rank_le_card_of_support_subset M s hsub
  exact le_trans hle hs

/-- A matrix whose columns are supported in a set `s` of cardinal at most two
has rank at most two. -/
lemma rank_le_two_of_col_support {M : Mat7 K} {s : Finset (Fin 7)}
    (h : ∀ i c : Fin 7, c ∉ s → M i c = 0) (hs : s.card ≤ 2) :
    M.rank ≤ 2 := by
  have hrow : (Mᵀ).rank ≤ 2 := by
    apply rank_le_two_of_row_support (M := Mᵀ) (s := s)
    · intro r j hr
      change M j r = 0
      exact h j r hr
    · exact hs
  rwa [Matrix.rank_transpose] at hrow

lemma rowSpan_lift (π : VB K →ₗ[K] (Fin 3 → K)) (i : Fin 7) {x : Fin 3 → K}
    (hx : x ∈ rowSpan π i) :
    ∃ M : VB K, (∀ r j : Fin 7, r ≠ i → M.1 r j = 0) ∧
      M.1.rank ≤ 2 ∧ π M = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro x hx
    rcases hx with ⟨p, hprow, rfl⟩
    refine ⟨Ep p, ?_, ?_, rfl⟩
    · intro r j hr
      change Matrix.single (prow p) (pcol p) (1 : K) r j = 0
      have hne : ¬ (prow p = r ∧ pcol p = j) := by
        intro h
        exact hr (by rw [← h.1, hprow])
      simp only [Matrix.single_apply, hne, ite_false]
    · apply rank_le_two_of_row_support (s := {i})
      · intro r j hr
        have hrne : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_singleton_self i)
        change Matrix.single (prow p) (pcol p) (1 : K) r j = 0
        have hne : ¬ (prow p = r ∧ pcol p = j) := by
          intro h
          exact hrne (by rw [← h.1, hprow])
        simp only [Matrix.single_apply, hne, ite_false]
      · simp only [Finset.card_singleton]
        norm_num
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro r j _
      rfl
    · change (0 : Mat7 K).rank ≤ 2
      simp only [Matrix.rank_zero]
      norm_num
    · exact map_zero π
  · intro x y hx hy hxl hyl
    rcases hxl with ⟨Mx, hxrow, hxrank, hxpi⟩
    rcases hyl with ⟨My, hyrow, hyrank, hypi⟩
    refine ⟨Mx + My, ?_, ?_, ?_⟩
    · intro r j hr
      change (Mx.1 + My.1) r j = 0
      simp only [Matrix.add_apply, hxrow r j hr, hyrow r j hr, add_zero]
    · apply rank_le_two_of_row_support (s := {i})
      · intro r j hr
        have hrne : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_singleton_self i)
        change (Mx.1 + My.1) r j = 0
        simp only [Matrix.add_apply, hxrow r j hrne, hyrow r j hrne, add_zero]
      · simp only [Finset.card_singleton]
        norm_num
    · simp only [map_add, hxpi, hypi]
  · intro c x hx hxl
    rcases hxl with ⟨Mx, hxrow, hxrank, hxpi⟩
    refine ⟨c • Mx, ?_, ?_, ?_⟩
    · intro r j hr
      change (c • Mx.1) r j = 0
      simp only [Matrix.smul_apply, hxrow r j hr, smul_zero]
    · apply rank_le_two_of_row_support (s := {i})
      · intro r j hr
        have hrne : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_singleton_self i)
        change (c • Mx.1) r j = 0
        simp only [Matrix.smul_apply, hxrow r j hrne, smul_zero]
      · simp only [Finset.card_singleton]
        norm_num
    · simp only [map_smul, hxpi]

lemma colSpan_lift (π : VB K →ₗ[K] (Fin 3 → K)) (j : Fin 7) {x : Fin 3 → K}
    (hx : x ∈ colSpan π j) :
    ∃ M : VB K, (∀ r c : Fin 7, c ≠ j → M.1 r c = 0) ∧
      M.1.rank ≤ 2 ∧ π M = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro x hx
    rcases hx with ⟨p, hpcol, rfl⟩
    refine ⟨Ep p, ?_, ?_, rfl⟩
    · intro r c hc
      change Matrix.single (prow p) (pcol p) (1 : K) r c = 0
      have hne : ¬ (prow p = r ∧ pcol p = c) := by
        intro h
        exact hc (by rw [← h.2, hpcol])
      simp only [Matrix.single_apply, hne, ite_false]
    · apply rank_le_two_of_col_support (s := {j})
      · intro r c hc
        have hcne : c ≠ j := fun h => hc (by rw [h]; exact Finset.mem_singleton_self j)
        change Matrix.single (prow p) (pcol p) (1 : K) r c = 0
        have hne : ¬ (prow p = r ∧ pcol p = c) := by
          intro h
          exact hcne (by rw [← h.2, hpcol])
        simp only [Matrix.single_apply, hne, ite_false]
      · simp only [Finset.card_singleton]
        norm_num
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro r c _
      rfl
    · change (0 : Mat7 K).rank ≤ 2
      simp only [Matrix.rank_zero]
      norm_num
    · exact map_zero π
  · intro x y hx hy hxl hyl
    rcases hxl with ⟨Mx, hxcol, hxrank, hxpi⟩
    rcases hyl with ⟨My, hycol, hyrank, hypi⟩
    refine ⟨Mx + My, ?_, ?_, ?_⟩
    · intro r c hc
      change (Mx.1 + My.1) r c = 0
      simp only [Matrix.add_apply, hxcol r c hc, hycol r c hc, add_zero]
    · apply rank_le_two_of_col_support (s := {j})
      · intro r c hc
        have hcne : c ≠ j := fun h => hc (by rw [h]; exact Finset.mem_singleton_self j)
        change (Mx.1 + My.1) r c = 0
        simp only [Matrix.add_apply, hxcol r c hcne, hycol r c hcne, add_zero]
      · simp only [Finset.card_singleton]
        norm_num
    · simp only [map_add, hxpi, hypi]
  · intro c x hx hxl
    rcases hxl with ⟨Mx, hxcol, hxrank, hxpi⟩
    refine ⟨c • Mx, ?_, ?_, ?_⟩
    · intro r j' hj'
      change (c • Mx.1) r j' = 0
      simp only [Matrix.smul_apply, hxcol r j' hj', smul_zero]
    · apply rank_le_two_of_col_support (s := {j})
      · intro r c' hc'
        have hcne : c' ≠ j := fun h => hc' (by rw [h]; exact Finset.mem_singleton_self j)
        change (c • Mx.1) r c' = 0
        simp only [Matrix.smul_apply, hxcol r c' hcne, smul_zero]
      · simp only [Finset.card_singleton]
        norm_num
    · simp only [map_smul, hxpi]


/-! ## Dimension bounds for the row and column spans -/

lemma finrank_K3 : Module.finrank K (Fin 3 → K) = 3 := by
  rw [Module.finrank_fintype_fun_eq_card]
  norm_num

lemma finrank_le_two_of_not_mem {T : Submodule K (Fin 3 → K)} {b : Fin 3 → K}
    (hb : b ∉ T) : Module.finrank K T ≤ 2 := by
  have hne : T ≠ ⊤ := by
    intro h
    apply hb
    rw [h]
    exact Submodule.mem_top
  have hlt := Submodule.finrank_lt hne
  rw [finrank_K3] at hlt
  exact Nat.le_of_lt_succ hlt

lemma span_range_vOf_eq_top (π : VB K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) :
    Submodule.span K (Set.range (vOf (K := K) π)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rcases hπ x with ⟨M, hM⟩
  rw [← hM, pi_eq_Lambda]
  change (∑ p : ΩB7, M.1 (prow p) (pcol p) • vOf π p) ∈
    Submodule.span K (Set.range (vOf (K := K) π))
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨p, rfl⟩

lemma b_not_mem_rowSpan (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (i : Fin 7) :
    b ∉ rowSpan π i := by
  intro hb
  rcases rowSpan_lift π i hb with ⟨M, _hrow, hrank, hpi⟩
  exact hno M hrank hpi

lemma b_not_mem_rowSpan_sup (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (i k : Fin 7) :
    b ∉ rowSpan π i ⊔ rowSpan π k := by
  intro hb
  rcases (Submodule.mem_sup.mp hb) with ⟨y, hy, z, hz, hyz⟩
  rcases rowSpan_lift π i hy with ⟨My, hmyrow, _hmyrank, hmy⟩
  rcases rowSpan_lift π k hz with ⟨Mz, hmzrow, _hmzrank, hmz⟩
  let M : VB K := My + Mz
  have hrow : ∀ r j : Fin 7, r ∉ ({i, k} : Finset (Fin 7)) → M.1 r j = 0 := by
    intro r j hr
    have hri : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_insert_self i {k})
    have hrk : r ≠ k := fun h => hr (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    change (My.1 + Mz.1) r j = 0
    simp only [Matrix.add_apply, hmyrow r j hri, hmzrow r j hrk, add_zero]
  have hrank : M.1.rank ≤ 2 :=
    rank_le_two_of_row_support (M := M.1) hrow (Finset.card_le_two)
  have hpi : π M = b := by
    change π (My + Mz) = b
    rw [map_add, hmy, hmz, hyz]
  exact hno M hrank hpi

lemma b_not_mem_colSpan (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (j : Fin 7) :
    b ∉ colSpan π j := by
  intro hb
  rcases colSpan_lift π j hb with ⟨M, _hcol, hrank, hpi⟩
  exact hno M hrank hpi

lemma b_not_mem_colSpan_sup (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (j l : Fin 7) :
    b ∉ colSpan π j ⊔ colSpan π l := by
  intro hb
  rcases (Submodule.mem_sup.mp hb) with ⟨y, hy, z, hz, hyz⟩
  rcases colSpan_lift π j hy with ⟨My, hmycol, _hmyrank, hmy⟩
  rcases colSpan_lift π l hz with ⟨Mz, hmzcol, _hmzrank, hmz⟩
  let M : VB K := My + Mz
  have hcol : ∀ r c : Fin 7, c ∉ ({j, l} : Finset (Fin 7)) → M.1 r c = 0 := by
    intro r c hc
    have hcj : c ≠ j := fun h => hc (by rw [h]; exact Finset.mem_insert_self j {l})
    have hcl : c ≠ l := fun h => hc (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
    change (My.1 + Mz.1) r c = 0
    simp only [Matrix.add_apply, hmycol r c hcj, hmzcol r c hcl, add_zero]
  have hrank : M.1.rank ≤ 2 :=
    rank_le_two_of_col_support (M := M.1) hcol (Finset.card_le_two)
  have hpi : π M = b := by
    change π (My + Mz) = b
    rw [map_add, hmy, hmz, hyz]
  exact hno M hrank hpi

lemma rowSpan_finrank_le_one (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hπ : Function.Surjective π)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (i : Fin 7) :
    Module.finrank K (rowSpan π i) ≤ 1 := by
  have hbnot : b ∉ rowSpan π i := b_not_mem_rowSpan π b hno i
  have hdimle2 : Module.finrank K (rowSpan π i) ≤ 2 :=
    finrank_le_two_of_not_mem hbnot
  by_contra hgt
  have hge2 : 2 ≤ Module.finrank K (rowSpan π i) :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hdim2 : Module.finrank K (rowSpan π i) = 2 :=
    le_antisymm hdimle2 hge2
  have hle_all : ∀ k : Fin 7, rowSpan π k ≤ rowSpan π i := by
    intro k
    let S : Submodule K (Fin 3 → K) := rowSpan π i ⊔ rowSpan π k
    have hbnot_sup : b ∉ S :=
      b_not_mem_rowSpan_sup π b hno i k
    have hsup_le2 : Module.finrank K S ≤ 2 :=
      finrank_le_two_of_not_mem hbnot_sup
    have hmono : Module.finrank K (rowSpan π i) ≤ Module.finrank K S :=
      Submodule.finrank_mono (le_sup_left : rowSpan π i ≤ S)
    have hsup_ge2 : 2 ≤ Module.finrank K S := by
      simpa [hdim2] using hmono
    have hsupeq : Module.finrank K S = 2 :=
      le_antisymm hsup_le2 hsup_ge2
    have heq : S = rowSpan π i :=
      (Submodule.eq_of_le_of_finrank_eq (le_sup_left : rowSpan π i ≤ S)
        (by rw [hsupeq, hdim2])).symm
    rw [← heq]
    exact le_sup_right
  have hspan_le : Submodule.span K (Set.range (vOf (K := K) π)) ≤ rowSpan π i := by
    apply Submodule.span_le.mpr
    rintro x ⟨p, rfl⟩
    exact hle_all (prow p) (vOf_mem_rowSpan π p)
  have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ rowSpan π i := by
    rw [← span_range_vOf_eq_top π hπ]
    exact hspan_le
  exact hbnot (htop_le Submodule.mem_top)

lemma colSpan_finrank_le_one (π : VB K →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (hπ : Function.Surjective π)
    (hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b) (j : Fin 7) :
    Module.finrank K (colSpan π j) ≤ 1 := by
  have hbnot : b ∉ colSpan π j := b_not_mem_colSpan π b hno j
  have hdimle2 : Module.finrank K (colSpan π j) ≤ 2 :=
    finrank_le_two_of_not_mem hbnot
  by_contra hgt
  have hge2 : 2 ≤ Module.finrank K (colSpan π j) :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hdim2 : Module.finrank K (colSpan π j) = 2 :=
    le_antisymm hdimle2 hge2
  have hle_all : ∀ l : Fin 7, colSpan π l ≤ colSpan π j := by
    intro l
    let S : Submodule K (Fin 3 → K) := colSpan π j ⊔ colSpan π l
    have hbnot_sup : b ∉ S :=
      b_not_mem_colSpan_sup π b hno j l
    have hsup_le2 : Module.finrank K S ≤ 2 :=
      finrank_le_two_of_not_mem hbnot_sup
    have hmono : Module.finrank K (colSpan π j) ≤ Module.finrank K S :=
      Submodule.finrank_mono (le_sup_left : colSpan π j ≤ S)
    have hsup_ge2 : 2 ≤ Module.finrank K S := by
      simpa [hdim2] using hmono
    have hsupeq : Module.finrank K S = 2 :=
      le_antisymm hsup_le2 hsup_ge2
    have heq : S = colSpan π j :=
      (Submodule.eq_of_le_of_finrank_eq (le_sup_left : colSpan π j ≤ S)
        (by rw [hsupeq, hdim2])).symm
    rw [← heq]
    exact le_sup_right
  have hspan_le : Submodule.span K (Set.range (vOf (K := K) π)) ≤ colSpan π j := by
    apply Submodule.span_le.mpr
    rintro x ⟨p, rfl⟩
    exact hle_all (pcol p) (vOf_mem_colSpan π p)
  have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ colSpan π j := by
    rw [← span_range_vOf_eq_top π hπ]
    exact hspan_le
  exact hbnot (htop_le Submodule.mem_top)


/-! ## Row-span tools and rank bounds for five-term matrices -/

lemma finrank_span_pair_le_two (v w : Fin 7 → K) :
    Module.finrank K (Submodule.span K ({v, w} : Set (Fin 7 → K))) ≤ 2 := by
  let f : (Fin 2 → K) →ₗ[K] (Fin 7 → K) :=
    { toFun := fun a => a 0 • v + a 1 • w
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [smul_add, smul_smul, smul_smul] }
  have hrange : LinearMap.range f = Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    apply le_antisymm
    · rintro x ⟨a, rfl⟩
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by right; rfl))
    · intro x hx
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨a, b, hx⟩
      refine ⟨![a, b], ?_⟩
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      exact hx
  calc
    Module.finrank K (Submodule.span K ({v, w} : Set (Fin 7 → K)))
        = Module.finrank K (LinearMap.range f) := by rw [hrange]
    _ ≤ Module.finrank K (Fin 2 → K) := LinearMap.finrank_range_le f
    _ = 2 := by rw [Module.finrank_fintype_fun_eq_card]; norm_num

lemma rank_le_two_of_rows_span_le_two {M : Mat7 K} (v w : Fin 7 → K)
    (h : ∀ i, M.row i ∈ Submodule.span K ({v, w} : Set (Fin 7 → K))) :
    M.rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_row M]
  have hspan : Submodule.span K (Set.range M.row) ≤
      Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact h i
  exact le_trans (Submodule.finrank_mono hspan) (finrank_span_pair_le_two v w)

lemma pair_linearIndependent {E : Type*} [AddCommGroup E] [Module K E]
    {f : Fin 3 → E} (hli : LinearIndependent K f) {a b : Fin 3} (hab : a ≠ b) :
    LinearIndependent K ![f a, f b] := by
  let g : Fin 2 → Fin 3 := ![a, b]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [g] using hij) hab
    · exact absurd (by simpa [g] using hij) (Ne.symm hab)
    · rfl
  have hcomp := hli.comp g hg
  have hfuneq : f ∘ g = ![f a, f b] := by
    funext i
    fin_cases i <;> rfl
  rw [hfuneq] at hcomp
  exact hcomp

lemma eq_or_eq_or_third {a b t : Fin 3} (hab : a ≠ b) :
    t = a ∨ t = b ∨ t = thirdIndex a b := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;>
    simp only [thirdIndex, Fin.reduceEq, if_true, if_false, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] at hab ⊢
  all_goals norm_num at hab
  all_goals simp

lemma span_singleton_inf_span_singleton_eq_bot {x y : Fin 3 → K}
    (h : LinearIndependent K ![x, y]) :
    (K ∙ x) ⊓ (K ∙ y) = ⊥ := by
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_bot]
    rcases Submodule.mem_inf.mp hz with ⟨hzx, hzy⟩
    rcases (Submodule.mem_span_singleton).mp hzx with ⟨a, rfl⟩
    rcases (Submodule.mem_span_singleton).mp hzy with ⟨b, hb⟩
    have hrel : a • x + (-b) • y = 0 := by
      rw [← hb, neg_smul, add_neg_cancel]
    have hcoeff := (LinearIndependent.pair_iff).mp h a (-b) hrel
    rw [hcoeff.1, zero_smul]
  · exact bot_le

/-- A matrix built from the five terms appearing in the Type B construction
has rank at most two. -/
lemma rank_five_term_le_two (r c : Fin 3 → Fin 7)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (lam : Fin 3 → K) (ia ib : Fin 3) (hab : ia ≠ ib) :
    let T : Mat7 K :=
      (∑ t : Fin 3, lam t • Matrix.single (r t) (c t) (1 : K)) +
      (1 : K) • Matrix.single (r ia) (c ib) 1 +
      (lam ia * lam ib) • Matrix.single (r ib) (c ia) 1
    T.rank ≤ 2 := by
  intro T
  classical
  let ic := thirdIndex ia ib
  have hic_ia : ic ≠ ia := thirdIndex_ne_left hab
  have hic_ib : ic ≠ ib := thirdIndex_ne_right hab
  let v : Fin 7 → K := T.row (r ia)
  let w : Fin 7 → K := T.row (r ic)
  have hrowsep : ∀ t : Fin 3, t = ia ∨ t = ib ∨ t = ic :=
    fun t => eq_or_eq_or_third (a := ia) (b := ib) (t := t) hab
  have hrow_zero : ∀ i : Fin 7, (∀ t : Fin 3, i ≠ r t) → T.row i = 0 := by
    intro i hi
    funext j
    change T i j = 0
    simp only [T, Matrix.sum_apply, Finset.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    have hsum0 : (∑ t : Fin 3, (if r t = i ∧ c t = j then lam t else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hne : r t ≠ i := fun h => hi t h.symm
      simp only [hne, false_and, ite_false]
    have h3 : ¬ (r ia = i ∧ c ib = j) := fun h => hi ia h.1.symm
    have h4 : ¬ (r ib = i ∧ c ia = j) := fun h => hi ib h.1.symm
    simp only [hsum0, h3, h4, ite_false, zero_add, mul_zero, add_zero]
  have hdiag_eq : ∀ (t : Fin 3) (j : Fin 7),
      (∑ s : Fin 3, (if r s = r t ∧ c s = j then lam s else 0)) =
        (if c t = j then lam t else 0) := by
    intro t j
    rw [Finset.sum_eq_single t]
    · simp only [true_and]
    · intro s _ hs
      have hne : r s ≠ r t := fun h => hs (hr h)
      simp only [hne, false_and, ite_false]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hrow_ib : T.row (r ib) = lam ib • T.row (r ia) := by
    funext j
    change T (r ib) j = lam ib * T (r ia) j
    simp only [T, Matrix.sum_apply, Finset.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.single_apply, Pi.smul_apply, smul_eq_mul, true_and,
      mul_ite, mul_one, mul_zero]
    rw [hdiag_eq ib j, hdiag_eq ia j]
    have h3 : ¬ (r ia = r ib ∧ c ib = j) := by
      intro h
      exact hab (hr h.1)
    have h4 : ¬ (r ib = r ia ∧ c ia = j) := by
      intro h
      exact hab (hr h.1).symm
    simp only [h3, h4, ite_false, zero_add, add_zero, mul_zero]
    by_cases hja : c ia = j
    · have hjb : c ib ≠ j := by
        intro hjb
        exact hab (hc (hja.trans hjb.symm))
      simp only [hja, hjb, ite_true, ite_false]
      ring
    · by_cases hjb : c ib = j
      · simp only [hja, hjb, ite_true, ite_false]
        ring
      · simp only [hja, hjb, ite_false]
        ring
  have hrow_mem : ∀ i : Fin 7, T.row i ∈ Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    intro i
    by_cases hia : i = r ia
    · subst hia
      exact Submodule.subset_span (by left; rfl)
    · by_cases hib : i = r ib
      · subst hib
        rw [hrow_ib]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl))
      · by_cases hic : i = r ic
        · subst hic
          exact Submodule.subset_span (by right; rfl)
        · have hzero := hrow_zero i (by
            intro t
            rcases hrowsep t with rfl | rfl | rfl
            · exact fun h => hia h
            · exact fun h => hib h
            · exact fun h => hic h)
          rw [hzero]
          exact (Submodule.span K ({v, w} : Set (Fin 7 → K))).zero_mem
  exact rank_le_two_of_rows_span_le_two v w hrow_mem

/-! ## The codimension-three exclusion for `K_B` -/

/-- Any surjective linear map `π : V_{K_B} → K^3` and any `b ∈ K^3` have a
rank-at-most-two preimage in `V_{K_B}`.  This is the combinatorial core of
the upper bound in `thm:typeB`. -/
theorem KB_codim3 (π : VB K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K) :
    ∃ M : VB K, M.1.rank ≤ 2 ∧ π M = b := by
  classical
  by_contra hnoex
  have hno : ∀ M : VB K, M.1.rank ≤ 2 → π M ≠ b := by
    intro M hr hpi
    exact hnoex ⟨M, hr, hpi⟩
  have hspan : Submodule.span K (Set.range (vOf (K := K) π)) = ⊤ :=
    span_range_vOf_eq_top π hπ
  have hfr : Module.finrank K (Submodule.span K (Set.range (vOf (K := K) π))) = 3 := by
    rw [hspan]
    simpa using finrank_K3 (K := K)
  obtain ⟨f0, hf0_mem, hf0_span, hf0_indep⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range (vOf (K := K) π))
  let f : Fin 3 → (Fin 3 → K) := fun t => f0 (Fin.cast hfr.symm t)
  have hf_mem : ∀ t, f t ∈ Set.range (vOf (K := K) π) := fun t => hf0_mem _
  have hf_indep : LinearIndependent K f :=
    hf0_indep.comp (fun t => Fin.cast hfr.symm t) (Fin.cast_injective hfr.symm)
  have hf_span_f0 : Submodule.span K (Set.range f) =
      Submodule.span K (Set.range f0) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨t, rfl⟩
      exact Submodule.subset_span ⟨Fin.cast hfr.symm t, rfl⟩
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      refine Submodule.subset_span ⟨Fin.cast hfr i, ?_⟩
      change f0 (Fin.cast hfr.symm (Fin.cast hfr i)) = f0 i
      congr 1
  have hf_span : Submodule.span K (Set.range f) = ⊤ := by
    rw [hf_span_f0, hf0_span, hspan]
  -- Expand `b` in the basis `f`.
  have hbspan : b ∈ Submodule.span K (Set.range f) := by
    rw [hf_span]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun K] at hbspan
  rcases hbspan with ⟨lam, hlam⟩
  have hlam3 : lam 0 • f 0 + lam 1 • f 1 + lam 2 • f 2 = b := by
    have h := hlam
    rw [Fin.sum_univ_three] at h
    exact h
  -- Choose a preimage in `ΩB7` of each basis vector.
  have hp_exists : ∀ t : Fin 3, ∃ p : ΩB7, vOf π p = f t := fun t => hf_mem t
  let pfun : Fin 3 → ΩB7 := fun t => Classical.choose (hp_exists t)
  have hp_spec : ∀ t : Fin 3, vOf π (pfun t) = f t := fun t => Classical.choose_spec (hp_exists t)
  let r : Fin 3 → Fin 7 := fun t => prow (pfun t)
  let c : Fin 3 → Fin 7 := fun t => pcol (pfun t)
  have hdiag : ∀ t, AllowedB (r t) (c t) := fun t => mem_ΩB7.mp (pfun t).2
  -- The rows and columns are distinct.
  have hr_inj : Function.Injective r := by
    intro a a' haa'
    by_contra hne
    have hpair : LinearIndependent K ![f a, f a'] :=
      pair_linearIndependent hf_indep hne
    have hsub : Submodule.span K (Set.range (![f a, f a'] : Fin 2 → (Fin 3 → K))) ≤
        rowSpan π (r a) := by
      apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      fin_cases i
      · have h := vOf_mem_rowSpan π (pfun a)
        have : f a ∈ rowSpan π (r a) := by simpa [r, hp_spec a] using h
        exact this
      · have h := vOf_mem_rowSpan π (pfun a')
        have h' : f a' ∈ rowSpan π (r a') := by simpa [r, hp_spec a'] using h
        have hrb : r a' = r a := haa'.symm
        simpa [hrb] using h'
    have hfr2 : Module.finrank K
        (Submodule.span K (Set.range (![f a, f a'] : Fin 2 → (Fin 3 → K)))) = 2 := by
      rw [finrank_span_eq_card hpair]
      norm_num
    have hmono := Submodule.finrank_mono hsub
    rw [hfr2] at hmono
    have hle := rowSpan_finrank_le_one π b hπ hno (r a)
    exact (show ¬ (2 : ℕ) ≤ 1 by norm_num) (le_trans hmono hle)
  have hc_inj : Function.Injective c := by
    intro a a' haa'
    by_contra hne
    have hpair : LinearIndependent K ![f a, f a'] :=
      pair_linearIndependent hf_indep hne
    have hsub : Submodule.span K (Set.range (![f a, f a'] : Fin 2 → (Fin 3 → K))) ≤
        colSpan π (c a) := by
      apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      fin_cases i
      · have h := vOf_mem_colSpan π (pfun a)
        have : f a ∈ colSpan π (c a) := by simpa [c, hp_spec a] using h
        exact this
      · have h := vOf_mem_colSpan π (pfun a')
        have h' : f a' ∈ colSpan π (c a') := by simpa [c, hp_spec a'] using h
        have hcb : c a' = c a := haa'.symm
        simpa [hcb] using h'
    have hfr2 : Module.finrank K
        (Submodule.span K (Set.range (![f a, f a'] : Fin 2 → (Fin 3 → K)))) = 2 := by
      rw [finrank_span_eq_card hpair]
      norm_num
    have hmono := Submodule.finrank_mono hsub
    rw [hfr2] at hmono
    have hle := colSpan_finrank_le_one π b hπ hno (c a)
    exact (show ¬ (2 : ℕ) ≤ 1 by norm_num) (le_trans hmono hle)
  -- Every row span and every column span equals the line of the corresponding basis vector.
  have hrow_eq : ∀ t : Fin 3, rowSpan π (r t) = K ∙ f t := by
    intro t
    have hmem : f t ∈ rowSpan π (r t) := by
      have h := vOf_mem_rowSpan π (pfun t)
      simpa [r, hp_spec t] using h
    have hle : K ∙ f t ≤ rowSpan π (r t) := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hmem
    have hnz : f t ≠ 0 := hf_indep.ne_zero t
    have hfr1 : Module.finrank K (K ∙ f t) = 1 := finrank_span_singleton hnz
    have hge1 : 1 ≤ Module.finrank K (rowSpan π (r t)) := by
      rw [← hfr1]
      exact Submodule.finrank_mono hle
    have hle1 : Module.finrank K (rowSpan π (r t)) ≤ 1 :=
      rowSpan_finrank_le_one π b hπ hno (r t)
    have hfeq : Module.finrank K (rowSpan π (r t)) = Module.finrank K (K ∙ f t) := by
      rw [hfr1]
      exact le_antisymm hle1 hge1
    exact (Submodule.eq_of_le_of_finrank_eq hle hfeq.symm).symm
  have hcol_eq : ∀ t : Fin 3, colSpan π (c t) = K ∙ f t := by
    intro t
    have hmem : f t ∈ colSpan π (c t) := by
      have h := vOf_mem_colSpan π (pfun t)
      simpa [c, hp_spec t] using h
    have hle : K ∙ f t ≤ colSpan π (c t) := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hmem
    have hnz : f t ≠ 0 := hf_indep.ne_zero t
    have hfr1 : Module.finrank K (K ∙ f t) = 1 := finrank_span_singleton hnz
    have hge1 : 1 ≤ Module.finrank K (colSpan π (c t)) := by
      rw [← hfr1]
      exact Submodule.finrank_mono hle
    have hle1 : Module.finrank K (colSpan π (c t)) ≤ 1 :=
      colSpan_finrank_le_one π b hπ hno (c t)
    have hfeq : Module.finrank K (colSpan π (c t)) = Module.finrank K (K ∙ f t) := by
      rw [hfr1]
      exact le_antisymm hle1 hge1
    exact (Submodule.eq_of_le_of_finrank_eq hle hfeq.symm).symm
  -- The image of an allowed cross position vanishes.
  have hcross_zero : ∀ {a a' : Fin 3}, (haa' : a ≠ a') →
      (hAl : AllowedB (r a) (c a')) →
      vOf π ⟨(r a, c a'), mem_ΩB7.mpr hAl⟩ = 0 := by
    intro a a' haa' hAl
    let q : ΩB7 := ⟨(r a, c a'), mem_ΩB7.mpr hAl⟩
    have hrowmem : vOf π q ∈ rowSpan π (r a) := by
      have h := vOf_mem_rowSpan π q
      simpa [q, prow] using h
    have hcolmem : vOf π q ∈ colSpan π (c a') := by
      have h := vOf_mem_colSpan π q
      simpa [q, pcol] using h
    rw [hrow_eq a] at hrowmem
    rw [hcol_eq a'] at hcolmem
    have hpair : LinearIndependent K ![f a, f a'] :=
      pair_linearIndependent hf_indep haa'
    have hinter := span_singleton_inf_span_singleton_eq_bot hpair
    have hmem : vOf π q ∈ (⊥ : Submodule K (Fin 3 → K)) := by
      rw [← hinter]
      exact Submodule.mem_inf.mpr ⟨hrowmem, hcolmem⟩
    exact (Submodule.mem_bot (R := K)).mp hmem
  -- Every coefficient of `b` in the basis `f` is nonzero.
  have hlam_ne_zero : ∀ t : Fin 3, lam t ≠ 0 := by
    intro t ht
    let s := (otherPair t).1
    let d := (otherPair t).2
    have hst : s ≠ t := otherPair_fst_ne t
    have hdt : d ≠ t := otherPair_snd_ne t
    have hbsum : b = lam s • f s + lam d • f d := by
      fin_cases t
      · have ht0 : lam 0 = 0 := by simpa only [Fin.zero_eta, Fin.reduceFinMk] using ht
        have hs : s = 1 := by
          simp only [s, otherPair, Fin.zero_eta, Fin.reduceFinMk, ite_true, ite_false]
        have hd : d = 2 := by
          simp only [d, otherPair, Fin.zero_eta, Fin.reduceFinMk, ite_true, ite_false]
        rw [← hlam3, hs, hd]
        simp only [ht0, zero_smul, zero_add]
      · have ht1 : lam 1 = 0 := by simpa only [Fin.mk_one, Fin.reduceFinMk] using ht
        have hs : s = 0 := by
          simp only [s, otherPair, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
            Fin.reduceEq, ite_true, ite_false]
        have hd : d = 2 := by
          simp only [d, otherPair, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
            Fin.reduceEq, ite_true, ite_false]
        rw [← hlam3, hs, hd]
        simp only [ht1, zero_smul, zero_add]
        abel
      · have ht2 : lam 2 = 0 := by simpa using ht
        have hs : s = 0 := by
          simp only [s, otherPair, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
            Fin.reduceEq, ite_true, ite_false]
        have hd : d = 1 := by
          simp only [d, otherPair, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
            Fin.reduceEq, ite_true, ite_false]
        rw [← hlam3, hs, hd]
        simp only [ht2, zero_smul, zero_add]
        abel
    have hmem_s : lam s • f s ∈ rowSpan π (r s) := by
      have h := Submodule.smul_mem (rowSpan π (r s)) (lam s)
        (vOf_mem_rowSpan π (pfun s))
      simpa [r, hp_spec s] using h
    have hmem_d : lam d • f d ∈ rowSpan π (r d) := by
      have h := Submodule.smul_mem (rowSpan π (r d)) (lam d)
        (vOf_mem_rowSpan π (pfun d))
      simpa [r, hp_spec d] using h
    have hmem : b ∈ rowSpan π (r s) ⊔ rowSpan π (r d) := by
      apply Submodule.mem_sup.mpr
      exact ⟨lam s • f s, hmem_s, lam d • f d, hmem_d, hbsum.symm⟩
    exact b_not_mem_rowSpan_sup π b hno (r s) (r d) hmem
  -- Apply the reciprocal-pair lemma.
  rcases reciprocal_lemma r c hr_inj hc_inj hdiag with
    ⟨ia, ib, hneab, hcross1, hcross2⟩
  let q1 : ΩB7 := ⟨(r ia, c ib), mem_ΩB7.mpr hcross1⟩
  let q2 : ΩB7 := ⟨(r ib, c ia), mem_ΩB7.mpr hcross2⟩
  let M : VB K :=
    lam 0 • Ep (pfun 0) + lam 1 • Ep (pfun 1) + lam 2 • Ep (pfun 2) +
      (1 : K) • Ep q1 + (lam ia * lam ib) • Ep q2
  -- `π M = b`.
  have hpiM : π M = b := by
    change π (lam 0 • Ep (pfun 0) + lam 1 • Ep (pfun 1) + lam 2 • Ep (pfun 2) +
      (1 : K) • Ep q1 + (lam ia * lam ib) • Ep q2) = b
    simp only [map_add, map_smul, one_smul]
    rw [show π (Ep (pfun 0)) = f 0 from by simpa [vOf] using hp_spec 0,
      show π (Ep (pfun 1)) = f 1 from by simpa [vOf] using hp_spec 1,
      show π (Ep (pfun 2)) = f 2 from by simpa [vOf] using hp_spec 2]
    have hq1 : π (Ep q1) = 0 := by
      change vOf π q1 = 0
      exact hcross_zero hneab hcross1
    have hq2 : π (Ep q2) = 0 := by
      change vOf π q2 = 0
      exact hcross_zero (Ne.symm hneab) hcross2
    rw [hq1, hq2]
    simp only [smul_zero, add_zero]
    exact hlam3
  -- Rank at most two.
  have hMrank : M.1.rank ≤ 2 := by
    have hMval : M.1 =
        (∑ t : Fin 3, lam t • Matrix.single (r t) (c t) (1 : K)) +
          (1 : K) • Matrix.single (r ia) (c ib) 1 +
          (lam ia * lam ib) • Matrix.single (r ib) (c ia) 1 := by
      simp only [M, Submodule.coe_add, Submodule.coe_smul, Ep_val,
        Fin.sum_univ_three, r, c, q1, q2, prow, pcol]
    rw [hMval]
    exact rank_five_term_le_two r c hr_inj hc_inj lam ia ib hneab
  exact hnoex ⟨M, hMrank, hpiM⟩


/-! ## From the codimension-three exclusion to `m(K_B) = 40` -/

/-- Inside any submodule `W` of a finite-dimensional vector space and any
`n ≤ dim W`, there is a subspace of `W` of dimension `n`. -/
lemma exists_submodule_finrank_eq_of_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) (n : ℕ)
    (hn : n ≤ Module.finrank K W) :
    ∃ W0 : Submodule K V, W0 ≤ W ∧ Module.finrank K W0 = n := by
  classical
  let B := Module.finBasis K W
  let fam : Fin n → W := fun i => B (Fin.castLE hn i)
  have hind : LinearIndependent K fam :=
    B.linearIndependent.comp (Fin.castLE hn) (Fin.castLE_injective hn)
  have hindV : LinearIndependent K (fun i : Fin n => ((fam i : W) : V)) := by
    have hmap := hind.map' (Submodule.subtype W)
      (by
        rw [LinearMap.ker_eq_bot]
        exact Subtype.val_injective)
    exact hmap
  refine ⟨Submodule.span K (Set.range fun i : Fin n => ((fam i : W) : V)), ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (fam i).2
  · rw [finrank_span_eq_card hindV]
    simp only [Fintype.card_fin]

lemma finrank_comap_subtype_VB (W : Submodule K (Mat7 K)) (hW : W ≤ VB K) :
    Module.finrank K (W.comap (Submodule.subtype (VB K))) =
      Module.finrank K W := by
  let e : W ≃ₗ[K] W.comap (Submodule.subtype (VB K)) :=
    { toFun := fun w => ⟨⟨w.1, hW w.2⟩, w.2⟩
      invFun := fun x => ⟨x.1.1, Submodule.mem_comap.mp x.2⟩
      map_add' := by intro a b; ext; rfl
      map_smul' := by intro c a; ext; rfl
      left_inv := by intro w; ext; rfl
      right_inv := by intro x; ext; rfl }
  exact e.finrank_eq.symm

/-- `mA (K_B) ≤ 40`: any rank-avoiding affine subspace has dimension at most 40. -/
theorem upper_KB : mA (KB (K := K)) ≤ 40 := by
  apply mA_le_of_forall
  intro v W hAW
  rcases hAW with ⟨hW, hv, hrank⟩
  by_contra hgt
  have h41 : 41 ≤ Module.finrank K W :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  let WV : Submodule K (VB K) := W.comap (Submodule.subtype (VB K))
  have hWVfin : Module.finrank K WV = Module.finrank K W :=
    finrank_comap_subtype_VB W hW
  obtain ⟨W0, hW0le, hW0fin⟩ :=
    exists_submodule_finrank_eq_of_le WV 41 (by rw [hWVfin]; exact h41)
  have hVBfin : Module.finrank K (VB K) = 44 := finrank_VK_coordSub_KB
  have hqfin : Module.finrank K (VB K ⧸ W0) = 3 := by
    rw [Submodule.finrank_quotient, hVBfin, hW0fin]
  let e : (VB K ⧸ W0) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hqfin, finrank_K3])
  let π : VB K →ₗ[K] (Fin 3 → K) := e.toLinearMap.comp W0.mkQ
  have hπ : Function.Surjective π := by
    intro x
    rcases e.surjective x with ⟨q, hq⟩
    rcases Submodule.mkQ_surjective W0 q with ⟨M, rfl⟩
    exact ⟨M, hq⟩
  have hker : LinearMap.ker π = W0 := by
    ext M
    rw [LinearMap.mem_ker]
    constructor
    · intro hM
      have hzero : e (W0.mkQ M) = 0 := hM
      have hq0 : W0.mkQ M = 0 := e.map_eq_zero_iff.mp hzero
      exact (Submodule.Quotient.mk_eq_zero W0).mp hq0
    · intro hM
      change e (W0.mkQ M) = 0
      rw [show W0.mkQ M = 0 from (Submodule.Quotient.mk_eq_zero W0).mpr hM, map_zero]
  let vV : VB K := ⟨v, hv⟩
  rcases KB_codim3 π hπ (π vV) with ⟨M, hMrank, hMpi⟩
  have hmemker : M - vV ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hMpi, sub_self]
  rw [hker] at hmemker
  have hmemWV : M - vV ∈ WV := hW0le hmemker
  have hwW : M.1 - v ∈ W := by
    have h := Submodule.mem_comap.mp hmemWV
    simpa [WV, vV] using h
  have h3 : 3 ≤ M.1.rank := by
    have h := hrank (M.1 - v) hwW
    have heq : v + (M.1 - v) = M.1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    rwa [heq] at h
  have h32 : 3 ≤ 2 := le_trans h3 hMrank
  exact (show ¬ (3 : ℕ) ≤ 2 by norm_num) h32

/-- Theorem `thm:typeB`: the exact value `m(K_B) = 40`. -/
theorem thm_typeB : mA (KB (K := K)) = 40 := by
  apply le_antisymm (upper_KB (K := K))
  rcases lower_B (K := K) with ⟨v, W, hAW, hdim⟩
  rw [← hdim]
  exact le_mA hAW


end ZpdDim7Exact
