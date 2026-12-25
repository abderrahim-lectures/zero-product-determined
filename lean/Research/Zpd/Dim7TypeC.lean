import Research.Zpd.Dim7TypeB

/-!
# The codimension-two exclusion for `K_C` (`thm:typeC`)

This module formalizes the upper-bound argument of Theorem `thm:typeC`
from `papers/zpd-affine-rank-dim7.tex`.
-/

open Matrix
open scoped Matrix

set_option maxHeartbeats 800000

namespace ZpdDim7Exact

open ZpdPaper

variable {K : Type*} [Field K]

/-! ## Basis and rank tools for the Type C normal form -/

/-- The ambient space `V_{K_C}`. -/
noncomputable abbrev VC (K : Type*) [Field K] : Submodule K (Mat7 K) :=
  VK (KC (K := K))

/-- The 40 border positions of a `7 × 7` matrix. -/
noncomputable def ΩBord : Finset (Fin 7 × Fin 7) := by
  classical
  exact Finset.univ.filter (fun p => ¬ (p.1.val < 3 ∧ p.2.val < 3))

@[simp] lemma mem_ΩBord {p : Fin 7 × Fin 7} :
    p ∈ ΩBord ↔ ¬ (p.1.val < 3 ∧ p.2.val < 3) := by
  simp only [ΩBord, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A border matrix unit as an element of `V_{K_C}`. -/
noncomputable def Eb (p : ΩBord) : VC K :=
  ⟨Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K),
    single_mem_VK_border (𝒦 := KC (K := K)) (mem_ΩBord.mp p.2)⟩

@[simp] lemma Eb_val (p : ΩBord) :
    (Eb (K := K) p).1 =
      Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K) := rfl

/-- The four top-left basis matrices of `K_C`. -/
noncomputable def EKa : VC K :=
  ⟨Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) +
      Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K), KC_a_mem⟩

noncomputable def EKb : VC K :=
  ⟨Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K), KC_single11_mem⟩

noncomputable def EKc : VC K :=
  ⟨Matrix.single (1 : Fin 7) (2 : Fin 7) (1 : K), KC_single12_mem⟩

noncomputable def EKd : VC K :=
  ⟨Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K), KC_single21_mem⟩

/-- The explicit top-left matrix `A(a,b,c,d)` of the Type C normal form. -/
def matTop (a b c d : K) : Mat7 K :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then a
    else if i.val = 1 ∧ j.val = 0 then a
    else if i.val = 1 ∧ j.val = 1 then b
    else if i.val = 1 ∧ j.val = 2 then c
    else if i.val = 2 ∧ j.val = 1 then d
    else 0

lemma matTop_zero_of_border {a b c d : K} {i j : Fin 7}
    (hb : ¬ (i.val < 3 ∧ j.val < 3)) : matTop a b c d i j = 0 := by
  unfold matTop
  simp only [Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5
  all_goals
    first | exfalso; exact hb ⟨by linarith [h1.1], by linarith [h1.2]⟩
          | exfalso; exact hb ⟨by linarith [h2.1], by linarith [h2.2]⟩
          | exfalso; exact hb ⟨by linarith [h3.1], by linarith [h3.2]⟩
          | exfalso; exact hb ⟨by linarith [h4.1], by linarith [h4.2]⟩
          | exfalso; exact hb ⟨by linarith [h5.1], by linarith [h5.2]⟩
          | rfl

/-- The combination `a EKa + b EKb + c EKc + d EKd` has underlying matrix
`matTop a b c d`. -/
lemma top_combo_val (a b c d : K) :
    (a • EKa + b • EKb + c • EKc + d • EKd : VC K).1 = matTop a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EKa, EKb, EKc, EKd, matTop, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply]

/-- Every element of `V_{K_C}` decomposes into its four top-left parameters
and its border coordinates. -/
lemma eq_sum_KC (M : VC K) :
    M = M.1 0 1 • EKa + M.1 1 1 • EKb + M.1 1 2 • EKc + M.1 2 1 • EKd +
      ∑ p : ΩBord, M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p := by
  classical
  apply Subtype.ext
  change M.1 =
    ((M.1 0 1 • EKa + M.1 1 1 • EKb + M.1 1 2 • EKc + M.1 2 1 • EKd : VC K).1) +
    (∑ p : ΩBord, (M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p : VC K)).1
  rw [top_combo_val]
  have hsumcoeeq : (∑ p : ΩBord,
        (M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p : VC K)).1 =
      ∑ p : ΩBord, M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 •
        Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K) := by
    change (Submodule.subtype (VC K))
      (∑ p : ΩBord, (M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p : VC K)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul]
    rfl
  rw [hsumcoeeq]
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  by_cases hb : ¬ (i.val < 3 ∧ j.val < 3)
  · rw [matTop_zero_of_border hb]
    simp only [zero_add]
    let p0 : ΩBord := ⟨(i, j), mem_ΩBord.mpr hb⟩
    rw [Finset.sum_eq_single p0]
    · simp only [p0, Eb_val, Matrix.smul_apply, Matrix.single_apply, and_self,
        if_true, smul_eq_mul, mul_one]
    · intro p _ hpne
      simp only [Eb_val, Matrix.smul_apply, Matrix.single_apply]
      have hne : ¬ ((p : Fin 7 × Fin 7).1 = i ∧ (p : Fin 7 × Fin 7).2 = j) := by
        intro h
        apply hpne
        apply Subtype.ext
        exact Prod.ext h.1 h.2
      simp only [hne, ite_false, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ p0) hnot
  · push Not at hb
    have hsum0 : (∑ p : ΩBord, (M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 •
        Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K)) i j) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      simp only [Matrix.smul_apply, Matrix.single_apply]
      have hne : ¬ ((p : Fin 7 × Fin 7).1 = i ∧ (p : Fin 7 × Fin 7).2 = j) := by
        intro h
        have hmem := mem_ΩBord.mp p.2
        apply hmem
        rw [h.1, h.2]
        exact hb
      simp only [hne, ite_false, smul_zero]
    rw [hsum0, add_zero]
    have hMcont : topLeft M.1 ∈ KC (K := K) := M.2
    have hp := KC_props (K := K) hMcont
    -- only nine internal positions remain
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      all_goals exfalso; norm_num at hb
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      all_goals exfalso; norm_num at hb
    have hpM : M.1 0 0 = 0 ∧ M.1 0 2 = 0 ∧ M.1 2 0 = 0 ∧
        M.1 2 2 = 0 ∧ M.1 0 1 = M.1 1 0 := by
      simpa [topLeft_apply] using hp
    rcases hi012 with rfl | rfl | rfl <;> rcases hj012 with rfl | rfl | rfl <;>
      simp [matTop, Matrix.of_apply, hpM.1, hpM.2.1, hpM.2.2.1,
        hpM.2.2.2.1, hpM.2.2.2.2]

/-! ## Rank lemmas for the Type C construction -/

lemma finrank_sup_le (S T : Submodule K (Fin 7 → K)) :
    Module.finrank K (S ⊔ T : Submodule K (Fin 7 → K)) ≤
      Module.finrank K S + Module.finrank K T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  calc
    Module.finrank K (S ⊔ T : Submodule K (Fin 7 → K)) ≤
        Module.finrank K (S ⊔ T : Submodule K (Fin 7 → K)) +
          Module.finrank K (S ⊓ T : Submodule K (Fin 7 → K)) :=
      Nat.le_add_right _ _
    _ = Module.finrank K S + Module.finrank K T := h

/-- Subadditivity of matrix rank for 7 × 7 matrices. -/
lemma matrix_rank_add_le (A B : Mat7 K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_span_range_row (A + B),
    ← Matrix.finrank_span_range_row A, ← Matrix.finrank_span_range_row B]
  have hsub : Submodule.span K (Set.range (A + B).row) ≤
      Submodule.span K (Set.range A.row) ⊔ Submodule.span K (Set.range B.row) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    have hrow : (A + B).row i = A.row i + B.row i := by
      funext j
      simp only [Matrix.row, Matrix.add_apply, Pi.add_apply]
    rw [hrow]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨i, rfl⟩)
  calc
    Module.finrank K (Submodule.span K (Set.range (A + B).row)) ≤
        Module.finrank K
          (Submodule.span K (Set.range A.row) ⊔
            Submodule.span K (Set.range B.row) :
              Submodule K (Fin 7 → K)) :=
      Submodule.finrank_mono hsub
    _ ≤ Module.finrank K (Submodule.span K (Set.range A.row)) +
        Module.finrank K (Submodule.span K (Set.range B.row)) :=
      finrank_sup_le _ _

lemma rank_le_one_of_row_support {M : Mat7 K} {i : Fin 7}
    (h : ∀ r j : Fin 7, r ≠ i → M r j = 0) : M.rank ≤ 1 := by
  classical
  have hsub : Function.support M.row ⊆ (({i} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro r hr
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hri
    have hrowzero : M.row r = 0 := by
      funext j
      exact h r j hri
    exact hr hrowzero
  have hle := Matrix.rank_le_card_of_support_subset M {i} hsub
  simpa only [Finset.card_singleton] using hle

lemma rank_le_one_of_col_support {M : Mat7 K} {j : Fin 7}
    (h : ∀ i c : Fin 7, c ≠ j → M i c = 0) : M.rank ≤ 1 := by
  have hrow : (Mᵀ).rank ≤ 1 := by
    apply rank_le_one_of_row_support (M := Mᵀ) (i := j)
    intro r c hc
    change M c r = 0
    exact h c r hc
  rwa [Matrix.rank_transpose] at hrow

/-- Left factor in the rank-two factorization of `matTop`. -/
def matTopP (a b c d : K) : Matrix (Fin 7) (Fin 2) K :=
  Matrix.of fun i t =>
    if t.val = 0 then
      (if i.val = 0 then a else if i.val = 2 then d else 0)
    else (if i.val = 1 then 1 else 0)

/-- Right factor in the rank-two factorization of `matTop`. -/
def matTopQ (a b c : K) : Matrix (Fin 2) (Fin 7) K :=
  Matrix.of fun t j =>
    if t.val = 0 then
      (if j.val = 1 then 1 else 0)
    else
      (if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else 0)

lemma matTop_eq_mul (a b c d : K) :
    matTop a b c d = matTopP a b c d * matTopQ a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matTop, matTopP, matTopQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The top-left block `A(a,b,c,d)` has rank at most two. -/
lemma rank_matTop_le_two (a b c d : K) : (matTop a b c d).rank ≤ 2 := by
  rw [matTop_eq_mul]
  calc
    (matTopP a b c d * matTopQ a b c).rank ≤ (matTopP a b c d).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by norm_num

/-- On the rank-one locus `a = 0` and `c d = 0`, the top-left block has
rank at most one. -/
lemma rank_matTop_le_one {a b c d : K} (ha : a = 0) (hcd : c = 0 ∨ d = 0) :
    (matTop a b c d).rank ≤ 1 := by
  rcases hcd with hc | hd
  · apply rank_le_one_of_col_support (j := 1)
    intro i j hj
    have hjval : j.val ≠ 1 := fun h => hj (Fin.ext h)
    unfold matTop
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all [ha, hc, hjval]
  · apply rank_le_one_of_row_support (i := 1)
    intro i j hi
    have hival : i.val ≠ 1 := fun h => hi (Fin.ext h)
    unfold matTop
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all [ha, hd, hival]

/-! ## Border row spans and the common line `Q` -/

lemma finrank_K2 : Module.finrank K (Fin 2 → K) = 2 := by
  rw [Module.finrank_fintype_fun_eq_card]
  norm_num

/-- The image of a border matrix unit under `π`. -/
noncomputable def vb (π : VC K →ₗ[K] (Fin 2 → K)) (p : ΩBord) : Fin 2 → K :=
  π (Eb p)

/-- The span of the images of the border units in row `i`. -/
noncomputable def rowBorderSpan (π : VC K →ₗ[K] (Fin 2 → K)) (i : Fin 7) :
    Submodule K (Fin 2 → K) :=
  Submodule.span K {x | ∃ p : ΩBord, (p : Fin 7 × Fin 7).1 = i ∧ x = vb π p}

lemma vb_mem_rowBorderSpan (π : VC K →ₗ[K] (Fin 2 → K)) (p : ΩBord) :
    vb π p ∈ rowBorderSpan π (p : Fin 7 × Fin 7).1 :=
  Submodule.subset_span ⟨p, rfl, rfl⟩

lemma rowBorderSpan_lift (π : VC K →ₗ[K] (Fin 2 → K)) (i : Fin 7)
    {x : Fin 2 → K} (hx : x ∈ rowBorderSpan π i) :
    ∃ M : VC K, (∀ r j : Fin 7, r ≠ i → M.1 r j = 0) ∧
      M.1.rank ≤ 2 ∧ π M = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro x hx
    rcases hx with ⟨p, hprow, rfl⟩
    refine ⟨Eb p, ?_, ?_, rfl⟩
    · intro r j hr
      have hne : ¬ ((p : Fin 7 × Fin 7).1 = r ∧ (p : Fin 7 × Fin 7).2 = j) := by
        intro h
        exact hr (by rw [← h.1, hprow])
      change Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K) r j = 0
      simp only [Matrix.single_apply, hne, ite_false]
    · apply rank_le_two_of_row_support (s := {i})
      · intro r j hr
        have hrne : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_singleton_self i)
        have hne : ¬ ((p : Fin 7 × Fin 7).1 = r ∧ (p : Fin 7 × Fin 7).2 = j) := by
          intro h
          exact hrne (by rw [← h.1, hprow])
        change Matrix.single (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (1 : K) r j = 0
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

lemma finrank_le_one_of_not_mem_K2 {T : Submodule K (Fin 2 → K)} {b : Fin 2 → K}
    (hb : b ∉ T) : Module.finrank K T ≤ 1 := by
  have hne : T ≠ ⊤ := by
    intro h
    apply hb
    rw [h]
    exact Submodule.mem_top
  have hlt := Submodule.finrank_lt hne
  rw [finrank_K2] at hlt
  exact Nat.le_of_lt_succ hlt

lemma b_not_mem_rowBorderSpan (π : VC K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hno : ∀ M : VC K, M.1.rank ≤ 2 → π M ≠ b) (i : Fin 7) :
    b ∉ rowBorderSpan π i := by
  intro hb
  rcases rowBorderSpan_lift π i hb with ⟨M, _hrow, hrank, hpi⟩
  exact hno M hrank hpi

lemma b_not_mem_rowBorderSpan_sup (π : VC K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hno : ∀ M : VC K, M.1.rank ≤ 2 → π M ≠ b) (i k : Fin 7) :
    b ∉ rowBorderSpan π i ⊔ rowBorderSpan π k := by
  intro hb
  rcases (Submodule.mem_sup.mp hb) with ⟨y, hy, z, hz, hyz⟩
  rcases rowBorderSpan_lift π i hy with ⟨My, hmyrow, _hmyrank, hmy⟩
  rcases rowBorderSpan_lift π k hz with ⟨Mz, hmzrow, _hmzrank, hmz⟩
  let M : VC K := My + Mz
  have hrow : ∀ r j : Fin 7, r ∉ ({i, k} : Finset (Fin 7)) → M.1 r j = 0 := by
    intro r j hr
    have hri : r ≠ i := fun h => hr (by rw [h]; exact Finset.mem_insert_self i {k})
    have hrk : r ≠ k := fun h => hr (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    change (My.1 + Mz.1) r j = 0
    simp only [Matrix.add_apply, hmyrow r j hri, hmzrow r j hrk, add_zero]
  have hrank : M.1.rank ≤ 2 :=
    rank_le_two_of_row_support (M := M.1) hrow Finset.card_le_two
  have hpi : π M = b := by
    change π (My + Mz) = b
    rw [map_add, hmy, hmz, hyz]
  exact hno M hrank hpi

/-- If a finite family of subspaces of `K^2` each has dimension at most one
and every pairwise sum has dimension at most one, then all of them lie in a
common line. -/
lemma exists_common_line {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Submodule K (Fin 2 → K))
    (h_le1 : ∀ i, Module.finrank K (X i) ≤ 1)
    (h_pair : ∀ i j, Module.finrank K (X i ⊔ X j : Submodule K (Fin 2 → K)) ≤ 1) :
    ∃ Q : Submodule K (Fin 2 → K), Module.finrank K Q ≤ 1 ∧
      (∀ i, X i ≤ Q) ∧ (Q = ⊥ ∨ ∃ i, Q = X i) := by
  classical
  by_cases hne : ∃ i, X i ≠ ⊥
  · rcases hne with ⟨i0, hi0⟩
    have hfr_pos : 0 < Module.finrank K (X i0) := by
      apply Nat.pos_of_ne_zero
      intro hzero
      exact hi0 ((Submodule.finrank_eq_zero).mp hzero)
    have hfr1 : Module.finrank K (X i0) = 1 :=
      le_antisymm (h_le1 i0) (Nat.succ_le_of_lt hfr_pos)
    refine ⟨X i0, le_trans (le_of_eq hfr1) (le_refl 1), ?_, Or.inr ⟨i0, rfl⟩⟩
    intro j
    let S : Submodule K (Fin 2 → K) := X i0 ⊔ X j
    have hSle : Module.finrank K S ≤ 1 := h_pair i0 j
    have hmono : Module.finrank K (X i0) ≤ Module.finrank K S :=
      Submodule.finrank_mono (le_sup_left : X i0 ≤ S)
    have hSge : 1 ≤ Module.finrank K S := by simpa [hfr1] using hmono
    have hSeq : Module.finrank K (X i0) = Module.finrank K S := by
      rw [hfr1]
      exact le_antisymm (by simpa [hfr1] using hmono) hSle
    have heq : X i0 = S :=
      Submodule.eq_of_le_of_finrank_eq (le_sup_left : X i0 ≤ S) hSeq
    rw [heq]
    exact le_sup_right
  · have hall : ∀ i, X i = ⊥ := by
      intro i
      by_contra hi
      exact hne ⟨i, hi⟩
    refine ⟨⊥, ?_, ?_, Or.inl rfl⟩
    · simp only [finrank_bot]
      norm_num
    · intro i
      rw [hall i]


/-! ## Linear functionals on `K²` -/

/-- The standard basis vectors of `K²`. -/
def std2 (i : Fin 2) : Fin 2 → K := Pi.single i (1 : K)

lemma fun2_eq_coord (x : Fin 2 → K) :
    x = x 0 • std2 0 + x 1 • std2 1 := by
  ext i
  fin_cases i <;> simp [std2]

lemma linform_apply (h : (Fin 2 → K) →ₗ[K] K) (x : Fin 2 → K) :
    h x = h (std2 0) * x 0 + h (std2 1) * x 1 := by
  conv_lhs => rw [fun2_eq_coord x]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

def proj0 : (Fin 2 → K) →ₗ[K] K := LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 0
def proj1 : (Fin 2 → K) →ₗ[K] K := LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1

@[simp] lemma proj0_apply (x : Fin 2 → K) : proj0 x = x 0 := rfl
@[simp] lemma proj1_apply (x : Fin 2 → K) : proj1 x = x 1 := rfl

/-- A border matrix unit specified by its two coordinates and a border proof. -/
noncomputable def EbAt (i j : Fin 7) (h : ¬ (i.val < 3 ∧ j.val < 3)) : VC K :=
  Eb ⟨(i, j), mem_ΩBord.mpr h⟩

@[simp] lemma EbAt_val (i j : Fin 7) (h : ¬ (i.val < 3 ∧ j.val < 3)) :
    (EbAt (K := K) i j h).1 = Matrix.single i j (1 : K) := rfl

lemma rank_case1 {a0 t : K} {i0 j0 : Fin 7}
    (hborder : ¬ (i0.val < 3 ∧ j0.val < 3)) (hi0 : i0.val < 2) :
    (a0 • EKa + t • EbAt (K := K) i0 j0 hborder).1.rank ≤ 2 := by
  apply rank_le_two_of_row_support (s := ({0, 1} : Finset (Fin 7)))
  · intro r c hr
    have hr0 : r ≠ 0 := fun h => hr (by rw [h]; exact Finset.mem_insert_self 0 {1})
    have hr1 : r ≠ 1 := fun h => hr (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    have hri0 : r ≠ i0 := by
      intro hri
      have hrlt : r.val < 2 := by rw [hri]; exact hi0
      have hcases : r.val = 0 ∨ r.val = 1 := by
        interval_cases r.val <;> simp
      rcases hcases with h0 | h1
      · exact hr0 (Fin.ext h0)
      · exact hr1 (Fin.ext h1)
    simp only [VC, Submodule.coe_add, Submodule.coe_smul, EKa, EbAt_val,
      Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    have h01 : ¬ ((0 : Fin 7) = r ∧ (1 : Fin 7) = c) := fun h => hr0 h.1.symm
    have h10 : ¬ ((1 : Fin 7) = r ∧ (0 : Fin 7) = c) := fun h => hr1 h.1.symm
    have hri : ¬ (i0 = r ∧ j0 = c) := fun h => hri0 h.1.symm
    simp only [h01, h10, hri, ite_false, mul_zero, add_zero, zero_add]
  · exact Finset.card_le_two

lemma rank_case3 {a0 t : K} {i0 j0 : Fin 7}
    (hborder : ¬ (i0.val < 3 ∧ j0.val < 3)) (hj0 : j0.val < 2) :
    (a0 • EKa + t • EbAt (K := K) i0 j0 hborder).1.rank ≤ 2 := by
  apply rank_le_two_of_col_support (s := ({0, 1} : Finset (Fin 7)))
  · intro r c hc
    have hc0 : c ≠ 0 := fun h => hc (by rw [h]; exact Finset.mem_insert_self 0 {1})
    have hc1 : c ≠ 1 := fun h => hc (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    have hcj0 : c ≠ j0 := by
      intro hcj
      have hclt : c.val < 2 := by rw [hcj]; exact hj0
      have hcases : c.val = 0 ∨ c.val = 1 := by
        interval_cases c.val <;> simp
      rcases hcases with h0 | h1
      · exact hc0 (Fin.ext h0)
      · exact hc1 (Fin.ext h1)
    simp only [VC, Submodule.coe_add, Submodule.coe_smul, EKa, EbAt_val,
      Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    have h01 : ¬ (0 = r ∧ 1 = c) := fun h => hc1 h.2.symm
    have h10 : ¬ (1 = r ∧ 0 = c) := fun h => hc0 h.2.symm
    have hri : ¬ (i0 = r ∧ j0 = c) := fun h => hcj0 h.2.symm
    simp only [h01, h10, hri, ite_false, mul_zero, add_zero, zero_add]
  · exact Finset.card_le_two

noncomputable def KCcase2 (a0 t : K) (j0 : Fin 7) (hj0 : 3 ≤ j0.val) : VC K :=
  a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (1 : K) • EKd +
    t • EbAt (K := K) 0 j0 (by intro h; linarith [h.2, hj0]) +
    (t / a0) • EbAt (K := K) 2 j0 (by intro h; linarith [h.2, hj0])

lemma rank_case2 {a0 t : K} {j0 : Fin 7} (ha0 : a0 ≠ 0) (hj0 : 3 ≤ j0.val) :
    (KCcase2 (K := K) a0 t j0 hj0).1.rank ≤ 2 := by
  classical
  let M : Mat7 K := (KCcase2 (K := K) a0 t j0 hj0).1
  have hMval : M =
      matTop a0 0 0 1 +
      t • Matrix.single 0 j0 (1 : K) +
      (t / a0) • Matrix.single 2 j0 (1 : K) := by
    change (((a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (1 : K) • EKd :
        VC K).1) +
      ((t • EbAt (K := K) 0 j0 (by intro h; linarith [h.2, hj0]) : VC K).1) +
      (((t / a0) • EbAt (K := K) 2 j0 (by intro h; linarith [h.2, hj0]) :
        VC K).1)) = _
    rw [top_combo_val]
    simp only [Submodule.coe_smul, EbAt_val]
  let v : Fin 7 → K := M.row 0
  let w : Fin 7 → K := M.row 1
  have hj0ne : j0 ≠ 0 ∧ j0 ≠ 1 ∧ j0 ≠ 2 := by
    constructor
    · intro h; rw [h] at hj0; norm_num at hj0
    constructor
    · intro h; rw [h] at hj0; norm_num at hj0
    · intro h; rw [h] at hj0; norm_num at hj0
  have hrow2 : M.row 2 = a0⁻¹ • v := by
    funext c
    have h1v : j0.val ≠ 1 := fun h => hj0ne.2.1 (Fin.ext h)
    change M 2 c = a0⁻¹ * M 0 c
    by_cases hc1 : c = 1
    · subst c
      rw [hMval]
      simp [matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        hj0ne.2.1, hj0ne.2.1.symm, h1v]
      field_simp [ha0]
    · by_cases hcj : c = j0
      · subst c
        rw [hMval]
        have h0 : j0.val ≠ 0 := by intro h; exact hj0ne.1 (Fin.ext h)
        have h2 : j0.val ≠ 2 := by intro h; exact hj0ne.2.2 (Fin.ext h)
        simp [matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.single_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          hc1, h0, h2, h1v, hj0ne.2.1, hj0ne.2.1.symm]
        field_simp [ha0]
      · rw [hMval]
        have hjc : j0 ≠ c := fun h => hcj h.symm
        have hc1v : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
        simp [matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.single_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          hc1, hc1v, hjc]
  have hrow_zero : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → i ≠ 2 → M.row i = 0 := by
    intro i hi0 hi1 hi2
    funext c
    change M i c = 0
    rw [hMval]
    have hi0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi1v : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
    have hi2v : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
    have h0i : (0 : Fin 7) ≠ i := fun h => hi0 h.symm
    have h2i : (2 : Fin 7) ≠ i := fun h => hi2 h.symm
    have h0i' : i ≠ 0 := hi0
    have h1i' : i ≠ 1 := hi1
    have h2i' : i ≠ 2 := hi2
    have hh0 : (0 : Fin 7) ≠ i := fun h => hi0 h.symm
    have hh1 : (1 : Fin 7) ≠ i := fun h => hi1 h.symm
    have hh2 : (2 : Fin 7) ≠ i := fun h => hi2 h.symm
    simp [matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      hi0v, hi1v, hi2v, h0i', h1i', h2i', hh0, hh1, hh2]
  have hrow_mem : ∀ i : Fin 7, M.row i ∈ Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      exact Submodule.subset_span (by left; rfl)
    · by_cases hi1 : i = 1
      · subst hi1
        exact Submodule.subset_span (by right; rfl)
      · by_cases hi2 : i = 2
        · subst hi2
          rw [hrow2]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl))
        · rw [hrow_zero i hi0 hi1 hi2]
          exact (Submodule.span K ({v, w} : Set (Fin 7 → K))).zero_mem
  exact rank_le_two_of_rows_span_le_two v w hrow_mem

noncomputable def KCcase4 (a0 t : K) (i0 : Fin 7) (hi0 : 3 ≤ i0.val) : VC K :=
  a0 • EKa + (0 : K) • EKb + (1 : K) • EKc + (0 : K) • EKd +
    (t * a0) • EbAt (K := K) i0 0 (by intro h; linarith [h.1, hi0]) +
    t • EbAt (K := K) i0 2 (by intro h; linarith [h.1, hi0])

lemma rank_case4 {a0 t : K} {i0 : Fin 7} (hi0 : 3 ≤ i0.val) :
    (KCcase4 (K := K) a0 t i0 hi0).1.rank ≤ 2 := by
  classical
  let M : Mat7 K := (KCcase4 (K := K) a0 t i0 hi0).1
  have hMval : M =
      matTop a0 0 1 0 +
      (t * a0) • Matrix.single i0 0 (1 : K) +
      t • Matrix.single i0 2 (1 : K) := by
    change (((a0 • EKa + (0 : K) • EKb + (1 : K) • EKc + (0 : K) • EKd :
        VC K).1) +
      (((t * a0) • EbAt (K := K) i0 0 (by intro h; linarith [h.1, hi0]) :
        VC K).1) +
      ((t • EbAt (K := K) i0 2 (by intro h; linarith [h.1, hi0]) :
        VC K).1)) = _
    rw [top_combo_val]
    simp only [Submodule.coe_smul, EbAt_val]
  let v : Fin 7 → K := M.row 0
  let w : Fin 7 → K := M.row 1
  have hi0ne : i0 ≠ 0 ∧ i0 ≠ 1 ∧ i0 ≠ 2 := by
    constructor
    · intro h; rw [h] at hi0; norm_num at hi0
    constructor
    · intro h; rw [h] at hi0; norm_num at hi0
    · intro h; rw [h] at hi0; norm_num at hi0
  have hi0v0 : i0.val ≠ 0 := fun h => hi0ne.1 (Fin.ext h)
  have hi0v1 : i0.val ≠ 1 := fun h => hi0ne.2.1 (Fin.ext h)
  have hi0v2 : i0.val ≠ 2 := fun h => hi0ne.2.2 (Fin.ext h)
  have hi0ne0 : (0 : Fin 7) ≠ i0 := fun h => hi0ne.1 h.symm
  have hi0ne1 : (1 : Fin 7) ≠ i0 := fun h => hi0ne.2.1 h.symm
  have hi0ne2 : (2 : Fin 7) ≠ i0 := fun h => hi0ne.2.2 h.symm
  have hi0v0' : (0 : ℕ) ≠ i0.val := fun h => hi0v0 h.symm
  have hi0v1' : (1 : ℕ) ≠ i0.val := fun h => hi0v1 h.symm
  have hi0v2' : (2 : ℕ) ≠ i0.val := fun h => hi0v2 h.symm
  have hrow_i0 : M.row i0 = t • w := by
    funext c
    change M i0 c = t * M 1 c
    fin_cases c <;>
      simp [hMval, matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, hi0ne.1, hi0ne.2.1, hi0ne.2.2,
        hi0ne0, hi0ne1, hi0ne2, hi0v0, hi0v1, hi0v2, hi0v0', hi0v1', hi0v2',
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hrow_zero : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → i ≠ i0 → M.row i = 0 := by
    intro i hi_0 hi_1 hi_i0
    have hi_i0' : i0 ≠ i := fun h => hi_i0 h.symm
    funext c
    change M i c = 0
    fin_cases i <;> fin_cases c <;>
      simp_all [hMval, matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, hi0ne.1, hi0ne.2.1, hi0ne.2.2,
        hi0ne0, hi0ne1, hi0ne2, hi0v0, hi0v1, hi0v2, hi0v0', hi0v1', hi0v2',
        hi_i0', Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hrow_mem : ∀ i : Fin 7, M.row i ∈ Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    intro i
    by_cases h_i0 : i = 0
    · subst h_i0
      exact Submodule.subset_span (by left; rfl)
    · by_cases h_i1 : i = 1
      · subst h_i1
        exact Submodule.subset_span (by right; rfl)
      · by_cases h_ii0 : i = i0
        · subst h_ii0
          rw [hrow_i0]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by right; rfl))
        · rw [hrow_zero i h_i0 h_i1 h_ii0]
          exact (Submodule.span K ({v, w} : Set (Fin 7 → K))).zero_mem
  exact rank_le_two_of_rows_span_le_two v w hrow_mem

noncomputable def KCcase5 (a0 t : K) (i0 j0 : Fin 7)
    (hi0 : 3 ≤ i0.val) (hj0 : 3 ≤ j0.val) : VC K :=
  a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
    t • EbAt (K := K) 0 j0 (by intro h; linarith [h.2, hj0]) +
    a0 • EbAt (K := K) i0 1 (by intro h; linarith [h.1, hi0]) +
    t • EbAt (K := K) i0 j0 (by intro h; linarith [h.1, hi0])

lemma rank_case5 {a0 t : K} {i0 j0 : Fin 7}
    (hi0 : 3 ≤ i0.val) (hj0 : 3 ≤ j0.val) :
    (KCcase5 (K := K) a0 t i0 j0 hi0 hj0).1.rank ≤ 2 := by
  classical
  let M : Mat7 K := (KCcase5 (K := K) a0 t i0 j0 hi0 hj0).1
  have hMval : M =
      matTop a0 0 0 0 +
      t • Matrix.single 0 j0 (1 : K) +
      a0 • Matrix.single i0 1 (1 : K) +
      t • Matrix.single i0 j0 (1 : K) := by
    change (((a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd :
        VC K).1) +
      ((t • EbAt (K := K) 0 j0 (by intro h; linarith [h.2, hj0]) :
        VC K).1) +
      ((a0 • EbAt (K := K) i0 1 (by intro h; linarith [h.1, hi0]) :
        VC K).1) +
      ((t • EbAt (K := K) i0 j0 (by intro h; linarith [h.1, hi0]) :
        VC K).1)) = _
    rw [top_combo_val]
    simp only [Submodule.coe_smul, EbAt_val, add_assoc]
  let v : Fin 7 → K := M.row 0
  let w : Fin 7 → K := M.row 1
  have hi0ne : i0 ≠ 0 ∧ i0 ≠ 1 ∧ i0 ≠ 2 := by
    constructor
    · intro h; rw [h] at hi0; norm_num at hi0
    constructor
    · intro h; rw [h] at hi0; norm_num at hi0
    · intro h; rw [h] at hi0; norm_num at hi0
  have hj0ne : j0 ≠ 0 ∧ j0 ≠ 1 ∧ j0 ≠ 2 := by
    constructor
    · intro h; rw [h] at hj0; norm_num at hj0
    constructor
    · intro h; rw [h] at hj0; norm_num at hj0
    · intro h; rw [h] at hj0; norm_num at hj0
  have hi0v0 : i0.val ≠ 0 := fun h => hi0ne.1 (Fin.ext h)
  have hi0v1 : i0.val ≠ 1 := fun h => hi0ne.2.1 (Fin.ext h)
  have hi0v2 : i0.val ≠ 2 := fun h => hi0ne.2.2 (Fin.ext h)
  have hj0v0 : j0.val ≠ 0 := fun h => hj0ne.1 (Fin.ext h)
  have hj0v1 : j0.val ≠ 1 := fun h => hj0ne.2.1 (Fin.ext h)
  have hj0v2 : j0.val ≠ 2 := fun h => hj0ne.2.2 (Fin.ext h)
  have hi0ne0 : (0 : Fin 7) ≠ i0 := fun h => hi0ne.1 h.symm
  have hi0ne1 : (1 : Fin 7) ≠ i0 := fun h => hi0ne.2.1 h.symm
  have hi0ne2 : (2 : Fin 7) ≠ i0 := fun h => hi0ne.2.2 h.symm
  have hi0v0' : (0 : ℕ) ≠ i0.val := fun h => hi0v0 h.symm
  have hi0v1' : (1 : ℕ) ≠ i0.val := fun h => hi0v1 h.symm
  have hi0v2' : (2 : ℕ) ≠ i0.val := fun h => hi0v2 h.symm
  have hj0ne0 : (0 : Fin 7) ≠ j0 := fun h => hj0ne.1 h.symm
  have hj0ne1 : (1 : Fin 7) ≠ j0 := fun h => hj0ne.2.1 h.symm
  have hj0ne2 : (2 : Fin 7) ≠ j0 := fun h => hj0ne.2.2 h.symm
  have hj0v0' : (0 : ℕ) ≠ j0.val := fun h => hj0v0 h.symm
  have hj0v1' : (1 : ℕ) ≠ j0.val := fun h => hj0v1 h.symm
  have hj0v2' : (2 : ℕ) ≠ j0.val := fun h => hj0v2 h.symm
  have hrow_i0 : M.row i0 = v := by
    funext c
    change M i0 c = M 0 c
    fin_cases c <;>
      simp [hMval, matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, hi0ne.1, hi0ne.2.1, hi0ne.2.2,
        hj0ne.1, hj0ne.2.1, hj0ne.2.2, hi0v0, hi0v1, hi0v2,
        hj0v0, hj0v1, hj0v2, hi0ne0, hi0ne1, hi0ne2, hj0ne0, hj0ne1,
        hj0ne2, hi0v0', hi0v1', hi0v2', hj0v0', hj0v1', hj0v2',
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hrow_zero : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → i ≠ i0 → M.row i = 0 := by
    intro i hi_0 hi_1 hi_i0
    have hi_i0' : i0 ≠ i := fun h => hi_i0 h.symm
    funext c
    change M i c = 0
    fin_cases i <;> fin_cases c <;>
      simp_all [hMval, matTop, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, hi0ne.1, hi0ne.2.1, hi0ne.2.2,
        hi0ne0, hi0ne1, hi0ne2, hi0v0, hi0v1, hi0v2, hi0v0', hi0v1', hi0v2',
        hi_i0', Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hrow_mem : ∀ i : Fin 7, M.row i ∈ Submodule.span K ({v, w} : Set (Fin 7 → K)) := by
    intro i
    by_cases h_i0 : i = 0
    · subst h_i0
      exact Submodule.subset_span (by left; rfl)
    · by_cases h_i1 : i = 1
      · subst h_i1
        exact Submodule.subset_span (by right; rfl)
      · by_cases h_ii0 : i = i0
        · subst h_ii0
          rw [hrow_i0]
          exact Submodule.subset_span (by left; rfl)
        · rw [hrow_zero i h_i0 h_i1 h_ii0]
          exact (Submodule.span K ({v, w} : Set (Fin 7 → K))).zero_mem
  exact rank_le_two_of_rows_span_le_two v w hrow_mem

lemma rank_case1_zeros {a0 t : K} {i0 j0 : Fin 7}
    (hborder : ¬ (i0.val < 3 ∧ j0.val < 3)) (hi0 : i0.val < 2) :
    (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
      t • EbAt (K := K) i0 j0 hborder).1.rank ≤ 2 := by
  have h := rank_case1 (K := K) (a0 := a0) (t := t) (i0 := i0) (j0 := j0)
    hborder hi0
  simpa [zero_smul, add_zero, add_assoc] using h

lemma rank_case3_zeros {a0 t : K} {i0 j0 : Fin 7}
    (hborder : ¬ (i0.val < 3 ∧ j0.val < 3)) (hj0 : j0.val < 2) :
    (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
      t • EbAt (K := K) i0 j0 hborder).1.rank ≤ 2 := by
  have h := rank_case3 (K := K) (a0 := a0) (t := t) (i0 := i0) (j0 := j0)
    hborder hj0
  simpa [zero_smul, add_zero, add_assoc] using h

/-- A border point packaged as an element of `ΩBord`. -/
noncomputable def bordPt (i j : Fin 7) (h : ¬ (i.val < 3 ∧ j.val < 3)) : ΩBord :=
  ⟨(i, j), mem_ΩBord.mpr h⟩

@[simp] lemma EbAt_eq_Eb (i j : Fin 7) (h : ¬ (i.val < 3 ∧ j.val < 3)) :
    EbAt (K := K) i j h = Eb (K := K) (bordPt i j h) := rfl

lemma bordPt_self (p : ΩBord) :
    bordPt (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 (mem_ΩBord.mp p.2) = p := by
  apply Subtype.ext
  rfl

/-- The value-claim used in the proof of `thm:typeC`: with top coefficient
`a0 ≠ 0` fixed, every value of `f ∘ π` is attained by a rank-at-most-two
matrix in `V_{K_C}`. -/
lemma KC_value_claim (π : VC K →ₗ[K] (Fin 2 → K))
    (f : (Fin 2 → K) →ₗ[K] K) (ell1 : VC K →ₗ[K] K)
    (a0 : K) (ha0 : a0 ≠ 0)
    (hell1_EKa : ell1 EKa = 1)
    (hell1_EKb : ell1 EKb = 0)
    (hell1_EKc : ell1 EKc = 0)
    (hell1_EKd : ell1 EKd = 0)
    (hell1_border : ∀ p : ΩBord, ell1 (Eb p) = 0)
    (hphi_border : ∃ p : ΩBord, f (vb π p) ≠ 0)
    (y : K) :
    ∃ M : VC K, M.1.rank ≤ 2 ∧ (f.comp π) M = y ∧ ell1 M = a0 := by
  classical
  let φ : VC K →ₗ[K] K := f.comp π
  have hφ_EKa : φ EKa = f (π EKa) := rfl
  have hφ_EKb : φ EKb = f (π EKb) := rfl
  have hφ_EKc : φ EKc = f (π EKc) := rfl
  have hφ_EKd : φ EKd = f (π EKd) := rfl
  have hφ_border : ∀ p : ΩBord, φ (Eb p) = f (vb π p) := fun p => rfl
  -- First case: a nonzero coefficient in a top row `< 2` or a column `< 2`.
  by_cases hS1 : ∃ p : ΩBord,
      (((p : Fin 7 × Fin 7).1.val < 2 ∨ (p : Fin 7 × Fin 7).2.val < 2) ∧
        f (vb π p) ≠ 0)
  · rcases hS1 with ⟨p, hpcat, hpne⟩
    let i0 := (p : Fin 7 × Fin 7).1
    let j0 := (p : Fin 7 × Fin 7).2
    let hborder : ¬ (i0.val < 3 ∧ j0.val < 3) := mem_ΩBord.mp p.2
    let t : K := (y - a0 * f (π EKa)) / f (vb π p)
    let M : VC K := a0 • EKa + (0 : K) • EKb + (0 : K) • EKc +
      (0 : K) • EKd + t • EbAt (K := K) i0 j0 hborder
    have hrank : M.1.rank ≤ 2 := by
      rcases hpcat with hrow | hcol
      · exact rank_case1_zeros (K := K) hborder hrow
      · exact rank_case3_zeros (K := K) hborder hcol
    have hp_eq : bordPt i0 j0 hborder = p := bordPt_self p
    have hphiM : φ M = y := by
      change φ (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
        t • EbAt (K := K) i0 j0 hborder) = y
      rw [EbAt_eq_Eb]
      have h1 : φ (t • Eb (bordPt i0 j0 hborder)) = t * f (vb π p) := by
        rw [map_smul, hφ_border]
        rw [hp_eq]
        simp only [smul_eq_mul]
      have h0 : φ (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd) =
          a0 * f (π EKa) := by
        simp only [map_add, map_smul, hφ_EKa, hφ_EKb, hφ_EKc, hφ_EKd,
          smul_eq_mul, zero_mul, mul_zero, add_zero]
      rw [map_add, h0, h1]
      simp only [t]
      field_simp [hpne]
      ring
    have hellM : ell1 M = a0 := by
      change ell1 (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc +
        (0 : K) • EKd + t • EbAt (K := K) i0 j0 hborder) = a0
      rw [EbAt_eq_Eb]
      have h1 : ell1 (t • Eb (bordPt i0 j0 hborder)) = 0 := by
        rw [map_smul, hell1_border, smul_zero]
      have h0 : ell1 (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc +
          (0 : K) • EKd) = a0 := by
        simp only [map_add, map_smul, hell1_EKa, hell1_EKb, hell1_EKc, hell1_EKd,
          smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [map_add, h0, h1, add_zero]
    exact ⟨M, hrank, hphiM, hellM⟩
  · push Not at hS1
    -- Case 2: a nonzero coefficient in two external coordinates.
    by_cases hD : ∃ p : ΩBord,
        (3 ≤ (p : Fin 7 × Fin 7).1.val ∧ 3 ≤ (p : Fin 7 × Fin 7).2.val ∧
          f (vb π p) ≠ 0)
    · rcases hD with ⟨p, hipos, hjpos, hpne⟩
      let i0 := (p : Fin 7 × Fin 7).1
      let j0 := (p : Fin 7 × Fin 7).2
      have hi0 : 3 ≤ i0.val := hipos
      have hj0 : 3 ≤ j0.val := hjpos
      have hp0_border : ¬ ((0 : Fin 7).val < 3 ∧ j0.val < 3) := by
        intro h; linarith [h.2, hj0]
      have hi1_border : ¬ (i0.val < 3 ∧ (1 : Fin 7).val < 3) := by
        intro h; linarith [h.1, hi0]
      have hp_border : ¬ (i0.val < 3 ∧ j0.val < 3) := by
        intro h; linarith [h.1, hi0]
      let t : K := (y - a0 * f (π EKa)) / f (vb π p)
      let M : VC K := KCcase5 (K := K) a0 t i0 j0 hi0 hj0
      have hrank : M.1.rank ≤ 2 := rank_case5 (K := K) hi0 hj0
      have hzero1 : f (vb π (bordPt 0 j0 hp0_border)) = 0 := by
        apply hS1 (bordPt 0 j0 hp0_border)
        exact Or.inl (by norm_num [bordPt])
      have hzero2 : f (vb π (bordPt i0 1 hi1_border)) = 0 := by
        apply hS1 (bordPt i0 1 hi1_border)
        exact Or.inr (by norm_num [bordPt])
      have hp_eq : bordPt i0 j0 hp_border = p := bordPt_self p
      have hphiM : φ M = y := by
        change φ (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
          t • EbAt (K := K) 0 j0 hp0_border +
          a0 • EbAt (K := K) i0 1 hi1_border +
          t • EbAt (K := K) i0 j0 hp_border) = y
        rw [EbAt_eq_Eb, EbAt_eq_Eb, EbAt_eq_Eb]
        simp only [map_add, map_smul, hφ_EKa, hφ_EKb, hφ_EKc, hφ_EKd,
          hφ_border, smul_eq_mul, mul_zero, add_zero]
        rw [hzero1, hzero2, hp_eq]
        simp only [mul_zero, add_zero]
        simp only [t]
        field_simp [hpne]
        ring
      have hellM : ell1 M = a0 := by
        change ell1 (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (0 : K) • EKd +
          t • EbAt (K := K) 0 j0 hp0_border +
          a0 • EbAt (K := K) i0 1 hi1_border +
          t • EbAt (K := K) i0 j0 hp_border) = a0
        rw [EbAt_eq_Eb, EbAt_eq_Eb, EbAt_eq_Eb]
        simp only [map_add, map_smul, hell1_EKa, hell1_EKb, hell1_EKc, hell1_EKd,
          hell1_border, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact ⟨M, hrank, hphiM, hellM⟩
    · push Not at hD
      -- Case 3: a nonzero coefficient with row `2` and an external column.
      by_cases hRow2 : ∃ p : ΩBord,
          ((p : Fin 7 × Fin 7).1.val = 2 ∧ 3 ≤ (p : Fin 7 × Fin 7).2.val ∧
            f (vb π p) ≠ 0)
      · rcases hRow2 with ⟨p, hi2, hj3, hpne⟩
        let j0 := (p : Fin 7 × Fin 7).2
        have hj0 : 3 ≤ j0.val := hj3
        have hp0_border : ¬ ((0 : Fin 7).val < 3 ∧ j0.val < 3) := by
          intro h; linarith [h.2, hj0]
        have hp2_border : ¬ ((2 : Fin 7).val < 3 ∧ j0.val < 3) := by
          intro h; linarith [h.2, hj0]
        let t : K := (y - (a0 * f (π EKa) + f (π EKd))) * a0 / f (vb π p)
        let M : VC K := KCcase2 (K := K) a0 t j0 hj0
        have hrank : M.1.rank ≤ 2 := rank_case2 (K := K) ha0 hj0
        have hzero1 : f (vb π (bordPt 0 j0 hp0_border)) = 0 := by
          apply hS1 (bordPt 0 j0 hp0_border)
          exact Or.inl (by norm_num [bordPt])
        have hp_eq : bordPt 2 j0 hp2_border = p := by
          apply Subtype.ext
          exact Prod.ext (by simp only [bordPt]; exact Fin.ext hi2.symm) rfl
        have hphiM : φ M = y := by
          change φ (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (1 : K) • EKd +
            t • EbAt (K := K) 0 j0 hp0_border +
            (t / a0) • EbAt (K := K) 2 j0 hp2_border) = y
          rw [EbAt_eq_Eb, EbAt_eq_Eb]
          simp only [map_add, map_smul, hφ_EKa, hφ_EKb, hφ_EKc, hφ_EKd,
            hφ_border, smul_eq_mul, mul_zero, mul_one, add_zero]
          rw [hzero1, hp_eq]
          simp only [mul_zero, add_zero]
          simp only [t]
          field_simp [hpne, ha0]
          ring
        have hellM : ell1 M = a0 := by
          change ell1 (a0 • EKa + (0 : K) • EKb + (0 : K) • EKc + (1 : K) • EKd +
            t • EbAt (K := K) 0 j0 hp0_border +
            (t / a0) • EbAt (K := K) 2 j0 hp2_border) = a0
          rw [EbAt_eq_Eb, EbAt_eq_Eb]
          simp only [map_add, map_smul, hell1_EKa, hell1_EKb, hell1_EKc, hell1_EKd,
            hell1_border, smul_eq_mul, mul_one, mul_zero, add_zero]
        exact ⟨M, hrank, hphiM, hellM⟩
      · push Not at hRow2
        -- Case 4: the remaining nonzero coefficient lies in column `2` and
        -- an external row.
        have hRem : ∃ p : ΩBord,
            (3 ≤ (p : Fin 7 × Fin 7).1.val ∧ (p : Fin 7 × Fin 7).2.val = 2 ∧
              f (vb π p) ≠ 0) := by
          rcases hphi_border with ⟨p, hpne⟩
          have hb := mem_ΩBord.mp p.2
          have hrow_ge2 : 2 ≤ (p : Fin 7 × Fin 7).1.val := by
            by_contra h
            push Not at h
            exact hpne (hS1 p (Or.inl h))
          have hcol_ge2 : 2 ≤ (p : Fin 7 × Fin 7).2.val := by
            by_contra h
            push Not at h
            exact hpne (hS1 p (Or.inr h))
          have hrow_ne2 : (p : Fin 7 × Fin 7).1.val ≠ 2 := by
            intro hrow2
            apply hpne
            apply hRow2 p hrow2
            by_contra hlt
            exact hb ⟨by rw [hrow2]; norm_num, Nat.lt_of_not_ge hlt⟩
          have hrow_ge3 : 3 ≤ (p : Fin 7 × Fin 7).1.val := by
            have hnotlt : ¬ (p : Fin 7 × Fin 7).1.val < 3 := by
              intro hlt
              have hle2 : (p : Fin 7 × Fin 7).1.val ≤ 2 := Nat.lt_succ_iff.mp hlt
              exact hrow_ne2 (le_antisymm hle2 hrow_ge2)
            exact Nat.le_of_not_gt hnotlt
          have hcol_le2 : (p : Fin 7 × Fin 7).2.val ≤ 2 := by
            by_contra h
            push Not at h
            exact hpne (hD p hrow_ge3 (Nat.succ_le_of_lt h))
          have hcol_eq2 : (p : Fin 7 × Fin 7).2.val = 2 :=
            le_antisymm hcol_le2 hcol_ge2
          exact ⟨p, hrow_ge3, hcol_eq2, hpne⟩
        rcases hRem with ⟨p, hi3, hj2, hpne⟩
        let i0 := (p : Fin 7 × Fin 7).1
        have hi0 : 3 ≤ i0.val := hi3
        have hi0_border0 : ¬ (i0.val < 3 ∧ (0 : Fin 7).val < 3) := by
          intro h; linarith [h.1, hi0]
        have hi0_border2 : ¬ (i0.val < 3 ∧ (2 : Fin 7).val < 3) := by
          intro h; linarith [h.1, hi0]
        let t : K := (y - (a0 * f (π EKa) + f (π EKc))) / f (vb π p)
        let M : VC K := KCcase4 (K := K) a0 t i0 hi0
        have hrank : M.1.rank ≤ 2 := rank_case4 (K := K) hi0
        have hzero1 : f (vb π (bordPt i0 0 hi0_border0)) = 0 := by
          apply hS1 (bordPt i0 0 hi0_border0)
          exact Or.inr (by norm_num [bordPt])
        have hp_eq : bordPt i0 2 hi0_border2 = p := by
          apply Subtype.ext
          exact Prod.ext rfl (by simp only [bordPt]; exact Fin.ext hj2.symm)
        have hphiM : φ M = y := by
          change φ (a0 • EKa + (0 : K) • EKb + (1 : K) • EKc + (0 : K) • EKd +
            (t * a0) • EbAt (K := K) i0 0 hi0_border0 +
            t • EbAt (K := K) i0 2 hi0_border2) = y
          rw [EbAt_eq_Eb, EbAt_eq_Eb]
          simp only [map_add, map_smul, hφ_EKa, hφ_EKb, hφ_EKc, hφ_EKd,
            hφ_border, smul_eq_mul, mul_zero, mul_one, add_zero]
          rw [hzero1, hp_eq]
          simp only [mul_zero, add_zero]
          simp only [t]
          field_simp [hpne]
          ring
        have hellM : ell1 M = a0 := by
          change ell1 (a0 • EKa + (0 : K) • EKb + (1 : K) • EKc + (0 : K) • EKd +
            (t * a0) • EbAt (K := K) i0 0 hi0_border0 +
            t • EbAt (K := K) i0 2 hi0_border2) = a0
          rw [EbAt_eq_Eb, EbAt_eq_Eb]
          simp only [map_add, map_smul, hell1_EKa, hell1_EKb, hell1_EKc, hell1_EKd,
            hell1_border, smul_eq_mul, mul_one, mul_zero, add_zero]
        exact ⟨M, hrank, hphiM, hellM⟩

/-! ## The codimension-two exclusion for `K_C` -/

theorem KC_codim2 (π : VC K →ₗ[K] (Fin 2 → K))
    (hπ : Function.Surjective π) (b : Fin 2 → K) :
    ∃ M : VC K, M.1.rank ≤ 2 ∧ π M = b := by
  classical
  by_contra hnoex
  have hno : ∀ M : VC K, M.1.rank ≤ 2 → π M ≠ b := by
    intro M hr hpi
    exact hnoex ⟨M, hr, hpi⟩
  have hb0 : b ≠ 0 := by
    intro hb
    apply hnoex
    refine ⟨0, ?_, ?_⟩
    · change (0 : Mat7 K).rank ≤ 2
      simp only [Matrix.rank_zero]
      norm_num
    · rw [hb]
      exact map_zero π
  have h_le1 : ∀ i : Fin 7, Module.finrank K (rowBorderSpan π i) ≤ 1 :=
    fun i => finrank_le_one_of_not_mem_K2 (b_not_mem_rowBorderSpan π b hno i)
  have h_pair : ∀ i j : Fin 7,
      Module.finrank K (rowBorderSpan π i ⊔ rowBorderSpan π j :
        Submodule K (Fin 2 → K)) ≤ 1 :=
    fun i j => finrank_le_one_of_not_mem_K2
      (b_not_mem_rowBorderSpan_sup π b hno i j)
  obtain ⟨Q, hQle, hQall, hQcases⟩ := exists_common_line (rowBorderSpan π) h_le1 h_pair
  have hQdim : Q ≠ ⊥ → Module.finrank K Q = 1 := by
    intro hQne
    have hpos : 0 < Module.finrank K Q := by
      apply Nat.pos_of_ne_zero
      intro hzero
      exact hQne ((Submodule.finrank_eq_zero).mp hzero)
    exact le_antisymm hQle (Nat.succ_le_of_lt hpos)
  have hQspan_border : Q ≠ ⊥ → ∃ p0 : ΩBord, vb π p0 ≠ 0 ∧ Q = K ∙ vb π p0 := by
    intro hQne
    rcases hQcases with hbot | ⟨i0, hQi0⟩
    · exact absurd hbot hQne
    have hspan_ne : rowBorderSpan π i0 ≠ ⊥ := by
      rw [← hQi0]
      exact hQne
    have hgen : ∃ p : ΩBord, (p : Fin 7 × Fin 7).1 = i0 ∧ vb π p ≠ 0 := by
      by_contra h
      push Not at h
      apply hspan_ne
      rw [rowBorderSpan]
      apply Submodule.span_eq_bot.mpr
      rintro x ⟨p, hprow, rfl⟩
      exact h p hprow
    rcases hgen with ⟨p0, hprow, hvp0⟩
    have hle : K ∙ vb π p0 ≤ Q := by
      rw [hQi0]
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hmem := vb_mem_rowBorderSpan π p0
      simpa [hprow] using hmem
    have hspan_dim : Module.finrank K (K ∙ vb π p0) = 1 :=
      finrank_span_singleton hvp0
    have hQd := hQdim hQne
    have heq : K ∙ vb π p0 = Q :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hspan_dim, hQd])
    exact ⟨p0, hvp0, heq.symm⟩
  -- If `Q = 0`, the border coordinates vanish on `π` and the top block alone
  -- contradicts the hypothesis.
  have hQzero_contra : Q = ⊥ → False := by
    intro hQzero
    have hvanish : ∀ p : ΩBord, π (Eb p) = 0 := by
      intro p
      have hmem : vb π p ∈ Q := hQall (p : Fin 7 × Fin 7).1 (vb_mem_rowBorderSpan π p)
      rw [hQzero] at hmem
      exact (Submodule.mem_bot (R := K)).mp hmem
    rcases hπ b with ⟨M, hMpi⟩
    let Mtop : VC K :=
      M.1 0 1 • EKa + M.1 1 1 • EKb + M.1 1 2 • EKc + M.1 2 1 • EKd
    have hpi_sum : π (∑ p : ΩBord,
        M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) = 0 := by
      simp only [map_sum, map_smul]
      apply Finset.sum_eq_zero
      intro p _
      rw [hvanish p, smul_zero]
    have hpi_eq : π M = π Mtop := by
      have hdecomp := eq_sum_KC (K := K) M
      calc
        π M = π (Mtop + ∑ p : ΩBord,
            M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) := by
          apply congrArg π
          simpa [Mtop] using hdecomp
        _ = π Mtop + π (∑ p : ΩBord,
            M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) := by
          rw [map_add]
        _ = π Mtop := by rw [hpi_sum, add_zero]
    have hMtop_rank : Mtop.1.rank ≤ 2 := by
      have hval : Mtop.1 = matTop (M.1 0 1) (M.1 1 1) (M.1 1 2) (M.1 2 1) :=
        top_combo_val _ _ _ _
      rw [hval]
      exact rank_matTop_le_two _ _ _ _
    exact hno Mtop hMtop_rank (by rw [← hpi_eq, hMpi])
  have hQne : Q ≠ ⊥ := by
    intro h; exact hQzero_contra h
  rcases hQspan_border hQne with ⟨p0, hvp0, hQ_eq_span⟩
  -- Construct `g` with kernel `Q`.
  have hqfin : Module.finrank K ((Fin 2 → K) ⧸ Q) = 1 := by
    rw [Submodule.finrank_quotient, finrank_K2, hQdim hQne]
  let e : ((Fin 2 → K) ⧸ Q) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hqfin, Module.finrank_self])
  let g : (Fin 2 → K) →ₗ[K] K := e.toLinearMap.comp Q.mkQ
  have hg_surj : Function.Surjective g :=
    e.surjective.comp (Submodule.mkQ_surjective Q)
  have hker_g : LinearMap.ker g = Q := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hgx
      have hzero : e (Q.mkQ x) = 0 := hgx
      have hq0 : Q.mkQ x = 0 := e.map_eq_zero_iff.mp hzero
      exact (Submodule.Quotient.mk_eq_zero Q).mp hq0
    · intro hx
      change e (Q.mkQ x) = 0
      rw [show Q.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr hx, map_zero]
  let ell : VC K →ₗ[K] K := g.comp π
  have hell_border : ∀ p : ΩBord, ell (Eb p) = 0 := by
    intro p
    change g (π (Eb p)) = 0
    have hmem : vb π p ∈ Q := hQall (p : Fin 7 × Fin 7).1 (vb_mem_rowBorderSpan π p)
    rw [← hker_g] at hmem
    exact LinearMap.mem_ker.mp hmem
  have hell_top : ∀ (a b1 c d : K),
      ell (a • EKa + b1 • EKb + c • EKc + d • EKd) =
        a * ell EKa + b1 * ell EKb + c * ell EKc + d * ell EKd := by
    intro a b1 c d
    simp only [map_add, map_smul, smul_eq_mul]
  let β : K := g b
  -- No tuple on the rank-one locus `a = 0`, `c d = 0` maps to `β`.
  have hno_tuple : ∀ (a b1 c d : K), a = 0 → (c = 0 ∨ d = 0) →
      ell (a • EKa + b1 • EKb + c • EKc + d • EKd) ≠ β := by
    intro a b1 c d ha hcd heq
    let Atop : VC K := a • EKa + b1 • EKb + c • EKc + d • EKd
    have hrankA : Atop.1.rank ≤ 1 := by
      have hval : Atop.1 = matTop a b1 c d := top_combo_val a b1 c d
      rw [hval]
      exact rank_matTop_le_one ha hcd
    have hpi_minus : π Atop - b ∈ Q := by
      have h0 : g (π Atop - b) = 0 := by
        rw [map_sub]
        change ell Atop - β = 0
        rw [show ell Atop = β from heq, sub_self]
      have hmem := LinearMap.mem_ker.mpr h0
      rw [hker_g] at hmem
      exact hmem
    rw [hQ_eq_span] at hpi_minus
    rcases (Submodule.mem_span_singleton).mp hpi_minus with ⟨t0, ht0⟩
    let t : K := -t0
    let E : VC K := Eb p0
    let M : VC K := Atop + t • E
    have hErank : (t • E).1.rank ≤ 1 := by
      have hrow : ∀ r j : Fin 7, r ≠ (p0 : Fin 7 × Fin 7).1 →
          (t • E).1 r j = 0 := by
        intro r j hr
        change (t • Matrix.single (p0 : Fin 7 × Fin 7).1 (p0 : Fin 7 × Fin 7).2
          (1 : K)) r j = 0
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        have hne : ¬ ((p0 : Fin 7 × Fin 7).1 = r ∧ (p0 : Fin 7 × Fin 7).2 = j) := by
          intro h
          exact hr h.1.symm
        simp only [hne, ite_false, mul_zero]
      exact rank_le_one_of_row_support hrow
    have hMrank : M.1.rank ≤ 2 := by
      change (Atop.1 + (t • E).1).rank ≤ 2
      calc
        (Atop.1 + (t • E).1).rank ≤ Atop.1.rank + (t • E).1.rank :=
          matrix_rank_add_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hrankA hErank
        _ = 2 := by norm_num
    have hpiM : π M = b := by
      have hpiE : π (t • E) = t • vb π p0 := by
        simp only [E, vb, map_smul]
      have ht0' : t • vb π p0 = b - π Atop := by
        have ht : t = -t0 := rfl
        rw [ht, neg_smul, ht0]
        abel
      change π (Atop + t • E) = b
      rw [map_add, hpiE, ht0']
      abel
    exact hno M hMrank hpiM
  have hno_tuple' : ∀ (a b1 c d : K), a = 0 → (c = 0 ∨ d = 0) →
      a * ell EKa + b1 * ell EKb + c * ell EKc + d * ell EKd ≠ β := by
    intro a b1 c d ha hcd hsum
    apply hno_tuple a b1 c d ha hcd
    rw [hell_top]
    exact hsum
  have hlb : ell EKb = 0 := by
    by_contra hne
    have hsum : (0 : K) * ell EKa + (β / ell EKb) * ell EKb +
        0 * ell EKc + 0 * ell EKd = β := by
      field_simp [hne]
      ring
    exact hno_tuple' 0 (β / ell EKb) 0 0 rfl (Or.inl rfl) hsum
  have hlc : ell EKc = 0 := by
    by_contra hne
    have hsum : (0 : K) * ell EKa + 0 * ell EKb +
        (β / ell EKc) * ell EKc + 0 * ell EKd = β := by
      field_simp [hne]
      ring
    exact hno_tuple' 0 0 (β / ell EKc) 0 rfl (Or.inr rfl) hsum
  have hld : ell EKd = 0 := by
    by_contra hne
    have hsum : (0 : K) * ell EKa + 0 * ell EKb +
        0 * ell EKc + (β / ell EKd) * ell EKd = β := by
      field_simp [hne]
      ring
    exact hno_tuple' 0 0 0 (β / ell EKd) rfl (Or.inl rfl) hsum
  have hβne : β ≠ 0 := by
    intro hβ0
    have hsum : (0 : K) * ell EKa + 0 * ell EKb +
        0 * ell EKc + 0 * ell EKd = β := by
      rw [hβ0]; ring
    exact hno_tuple' 0 0 0 0 rfl (Or.inl rfl) hsum
  have hell_ne : ell ≠ 0 := by
    intro hell0
    rcases hg_surj 1 with ⟨x, hx⟩
    rcases hπ x with ⟨M, hM⟩
    have h1 : ell M = 1 := by
      change g (π M) = 1
      rw [hM]
      exact hx
    rw [hell0] at h1
    exact (show (0 : K) ≠ 1 by norm_num) h1
  have hla_ne : ell EKa ≠ 0 := by
    intro hla0
    apply hell_ne
    apply LinearMap.ext
    intro M
    have hdecomp := eq_sum_KC (K := K) M
    have hborderzero : ell (∑ p : ΩBord,
        M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro p _
      rw [map_smul, hell_border p, smul_zero]
    have htopzero : ell (M.1 0 1 • EKa + M.1 1 1 • EKb +
        M.1 1 2 • EKc + M.1 2 1 • EKd) = 0 := by
      rw [hell_top, hla0, hlb, hlc, hld]
      simp only [mul_zero, add_zero]
    calc
      ell M = ell ((M.1 0 1 • EKa + M.1 1 1 • EKb +
            M.1 1 2 • EKc + M.1 2 1 • EKd) +
          ∑ p : ΩBord, M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) := by
        apply congrArg ell
        exact hdecomp
      _ = ell (M.1 0 1 • EKa + M.1 1 1 • EKb +
            M.1 1 2 • EKc + M.1 2 1 • EKd) +
          ell (∑ p : ΩBord, M.1 (p : Fin 7 × Fin 7).1 (p : Fin 7 × Fin 7).2 • Eb p) := by
        rw [map_add]
      _ = 0 := by rw [htopzero, hborderzero, add_zero]
  -- Normalize `g` so that `ell EKa = 1`.
  let g1 : (Fin 2 → K) →ₗ[K] K := (ell EKa)⁻¹ • g
  have hg1_apply : ∀ x, g1 x = (ell EKa)⁻¹ * g x := by
    intro x
    simp only [g1, LinearMap.smul_apply, smul_eq_mul]
  have hker_g1 : LinearMap.ker g1 = Q := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      have h0 : g x = 0 := by
        have hx' : (ell EKa)⁻¹ * g x = 0 := hx
        exact (mul_eq_zero.mp hx').resolve_left (inv_ne_zero hla_ne)
      rw [← hker_g]
      exact h0
    · intro hx
      have hxg : x ∈ LinearMap.ker g := by
        rw [hker_g]
        exact hx
      have hgx : g x = 0 := LinearMap.mem_ker.mp hxg
      rw [hg1_apply, hgx, mul_zero]
  let ell1 : VC K →ₗ[K] K := g1.comp π
  have hell1_EKa : ell1 EKa = 1 := by
    change g1 (π EKa) = 1
    change (ell EKa)⁻¹ * g (π EKa) = 1
    change (ell EKa)⁻¹ * ell EKa = 1
    exact inv_mul_cancel₀ hla_ne
  have hell1_EKb : ell1 EKb = 0 := by
    change g1 (π EKb) = 0
    change (ell EKa)⁻¹ * g (π EKb) = 0
    change (ell EKa)⁻¹ * ell EKb = 0
    rw [hlb, mul_zero]
  have hell1_EKc : ell1 EKc = 0 := by
    change g1 (π EKc) = 0
    change (ell EKa)⁻¹ * g (π EKc) = 0
    change (ell EKa)⁻¹ * ell EKc = 0
    rw [hlc, mul_zero]
  have hell1_EKd : ell1 EKd = 0 := by
    change g1 (π EKd) = 0
    change (ell EKa)⁻¹ * g (π EKd) = 0
    change (ell EKa)⁻¹ * ell EKd = 0
    rw [hld, mul_zero]
  have hell1_border : ∀ p : ΩBord, ell1 (Eb p) = 0 := by
    intro p
    change g1 (π (Eb p)) = 0
    change (ell EKa)⁻¹ * g (π (Eb p)) = 0
    change (ell EKa)⁻¹ * ell (Eb p) = 0
    rw [hell_border p, mul_zero]
  let a0 : K := g1 b
  have ha0 : a0 ≠ 0 := by
    change g1 b ≠ 0
    change (ell EKa)⁻¹ * g b ≠ 0
    exact mul_ne_zero (inv_ne_zero hla_ne) hβne
  -- Choose a second functional `f` with `f` nonzero on `ker g1 = Q`.
  let α0 := g1 (std2 0)
  let β0 := g1 (std2 1)
  have hg1_coord : ∀ x, g1 x = α0 * x 0 + β0 * x 1 :=
    fun x => linform_apply g1 x
  have hg1_nonzero : α0 ≠ 0 ∨ β0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hzero : g1 = 0 := by
      apply LinearMap.ext
      intro x
      have hx' : g1 x = 0 := by
        rw [hg1_coord x, hboth.1, hboth.2]
        ring
      simpa using hx' 
    have : g1 b = 0 := by rw [hzero]; rfl
    exact ha0 this
  let f : (Fin 2 → K) →ₗ[K] K := if β0 ≠ 0 then proj0 else proj1
  have hf_apply : ∀ x, f x = if β0 ≠ 0 then x 0 else x 1 := by
    intro x
    by_cases hβ : β0 ≠ 0
    · rw [show f = proj0 from if_pos hβ, if_pos hβ]
      rfl
    · rw [show f = proj1 from if_neg hβ, if_neg hβ]
      rfl
  have hf_on_ker : ∀ x : Fin 2 → K, x ≠ 0 → g1 x = 0 → f x ≠ 0 := by
    intro x hx hgx
    by_cases hβ : β0 ≠ 0
    · rw [hf_apply, if_pos hβ]
      intro hx0
      apply hx
      have hgx' : α0 * x 0 + β0 * x 1 = 0 := by
        rw [← hg1_coord x]
        exact hgx
      rw [hx0, mul_zero, zero_add] at hgx'
      ext i
      fin_cases i
      · exact hx0
      · exact (mul_eq_zero.mp hgx').resolve_left hβ
    · have hβ0 : β0 = 0 := by simpa using hβ
      have hα0 : α0 ≠ 0 := by
        rcases hg1_nonzero with h | h
        · exact h
        · exact absurd hβ0 h
      rw [hf_apply, if_neg hβ]
      intro hx1
      apply hx
      have hgx' : α0 * x 0 + β0 * x 1 = 0 := by
        rw [← hg1_coord x]
        exact hgx
      rw [hβ0, zero_mul, add_zero] at hgx'
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hgx').resolve_left hα0
      · exact hx1
  have hf_ker_bot : ∀ x : Fin 2 → K, g1 x = 0 → f x = 0 → x = 0 := by
    intro x hgx hfx
    by_contra hx
    exact hf_on_ker x hx hgx hfx
  have hfg_det : ∀ x y : Fin 2 → K, g1 x = g1 y → f x = f y → x = y := by
    intro x y hgx hfx
    have hzero := hf_ker_bot (x - y)
      (by rw [map_sub, hgx, sub_self])
      (by rw [map_sub, hfx, sub_self])
    exact sub_eq_zero.mp hzero
  have hphi_border_nonzero : ∃ p : ΩBord, f (vb π p) ≠ 0 := by
    refine ⟨p0, ?_⟩
    have hmemQ : vb π p0 ∈ Q := by
      rw [hQ_eq_span]
      exact (Submodule.mem_span_singleton).mpr ⟨1, one_smul _ _⟩
    have hmem : vb π p0 ∈ LinearMap.ker g1 := by
      rw [hker_g1]
      exact hmemQ
    exact hf_on_ker (vb π p0) hvp0 hmem
  obtain ⟨M, hMrank, hMphi, hMell⟩ :=
    KC_value_claim π f ell1 a0 ha0 hell1_EKa hell1_EKb hell1_EKc hell1_EKd
      hell1_border hphi_border_nonzero (f b)
  have hg1_piM : g1 (π M) = g1 b := by
    change ell1 M = a0
    exact hMell
  have hf_piM : f (π M) = f b := hMphi
  have hpi_eq : π M = b := hfg_det (π M) b hg1_piM hf_piM
  exact hnoex ⟨M, hMrank, hpi_eq⟩


lemma finrank_VC : Module.finrank K (VC K) = 44 := by
  change Module.finrank K (VK (KC (K := K))) = 44
  rw [finrank_VK, finrank_KC]

lemma finrank_comap_subtype_VC (W : Submodule K (Mat7 K)) (hW : W ≤ VC K) :
    Module.finrank K (W.comap (Submodule.subtype (VC K))) =
      Module.finrank K W := by
  let e : W ≃ₗ[K] W.comap (Submodule.subtype (VC K)) :=
    { toFun := fun w => ⟨⟨w.1, hW w.2⟩, w.2⟩
      invFun := fun x => ⟨x.1.1, Submodule.mem_comap.mp x.2⟩
      map_add' := by intro a b; ext; rfl
      map_smul' := by intro c a; ext; rfl
      left_inv := by intro w; ext; rfl
      right_inv := by intro x; ext; rfl }
  exact e.finrank_eq.symm

/-- `mA (K_C) ≤ 41`: any rank-avoiding affine subspace has dimension at most 41. -/
theorem upper_KC : mA (KC (K := K)) ≤ 41 := by
  apply mA_le_of_forall
  intro v W hAW
  rcases hAW with ⟨hW, hv, hrank⟩
  by_contra hgt
  have h42 : 42 ≤ Module.finrank K W :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  let WV : Submodule K (VC K) := W.comap (Submodule.subtype (VC K))
  have hWVfin : Module.finrank K WV = Module.finrank K W :=
    finrank_comap_subtype_VC W hW
  have h42' : 42 ≤ Module.finrank K WV := by rw [hWVfin]; exact h42
  obtain ⟨W0, hW0le, hW0fin⟩ :=
    exists_submodule_finrank_eq_of_le WV 42 h42' 
  have hVCfin : Module.finrank K (VC K) = 44 := finrank_VC
  have hqfin : Module.finrank K (VC K ⧸ W0) = 2 := by
    rw [Submodule.finrank_quotient, hVCfin, hW0fin]
  let e : (VC K ⧸ W0) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hqfin, finrank_K2])
  let π : VC K →ₗ[K] (Fin 2 → K) := e.toLinearMap.comp W0.mkQ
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
  let vV : VC K := ⟨v, hv⟩
  rcases KC_codim2 π hπ (π vV) with ⟨M, hMrank, hMpi⟩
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

/-- Theorem `thm:typeC`: the exact value `m(K_C) = 41`. -/
theorem thm_typeC : mA (KC (K := K)) = 41 := by
  apply le_antisymm (upper_KC (K := K))
  rcases lower_C (K := K) with ⟨v, W, hAW, hdim⟩
  rw [← hdim]
  exact le_mA hAW


end ZpdDim7Exact
