import Research.Zpd.FzpdM2StatementsFixes

/-!
# `lem:diagonal-slices` in corrected lexicographic form

This file proves `Statement_diagonal_slices_fixed`: the diagonal-slice
argument of Lemma `lem:diagonal-slices` of `papers/zpd-fzpd-m2.tex`, with the
word order reindexed by `lexInv3` (the paper's lexicographic order).
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.DiagSlices

variable {F : Type*} [Field F]

/-! ## Paper-order words and matrix slices -/

lemma lexInv3_zero : lexInv3 (0 : Fin 6) = 0 := rfl
lemma lexInv3_one : lexInv3 (1 : Fin 6) = 1 := rfl
lemma lexInv3_two : lexInv3 (2 : Fin 6) = 5 := rfl
lemma lexInv3_three : lexInv3 (3 : Fin 6) = 4 := rfl
lemma lexInv3_four : lexInv3 (4 : Fin 6) = 2 := rfl
lemma lexInv3_five : lexInv3 (5 : Fin 6) = 3 := rfl

noncomputable def lexEquivInv : Fin 6 ≃ Fin 6 where
  toFun := lexInv3
  invFun := lexPos3
  left_inv := lexPos3_lexInv3
  right_inv := lexInv3_lexPos3

/-- Paper-order evaluation: coefficient `α i` multiplies the paper word
`paperPerm3 i = Zpd.w (lexInv3 i)`. -/
lemma eval3_eq_sum_paper (α : P3c F) (x : Fin 3 → M2 F) :
    eval3 α x = ∑ i : Fin 6, α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) x := by
  rw [eval3_eq_sum]
  symm
  let g : Fin 6 → M2 F := fun j => α (lexPos3 j) • Zpd.wordEval F (Zpd.w j) x
  calc ∑ i : Fin 6, α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) x
      = ∑ i : Fin 6, g (lexInv3 i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [g, lexPos3_lexInv3]
    _ = ∑ j : Fin 6, g j := Equiv.sum_comp lexEquivInv g
    _ = ∑ j : Fin 6, α (lexPos3 j) • Zpd.wordEval F (Zpd.w j) x := rfl

/-- Diagonal matrix with entries `p, q`. -/
def diag2 (p q : F) : M2 F := !![p, 0; 0, q]

/-- The matrix unit `E₁₂`. -/
def e01 : M2 F := Zpd.E 0 1

/-- The three diagonal slices: diagonal matrices in the other two slots and
`E₁₂` in slot `s`. -/
def slice (s : Fin 3) (p q r t : F) : Fin 3 → M2 F :=
  match s.val with
  | 0 => ![e01, diag2 p q, diag2 r t]
  | 1 => ![diag2 p q, e01, diag2 r t]
  | _ => ![diag2 p q, diag2 r t, e01]

/-- The four monomials `pr, ps, qr, qs` at index `0,1,2,3`. -/
def mono4 (k : Nat) (p q r t : F) : F :=
  match k with
  | 0 => p * r
  | 1 => p * t
  | 2 => q * r
  | _ => q * t

/-- The monomial observed in word `i` on slice `s` (for `E₁₂`). -/
def scalarIdx (s : Fin 3) (i : Fin 6) : Nat :=
  match s.val, i.val with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 2 | 0, 5 => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 3 | 1, 4 => 0 | 1, 5 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 3
  | _, _ => 0

/-- The four coefficients of the bilinear form attached to `α` on slice `s`,
in the monomial order `pr, ps, qr, qs`. -/
def Ltuple (s : Fin 3) (α : P3c F) : F × F × F × F :=
  match s.val with
  | 0 => (α 3 + α 5, α 2, α 4, α 0 + α 1)
  | 1 => (α 1 + α 4, α 0, α 5, α 2 + α 3)
  | _ => (α 0 + α 2, α 1, α 3, α 4 + α 5)

/-- Evaluation of a bilinear form with four coefficients. -/
def bilin (c : F × F × F × F) (p q r t : F) : F :=
  c.1 * (p * r) + c.2.1 * (p * t) + c.2.2.1 * (q * r) + c.2.2.2 * (q * t)

lemma diag2_mul_diag (p q r t : F) :
    diag2 p q * diag2 r t = diag2 (p * r) (q * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]

lemma e01_mul_diag (p q : F) : e01 * diag2 p q = q • e01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, diag2, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E,
      Matrix.smul_apply, smul_eq_mul]

lemma diag_mul_e01 (p q : F) : diag2 p q * e01 = p • e01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, diag2, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E,
      Matrix.smul_apply, smul_eq_mul]

lemma smul_e01_mul_diag (k p q : F) :
    (k • e01) * diag2 p q = (k * q) • e01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, diag2, Matrix.mul_apply, Fin.sum_univ_two, Zpd.E,
      Matrix.smul_apply, smul_eq_mul] <;> ring

lemma triple_e01_diag_diag (a b c d : F) :
    (e01 * diag2 a b) * diag2 c d = (b * d) • e01 := by
  rw [e01_mul_diag, smul_e01_mul_diag]

lemma triple_diag_e01_diag (a b c d : F) :
    (diag2 a b * e01) * diag2 c d = (a * d) • e01 := by
  rw [diag_mul_e01, smul_e01_mul_diag]

lemma triple_diag_diag_e01 (a b c d : F) :
    (diag2 a b * diag2 c d) * e01 = (a * c) • e01 := by
  rw [diag2_mul_diag, diag_mul_e01]

lemma wordEval_slice (s : Fin 3) (i : Fin 6) (p q r t : F) :
    Zpd.wordEval F (Zpd.w (lexInv3 i)) (slice s p q r t) =
      mono4 (scalarIdx s i) p q r t • e01 := by
  fin_cases s <;> fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq,
      slice, scalarIdx, mono4, lexInv3_zero, lexInv3_one, lexInv3_two,
      lexInv3_three, lexInv3_four, lexInv3_five,
      Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
      Zpd.wordEval,
      Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
      Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
      Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      triple_e01_diag_diag, triple_diag_e01_diag, triple_diag_diag_e01] <;>
    (try rfl) <;> (congr 1; ring)

lemma sum_mono4_eq_bilin (s : Fin 3) (β : Fin 6 → F) (p q r t : F) :
    ∑ i : Fin 6, β i * mono4 (scalarIdx s i) p q r t =
      bilin (Ltuple s β) p q r t := by
  fin_cases s <;>
    simp [Fin.sum_univ_six, Ltuple, bilin, scalarIdx, mono4] <;> ring

/-! ## Slice evaluation of `f_α` and of a functional -/

lemma traceM_smul (c : F) (X : M2 F) : traceM (c • X) = c * traceM X := by
  simp only [traceM, Matrix.smul_apply, smul_eq_mul]
  ring

lemma traceM_e01 : traceM (e01 : M2 F) = 0 := by
  simp [traceM, e01, Zpd.E]

lemma traceM_mul_smul (S E : M2 F) (c : F) :
    traceM (S * (c • E)) = c * traceM (S * E) := by
  rw [Matrix.mul_smul, traceM_smul]

lemma paperWord0_eq (x : Fin 3 → M2 F) :
    Zpd.wordEval F (Zpd.w (lexInv3 0)) x = x 0 * x 1 * x 2 := by
  rw [lexInv3_zero, Zpd.w_zero]
  simp only [Zpd.wordEval, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2]

lemma paperWord1_eq (x : Fin 3 → M2 F) :
    Zpd.wordEval F (Zpd.w (lexInv3 1)) x = x 0 * x 2 * x 1 := by
  rw [lexInv3_one, Zpd.w_one]
  simp only [Zpd.wordEval, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2]

lemma eval3_slice (s : Fin 3) (α : P3c F) (p q r t : F) :
    eval3 α (slice s p q r t) = bilin (Ltuple s α) p q r t • e01 := by
  rw [eval3_eq_sum_paper]
  calc ∑ i : Fin 6, α i • Zpd.wordEval F (Zpd.w (lexInv3 i)) (slice s p q r t)
      = ∑ i : Fin 6, α i • (mono4 (scalarIdx s i) p q r t • e01) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [wordEval_slice]
    _ = ∑ i : Fin 6, (α i * mono4 (scalarIdx s i) p q r t) • e01 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
    _ = (∑ i : Fin 6, α i * mono4 (scalarIdx s i) p q r t) • e01 := by
        rw [Finset.sum_smul]
    _ = bilin (Ltuple s α) p q r t • e01 := by
        rw [sum_mono4_eq_bilin]

lemma phi_slice (s : Fin 3) (lam mu : F) (S : Fin 6 → M2 F) (p q r t : F) :
    lam * traceM (slice s p q r t 0 * slice s p q r t 1 * slice s p q r t 2) +
      mu * traceM (slice s p q r t 0 * slice s p q r t 2 * slice s p q r t 1) +
      ∑ i : Fin 6, traceM (S i *
        Zpd.wordEval F (Zpd.w (lexInv3 i)) (slice s p q r t)) =
    bilin (Ltuple s (fun i => traceM (S i * e01))) p q r t := by
  have hTp : traceM (slice s p q r t 0 * slice s p q r t 1 * slice s p q r t 2) = 0 := by
    rw [← paperWord0_eq]
    rw [wordEval_slice, traceM_smul, traceM_e01, mul_zero]
  have hTm : traceM (slice s p q r t 0 * slice s p q r t 2 * slice s p q r t 1) = 0 := by
    rw [← paperWord1_eq]
    rw [wordEval_slice, traceM_smul, traceM_e01, mul_zero]
  rw [hTp, hTm]
  simp only [mul_zero, add_zero, zero_add]
  have hsum : ∑ i : Fin 6, traceM (S i *
        Zpd.wordEval F (Zpd.w (lexInv3 i)) (slice s p q r t)) =
      ∑ i : Fin 6, (fun i => traceM (S i * e01)) i *
        mono4 (scalarIdx s i) p q r t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [wordEval_slice, traceM_mul_smul]
    exact mul_comm _ _
  rw [hsum, sum_mono4_eq_bilin]

/-! ## Bilinear proportionality over an arbitrary field -/

def bil4 (a b c d : F) (p q r t : F) : F :=
  a * (p * r) + b * (p * t) + c * (q * r) + d * (q * t)

lemma linear_form_proportional {u v u' v' : F} (huv : u ≠ 0 ∨ v ≠ 0)
    (h : ∀ x y : F, u * x + v * y = 0 → u' * x + v' * y = 0) :
    ∃ k : F, u' = k * u ∧ v' = k * v := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      rcases huv with h0 | h0
      · exact absurd hu h0
      · exact h0
    have hu' : u' = 0 := by
      have h3 := h 1 0 (by rw [hu]; ring)
      simpa only [mul_one, mul_zero, add_zero] using h3
    refine ⟨v' / v, ?_, by field_simp [hv]⟩
    simp only [hu, hu', mul_zero]
  · have hrel : v' * u = u' * v := by
      have h3 := h (-v) u (by ring)
      linear_combination h3
    refine ⟨u' / u, by field_simp [hu], ?_⟩
    apply mul_right_cancel₀ hu
    calc v' * u = u' * v := hrel
      _ = (u' / u * u) * v := by field_simp [hu]
      _ = (u' / u * v) * u := by ring

lemma bil_proportional_a (a b c d a' b' c' d' : F) (ha : a ≠ 0)
    (h : ∀ p q r t : F, bil4 a b c d p q r t = 0 →
      bil4 a' b' c' d' p q r t = 0) :
    ∃ k : F, a' = k * a ∧ b' = k * b ∧ c' = k * c ∧ d' = k * d := by
  have h_ac : ∀ p q : F, a * p + c * q = 0 → a' * p + c' * q = 0 := by
    intro p q hpq
    have h0 := h p q 1 0 (by simp only [bil4, hpq, mul_zero, mul_one, add_zero])
    simpa only [bil4, mul_zero, mul_one, add_zero] using h0
  obtain ⟨k1, ha1, hc1⟩ := linear_form_proportional (Or.inl ha) h_ac
  have h_ab : ∀ r t : F, a * r + b * t = 0 → a' * r + b' * t = 0 := by
    intro r t hrt
    have h0 := h 1 0 r t
      (by simp only [bil4, one_mul, zero_mul, mul_one, mul_zero, add_zero, hrt])
    simpa only [bil4, one_mul, zero_mul, mul_one, mul_zero, add_zero] using h0
  obtain ⟨k2, ha2, hb2⟩ := linear_form_proportional (Or.inl ha) h_ab
  have hk : k1 = k2 := by
    apply mul_right_cancel₀ ha
    rw [← ha1, ha2]
  subst hk
  refine ⟨k1, ha1, hb2, hc1, ?_⟩
  have hd' : d' - k1 * d = 0 := by
    by_cases hb : b = 0
    · have hzero : bil4 a b c d (-(c + d) / a) 1 1 1 = 0 := by
        simp only [bil4, hb, one_mul, mul_one, zero_mul, add_zero]
        field_simp [ha]
        ring
      have hres := h (-(c + d) / a) 1 1 1 hzero
      rw [ha1, hb2, hc1] at hres
      simp only [bil4] at hres hzero ⊢
      linear_combination hres - k1 * hzero
    · have hzero : bil4 a b c d (-d / b) 1 0 1 = 0 := by
        simp only [bil4, one_mul, mul_one, zero_mul, add_zero]
        field_simp [hb]
        ring
      have hres := h (-d / b) 1 0 1 hzero
      rw [ha1, hb2, hc1] at hres
      simp only [bil4] at hres hzero ⊢
      linear_combination hres - k1 * hzero
  exact sub_eq_zero.mp hd'

lemma bil_proportional (a b c d a' b' c' d' : F)
    (h : ∀ p q r t : F, bil4 a b c d p q r t = 0 →
      bil4 a' b' c' d' p q r t = 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    ∃ k : F, a' = k * a ∧ b' = k * b ∧ c' = k * c ∧ d' = k * d := by
  rcases hne with ha | hb | hc | hd
  · exact bil_proportional_a a b c d a' b' c' d' ha h
  · have h' : ∀ p q r t : F, bil4 b a d c p q r t = 0 →
        bil4 b' a' d' c' p q r t = 0 := by
      intro p q r t hp
      have h0 := h p q t r (by simp only [bil4] at hp ⊢; linear_combination hp)
      simp only [bil4] at h0 ⊢
      linear_combination h0
    obtain ⟨k, h1, h2, h3, h4⟩ :=
      bil_proportional_a b a d c b' a' d' c' hb h'
    exact ⟨k, h2, h1, h4, h3⟩
  · have h' : ∀ p q r t : F, bil4 c d a b p q r t = 0 →
        bil4 c' d' a' b' p q r t = 0 := by
      intro p q r t hp
      have h0 := h q p r t (by simp only [bil4] at hp ⊢; linear_combination hp)
      simp only [bil4] at h0 ⊢
      linear_combination h0
    obtain ⟨k, h1, h2, h3, h4⟩ :=
      bil_proportional_a c d a b c' d' a' b' hc h'
    exact ⟨k, h3, h4, h1, h2⟩
  · have h' : ∀ p q r t : F, bil4 d c b a p q r t = 0 →
        bil4 d' c' b' a' p q r t = 0 := by
      intro p q r t hp
      have h0 := h q p t r (by simp only [bil4] at hp ⊢; linear_combination hp)
      simp only [bil4] at h0 ⊢
      linear_combination h0
    obtain ⟨k, h1, h2, h3, h4⟩ :=
      bil_proportional_a d c b a d' c' b' a' hd h'
    exact ⟨k, h4, h3, h2, h1⟩

lemma bilin_zero_of_all_zero (C : F × F × F × F)
    (h : ∀ p q r t : F, bilin C p q r t = 0) : C = (0, 0, 0, 0) := by
  rcases C with ⟨a, b, c, d⟩
  have h1 := h 1 0 1 0
  have h2 := h 1 0 0 1
  have h3 := h 0 1 1 0
  have h4 := h 0 1 0 1
  simp only [bilin, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
  simp only [Prod.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

lemma bil_proportional_tuple (A B : F × F × F × F) (hA : A ≠ (0, 0, 0, 0))
    (h : ∀ p q r t : F, bilin A p q r t = 0 → bilin B p q r t = 0) :
    ∃ k : F, B = k • A := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨a', b', c', d'⟩
  have h' : ∀ p q r t : F, bil4 a b c d p q r t = 0 →
      bil4 a' b' c' d' p q r t = 0 := by
    intro p q r t hp
    have h0 := h p q r t (by simpa only [bilin, bil4] using hp)
    simpa only [bilin, bil4] using h0
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    have ha : a = 0 := by by_contra h; exact hc (Or.inl h)
    have hb : b = 0 := by by_contra h; exact hc (Or.inr (Or.inl h))
    have hc0 : c = 0 := by by_contra h; exact hc (Or.inr (Or.inr (Or.inl h)))
    have hd0 : d = 0 := by by_contra h; exact hc (Or.inr (Or.inr (Or.inr h)))
    apply hA
    simp only [ha, hb, hc0, hd0]
  obtain ⟨k, h1, h2, h3, h4⟩ :=
    bil_proportional a b c d a' b' c' d' h' hne
  refine ⟨k, ?_⟩
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul]
  exact ⟨h1, h2, h3, h4⟩

lemma Ltuple_sub_smul (s : Fin 3) (c : F) (a b : P3c F) :
    Ltuple s (a - c • b) = Ltuple s a - c • Ltuple s b := by
  fin_cases s <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [Ltuple, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> ring

/-! ## The kernel of the slice bilinear form is `Kspace` -/

lemma mem_Kspace_iff_Ltuple_eq_zero (s : Fin 3) (α : P3c F) :
    α ∈ Kspace F s ↔ Ltuple s α = (0, 0, 0, 0) := by
  fin_cases s
  · change α ∈ Submodule.span F
      {(![1, -1, 0, 0, 0, 0] : P3c F), (![0, 0, 0, 1, 0, -1] : P3c F)} ↔
        (α 3 + α 5, α 2, α 4, α 0 + α 1) = (0, 0, 0, 0)
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 0 = 1 from rfl,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 1 = -1 from rfl,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 2 = 0 from rfl,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 3 = 0 from rfl,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 4 = 0 from rfl,
        show (![1, -1, 0, 0, 0, 0] : P3c F) 5 = 0 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 0 = 0 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 1 = 0 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 2 = 0 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 3 = 1 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 4 = 0 from rfl,
        show (![0, 0, 0, 1, 0, -1] : P3c F) 5 = -1 from rfl]
      constructor
      · ring
      · constructor
        · ring
        · constructor
          · ring
          · ring
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h35, h2, h4, h01⟩ := h
      have h1 : α 1 = -α 0 := by linear_combination h01
      have h5 : α 5 = -α 3 := by linear_combination h35
      refine ⟨α 0, α 3, ?_⟩
      funext i
      fin_cases i <;>
        simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h1, h2, h4, h5,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 0 = 1 from rfl,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 1 = -1 from rfl,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 2 = 0 from rfl,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 3 = 0 from rfl,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 4 = 0 from rfl,
          show (![1, -1, 0, 0, 0, 0] : P3c F) 5 = 0 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 0 = 0 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 1 = 0 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 2 = 0 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 3 = 1 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 4 = 0 from rfl,
          show (![0, 0, 0, 1, 0, -1] : P3c F) 5 = -1 from rfl] <;>
        ring
  · change α ∈ Submodule.span F
      {(![0, 0, 1, -1, 0, 0] : P3c F), (![0, 1, 0, 0, -1, 0] : P3c F)} ↔
        (α 1 + α 4, α 0, α 5, α 2 + α 3) = (0, 0, 0, 0)
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 0 = 0 from rfl,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 1 = 0 from rfl,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 2 = 1 from rfl,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 3 = -1 from rfl,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 4 = 0 from rfl,
        show (![0, 0, 1, -1, 0, 0] : P3c F) 5 = 0 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 0 = 0 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 1 = 1 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 2 = 0 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 3 = 0 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 4 = -1 from rfl,
        show (![0, 1, 0, 0, -1, 0] : P3c F) 5 = 0 from rfl]
      constructor
      · ring
      · constructor
        · ring
        · constructor
          · ring
          · ring
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h14, h0, h5, h23⟩ := h
      have h3 : α 3 = -α 2 := by linear_combination h23
      have h4 : α 4 = -α 1 := by linear_combination h14
      refine ⟨α 2, α 1, ?_⟩
      funext i
      fin_cases i <;>
        simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h0, h3, h4, h5,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 0 = 0 from rfl,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 1 = 0 from rfl,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 2 = 1 from rfl,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 3 = -1 from rfl,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 4 = 0 from rfl,
          show (![0, 0, 1, -1, 0, 0] : P3c F) 5 = 0 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 0 = 0 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 1 = 1 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 2 = 0 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 3 = 0 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 4 = -1 from rfl,
          show (![0, 1, 0, 0, -1, 0] : P3c F) 5 = 0 from rfl] <;>
        ring
  · change α ∈ Submodule.span F
      {(![1, 0, -1, 0, 0, 0] : P3c F), (![0, 0, 0, 0, 1, -1] : P3c F)} ↔
        (α 0 + α 2, α 1, α 3, α 4 + α 5) = (0, 0, 0, 0)
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 0 = 1 from rfl,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 1 = 0 from rfl,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 2 = -1 from rfl,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 3 = 0 from rfl,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 4 = 0 from rfl,
        show (![1, 0, -1, 0, 0, 0] : P3c F) 5 = 0 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 0 = 0 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 1 = 0 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 2 = 0 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 3 = 0 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 4 = 1 from rfl,
        show (![0, 0, 0, 0, 1, -1] : P3c F) 5 = -1 from rfl]
      constructor
      · ring
      · constructor
        · ring
        · constructor
          · ring
          · ring
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h02, h1, h3, h45⟩ := h
      have h2 : α 2 = -α 0 := by linear_combination h02
      have h5 : α 5 = -α 4 := by linear_combination h45
      refine ⟨α 0, α 4, ?_⟩
      funext i
      fin_cases i <;>
        simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h1, h2, h3, h5,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 0 = 1 from rfl,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 1 = 0 from rfl,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 2 = -1 from rfl,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 3 = 0 from rfl,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 4 = 0 from rfl,
          show (![1, 0, -1, 0, 0, 0] : P3c F) 5 = 0 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 0 = 0 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 1 = 0 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 2 = 0 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 3 = 0 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 4 = 1 from rfl,
          show (![0, 0, 0, 0, 1, -1] : P3c F) 5 = -1 from rfl] <;>
        ring

/-! ## The `E₁₂` case of `lem:diagonal-slices` -/

lemma diagonal_slices_E01 (s : Fin 3) (α : P3c F)
    (lam mu : F) (S : Fin 6 → M2 F)
    (hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
        ∑ i : Fin 6, traceM (S i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) = 0) :
    ∃ c : F, (fun i : Fin 6 => traceM (S i * e01)) - c • α ∈ Kspace F s := by
  let β : Fin 6 → F := fun i => traceM (S i * e01)
  by_cases hA : Ltuple s α = (0, 0, 0, 0)
  · refine ⟨0, ?_⟩
    have hbil : ∀ p q r t : F, bilin (Ltuple s β) p q r t = 0 := by
      intro p q r t
      have h1 : eval3 α (slice s p q r t) = 0 := by
        rw [eval3_slice, hA]
        simp only [bilin, zero_mul, zero_add, zero_smul]
      have h0 := hzero (slice s p q r t) h1
      rw [phi_slice] at h0
      exact h0
    have hB : Ltuple s β = (0, 0, 0, 0) := bilin_zero_of_all_zero _ hbil
    have hmem : β ∈ Kspace F s := (mem_Kspace_iff_Ltuple_eq_zero s β).mpr hB
    simpa only [zero_smul, sub_zero] using hmem
  · have himp : ∀ p q r t : F, bilin (Ltuple s α) p q r t = 0 →
        bilin (Ltuple s β) p q r t = 0 := by
      intro p q r t hL
      have h1 : eval3 α (slice s p q r t) = 0 := by
        rw [eval3_slice, hL, zero_smul]
      have h0 := hzero (slice s p q r t) h1
      rw [phi_slice] at h0
      exact h0
    obtain ⟨k, hk⟩ := bil_proportional_tuple (Ltuple s α) (Ltuple s β) hA himp
    refine ⟨k, ?_⟩
    apply (mem_Kspace_iff_Ltuple_eq_zero s (β - k • α)).mpr
    rw [Ltuple_sub_smul, hk, sub_self]
    rfl

/-! ## Reduction of `E₂₁` to `E₁₂` by conjugation -/

/-- The swap matrix `W = [[0,1],[1,0]]`. -/
def swapMat (F : Type*) [Field F] : M2 F := !![0, 1; 1, 0]

lemma swapMat_mul_self : swapMat F * swapMat F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma conj_mul_three (P A B C : M2 F) (hP : P * P = 1) :
    (P * A * P) * (P * B * P) * (P * C * P) = P * (A * B * C) * P := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P (B * (P * (P * (C * P)))), hP, Matrix.one_mul]
  rw [← Matrix.mul_assoc P P (C * P), hP, Matrix.one_mul]

lemma wordEval_conj_swap (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    Zpd.wordEval F σ (fun k => swapMat F * x k * swapMat F) =
      swapMat F * Zpd.wordEval F σ x * swapMat F := by
  exact conj_mul_three (swapMat F) (x (σ 0)) (x (σ 1)) (x (σ 2)) swapMat_mul_self

lemma eval3_conj_swap (α : P3c F) (x : Fin 3 → M2 F) :
    eval3 α (fun k => swapMat F * x k * swapMat F) =
      swapMat F * eval3 α x * swapMat F := by
  rw [eval3_eq_sum_paper, eval3_eq_sum_paper]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [wordEval_conj_swap]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma traceM_mul_comm (A B : M2 F) : traceM (A * B) = traceM (B * A) := by
  simp only [traceM, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma traceM_conj_swap (X : M2 F) :
    traceM (swapMat F * X * swapMat F) = traceM X := by
  calc traceM (swapMat F * X * swapMat F)
      = traceM (swapMat F * (swapMat F * X)) :=
        traceM_mul_comm (swapMat F * X) (swapMat F)
    _ = traceM ((swapMat F * swapMat F) * X) := by rw [Matrix.mul_assoc]
    _ = traceM X := by rw [swapMat_mul_self, Matrix.one_mul]

lemma traceM_mul_conj_swap (S X : M2 F) :
    traceM (S * (swapMat F * X * swapMat F)) =
      traceM ((swapMat F * S * swapMat F) * X) := by
  calc traceM (S * (swapMat F * X * swapMat F))
      = traceM ((S * (swapMat F * X)) * swapMat F) := by
        rw [Matrix.mul_assoc S (swapMat F * X) (swapMat F)]
    _ = traceM (swapMat F * (S * (swapMat F * X))) := traceM_mul_comm _ _
    _ = traceM ((swapMat F * S * swapMat F) * X) := by
        simp only [Matrix.mul_assoc]

lemma swapMat_mul_e01_mul_swapMat :
    swapMat F * e01 * swapMat F = Zpd.E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, e01, Zpd.E, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

lemma traceM_conj_swap_e01 (S : M2 F) :
    traceM ((swapMat F * S * swapMat F) * e01) = traceM (S * Zpd.E 1 0) := by
  rw [← swapMat_mul_e01_mul_swapMat (F := F)]
  rw [← traceM_mul_conj_swap S e01]

lemma phi_conj_swap (lam mu : F) (S : Fin 6 → M2 F) (x : Fin 3 → M2 F) :
    lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
      ∑ i : Fin 6, traceM ((swapMat F * S i * swapMat F) *
        Zpd.wordEval F (Zpd.w (lexInv3 i)) x) =
    lam * traceM ((swapMat F * x 0 * swapMat F) *
        (swapMat F * x 1 * swapMat F) * (swapMat F * x 2 * swapMat F)) +
      mu * traceM ((swapMat F * x 0 * swapMat F) *
        (swapMat F * x 2 * swapMat F) * (swapMat F * x 1 * swapMat F)) +
      ∑ i : Fin 6, traceM (S i *
        Zpd.wordEval F (Zpd.w (lexInv3 i))
          (fun k => swapMat F * x k * swapMat F)) := by
  have hTp : lam * traceM (x 0 * x 1 * x 2) =
      lam * traceM ((swapMat F * x 0 * swapMat F) *
        (swapMat F * x 1 * swapMat F) * (swapMat F * x 2 * swapMat F)) := by
    congr 1
    calc traceM (x 0 * x 1 * x 2)
        = traceM (Zpd.wordEval F (Zpd.w (lexInv3 0)) x) := by
          rw [paperWord0_eq]
      _ = traceM (swapMat F * Zpd.wordEval F (Zpd.w (lexInv3 0)) x * swapMat F) :=
          (traceM_conj_swap _).symm
      _ = traceM (Zpd.wordEval F (Zpd.w (lexInv3 0))
            (fun k => swapMat F * x k * swapMat F)) := by
          rw [← wordEval_conj_swap]
      _ = traceM ((swapMat F * x 0 * swapMat F) *
            (swapMat F * x 1 * swapMat F) * (swapMat F * x 2 * swapMat F)) := by
          rw [paperWord0_eq]
  have hTm : mu * traceM (x 0 * x 2 * x 1) =
      mu * traceM ((swapMat F * x 0 * swapMat F) *
        (swapMat F * x 2 * swapMat F) * (swapMat F * x 1 * swapMat F)) := by
    congr 1
    calc traceM (x 0 * x 2 * x 1)
        = traceM (Zpd.wordEval F (Zpd.w (lexInv3 1)) x) := by
          rw [paperWord1_eq]
      _ = traceM (swapMat F * Zpd.wordEval F (Zpd.w (lexInv3 1)) x * swapMat F) :=
          (traceM_conj_swap _).symm
      _ = traceM (Zpd.wordEval F (Zpd.w (lexInv3 1))
            (fun k => swapMat F * x k * swapMat F)) := by
          rw [← wordEval_conj_swap]
      _ = traceM ((swapMat F * x 0 * swapMat F) *
            (swapMat F * x 2 * swapMat F) * (swapMat F * x 1 * swapMat F)) := by
          rw [paperWord1_eq]
  have hsum : ∑ i : Fin 6, traceM ((swapMat F * S i * swapMat F) *
        Zpd.wordEval F (Zpd.w (lexInv3 i)) x) =
      ∑ i : Fin 6, traceM (S i *
        Zpd.wordEval F (Zpd.w (lexInv3 i))
          (fun k => swapMat F * x k * swapMat F)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← traceM_mul_conj_swap (S i) (Zpd.wordEval F (Zpd.w (lexInv3 i)) x)]
    rw [← wordEval_conj_swap]
  rw [hTp, hTm, hsum]

lemma diagonal_slices_E10 (s : Fin 3) (α : P3c F)
    (lam mu : F) (S : Fin 6 → M2 F)
    (hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
        ∑ i : Fin 6, traceM (S i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) = 0) :
    ∃ c : F, (fun i : Fin 6 => traceM (S i * Zpd.E 1 0)) - c • α ∈ Kspace F s := by
  let S' : Fin 6 → M2 F := fun i => swapMat F * S i * swapMat F
  have hzero' : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      lam * traceM (x 0 * x 1 * x 2) + mu * traceM (x 0 * x 2 * x 1) +
        ∑ i : Fin 6, traceM (S' i * Zpd.wordEval F (Zpd.w (lexInv3 i)) x) = 0 := by
    intro x hx
    have hx' : eval3 α (fun k => swapMat F * x k * swapMat F) = 0 := by
      rw [eval3_conj_swap, hx]
      simp only [Matrix.mul_zero, Matrix.zero_mul]
    have h0 := hzero (fun k => swapMat F * x k * swapMat F) hx'
    rw [← phi_conj_swap] at h0
    simpa only [S'] using h0
  obtain ⟨c, hc⟩ := diagonal_slices_E01 s α lam mu S' hzero'
  refine ⟨c, ?_⟩
  have hfun : (fun i : Fin 6 => traceM (S' i * e01)) =
      (fun i : Fin 6 => traceM (S i * Zpd.E 1 0)) := by
    funext i
    exact traceM_conj_swap_e01 (S i)
  rw [hfun] at hc
  exact hc

/-! ## Corrected diagonal-slices lemma -/

theorem paper_lem_diagonal_slices_fixed : Statement_diagonal_slices_fixed := by
  intro F _ α hα lam mu S htr hzero s E hE
  rcases hE with hE | hE
  · rw [hE]
    exact diagonal_slices_E01 s α lam mu S hzero
  · rw [hE]
    exact diagonal_slices_E10 s α lam mu S hzero

end Zpd.FzpdM2.DiagSlices
