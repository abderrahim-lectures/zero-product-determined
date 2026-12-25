import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2OrthSetup
import Research.Zpd.FzpdM2OrthTriple

namespace Zpd.FZPDM2.M8
open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
variable {F : Type*} [Field F]

lemma sl2g_linComb (h2 : (2 : F) ≠ 0) (X Y : Fin 3 → F) :
    sl2g (linComb X) (linComb Y) = 2 * (X 0 * Y 0 + X 1 * Y 1 - X 2 * Y 2) := by
  rw [sl2g_coords h2, coords_linComb h2, coords_linComb h2]

/-- Vanishing of a trilinear form on a coordinate-orthogonal triple gives a
linear equation on its coefficient array. -/
lemma eval_eq_zero_of_orth (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (hzero : ∀ x y z : Sl2 F,
      sl2g x y = 0 → sl2g x z = 0 → sl2g y z = 0 → ψ ![x, y, z] = 0)
    (X Y Z : Fin 3 → F)
    (hXY : X 0 * Y 0 + X 1 * Y 1 - X 2 * Y 2 = 0)
    (hXZ : X 0 * Z 0 + X 1 * Z 1 - X 2 * Z 2 = 0)
    (hYZ : Y 0 * Z 0 + Y 1 * Z 1 - Y 2 * Z 2 = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * X i * Y j * Z k = 0 := by
  have hXY' : sl2g (linComb X) (linComb Y) = 0 := by
    rw [sl2g_linComb h2, hXY]; ring
  have hXZ' : sl2g (linComb X) (linComb Z) = 0 := by
    rw [sl2g_linComb h2, hXZ]; ring
  have hYZ' : sl2g (linComb Y) (linComb Z) = 0 := by
    rw [sl2g_linComb h2, hYZ]; ring
  have h := hzero (linComb X) (linComb Y) (linComb Z) hXY' hXZ' hYZ'
  rw [psi_expand h2] at h
  simp only [coords_linComb h2] at h
  exact h

/-- The 20 orthogonal coordinate triples used for `lem:orth-triple`, and
the resulting coefficient relations. -/
lemma orth_relations (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (hzero : ∀ x y z : Sl2 F,
      sl2g x y = 0 → sl2g x z = 0 → sl2g y z = 0 → ψ ![x, y, z] = 0) :
    let C := psiCoeff ψ
    C 0 0 0 + C 0 2 2 + C 2 0 2 + C 2 2 0 = 0 ∧
    C 0 0 1 + C 2 2 1 = 0 ∧
    C 0 0 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0 ∧
    C 0 1 0 + C 2 1 2 = 0 ∧
    C 0 1 1 + C 0 2 2 = 0 ∧
    C 0 1 2 = 0 ∧
    C 0 2 0 - C 1 2 1 = 0 ∧
    C 0 2 1 = 0 ∧
    C 1 0 0 + C 1 2 2 = 0 ∧
    C 1 0 1 + C 2 0 2 = 0 ∧
    C 1 0 2 = 0 ∧
    C 1 1 0 + C 2 2 0 = 0 ∧
    C 1 1 1 + C 1 2 2 + C 2 1 2 + C 2 2 1 = 0 ∧
    C 1 1 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0 ∧
    C 1 2 0 = 0 ∧
    C 2 0 0 - C 2 1 1 = 0 ∧
    C 2 0 1 = 0 ∧
    C 2 1 0 = 0 := by
  intro C

  have h8 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, -1, 0] : Fin 3 → F) i *
        (![-1, 1, 0] : Fin 3 → F) j * (![0, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n8 : -C 0 0 2 + C 0 1 2 - C 1 0 2 + C 1 1 2 = 0 := by
    have h := h8
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h10 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, -1, 0] : Fin 3 → F) i *
        (![0, 0, -1] : Fin 3 → F) j * (![-1, 1, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n10 : -C 0 2 0 + C 0 2 1 - C 1 2 0 + C 1 2 1 = 0 := by
    have h := h10
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h27 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, -1] : Fin 3 → F) i *
        (![-1, 0, -1] : Fin 3 → F) j * (![-1, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n27 : -C 0 0 0 - C 0 0 2 - C 0 2 0 - C 0 2 2 - C 2 0 0 - C 2 0 2 - C 2 2 0 - C 2 2 2 = 0 := by
    have h := h27
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h29 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, -1] : Fin 3 → F) i *
        (![-1, 0, -1] : Fin 3 → F) j * (![0, -1, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n29 : -C 0 0 1 - C 0 2 1 - C 2 0 1 - C 2 2 1 = 0 := by
    have h := h29
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h36 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, -1] : Fin 3 → F) i *
        (![0, -1, 0] : Fin 3 → F) j * (![-1, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n36 : -C 0 1 0 - C 0 1 2 - C 2 1 0 - C 2 1 2 = 0 := by
    have h := h36
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h52 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, 0] : Fin 3 → F) i *
        (![0, -1, -1] : Fin 3 → F) j * (![0, -1, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n52 : -C 0 1 1 - C 0 1 2 - C 0 2 1 - C 0 2 2 = 0 := by
    have h := h52
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h54 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, 0] : Fin 3 → F) i *
        (![0, -1, 0] : Fin 3 → F) j * (![0, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n54 : -C 0 1 2 = 0 := by
    have h := h54
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h58 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, 0] : Fin 3 → F) i *
        (![0, 0, -1] : Fin 3 → F) j * (![0, -1, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n58 : -C 0 2 1 = 0 := by
    have h := h58
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h71 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 0, 1] : Fin 3 → F) i *
        (![-1, 0, 1] : Fin 3 → F) j * (![-1, 0, 1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n71 : -C 0 0 0 + C 0 0 2 + C 0 2 0 - C 0 2 2 + C 2 0 0 - C 2 0 2 - C 2 2 0 + C 2 2 2 = 0 := by
    have h := h71
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h104 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![-1, 1, 0] : Fin 3 → F) i *
        (![-1, -1, 0] : Fin 3 → F) j * (![0, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n104 : -C 0 0 2 - C 0 1 2 + C 1 0 2 + C 1 1 2 = 0 := by
    have h := h104
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h122 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, -1] : Fin 3 → F) i *
        (![-1, 0, 0] : Fin 3 → F) j * (![0, -1, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n122 : -C 1 0 1 - C 1 0 2 - C 2 0 1 - C 2 0 2 = 0 := by
    have h := h122
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h127 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, -1] : Fin 3 → F) i *
        (![0, -1, -1] : Fin 3 → F) j * (![-1, 0, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n127 : -C 1 1 0 - C 1 2 0 - C 2 1 0 - C 2 2 0 = 0 := by
    have h := h127
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h129 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, -1] : Fin 3 → F) i *
        (![0, -1, -1] : Fin 3 → F) j * (![0, -1, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n129 : -C 1 1 1 - C 1 1 2 - C 1 2 1 - C 1 2 2 - C 2 1 1 - C 2 1 2 - C 2 2 1 - C 2 2 2 = 0 := by
    have h := h129
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h148 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, 0] : Fin 3 → F) i *
        (![-1, 0, -1] : Fin 3 → F) j * (![-1, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n148 : -C 1 0 0 - C 1 0 2 - C 1 2 0 - C 1 2 2 = 0 := by
    have h := h148
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h150 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, 0] : Fin 3 → F) i *
        (![-1, 0, 0] : Fin 3 → F) j * (![0, 0, -1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n150 : -C 1 0 2 = 0 := by
    have h := h150
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h154 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, 0] : Fin 3 → F) i *
        (![0, 0, -1] : Fin 3 → F) j * (![-1, 0, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n154 : -C 1 2 0 = 0 := by
    have h := h154
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h173 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, -1, 1] : Fin 3 → F) i *
        (![0, -1, 1] : Fin 3 → F) j * (![0, -1, 1] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n173 : -C 1 1 1 + C 1 1 2 + C 1 2 1 - C 1 2 2 + C 2 1 1 - C 2 1 2 - C 2 2 1 + C 2 2 2 = 0 := by
    have h := h173
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h192 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, 0, -1] : Fin 3 → F) i *
        (![-1, -1, 0] : Fin 3 → F) j * (![-1, 1, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n192 : -C 2 0 0 + C 2 0 1 - C 2 1 0 + C 2 1 1 = 0 := by
    have h := h192
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h194 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, 0, -1] : Fin 3 → F) i *
        (![-1, 0, 0] : Fin 3 → F) j * (![0, -1, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n194 : -C 2 0 1 = 0 := by
    have h := h194
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have h198 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      psiCoeff ψ i j k * (![0, 0, -1] : Fin 3 → F) i *
        (![0, -1, 0] : Fin 3 → F) j * (![-1, 0, 0] : Fin 3 → F) k = 0 :=
    eval_eq_zero_of_orth h2 ψ hzero _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have n198 : -C 2 1 0 = 0 := by
    have h := h198
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    ring_nf at h
    simpa only [C] using h

  have r0 : C 0 0 0 + C 0 2 2 + C 2 0 2 + C 2 2 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h2
    linear_combination (-1) * n27 + (-1) * n71

  have r1 : C 0 0 1 + C 2 2 1 = 0 := by
    linear_combination (-1) * n29 + n58 + n194

  have r2 : C 0 0 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h2
    linear_combination (-1) * n8 + (-1) * n104 + (-1) * n129 + n173

  have r3 : C 0 1 0 + C 2 1 2 = 0 := by
    linear_combination (-1) * n36 + n54 + n198

  have r4 : C 0 1 1 + C 0 2 2 = 0 := by
    linear_combination (-1) * n52 + n54 + n58

  have r5 : C 0 1 2 = 0 := by
    linear_combination (-1) * n54

  have r6 : C 0 2 0 - C 1 2 1 = 0 := by
    linear_combination (-1) * n10 + (-1) * n58 + n154

  have r7 : C 0 2 1 = 0 := by
    linear_combination (-1) * n58

  have r8 : C 1 0 0 + C 1 2 2 = 0 := by
    linear_combination (-1) * n148 + n150 + n154

  have r9 : C 1 0 1 + C 2 0 2 = 0 := by
    linear_combination (-1) * n122 + n150 + n194

  have r10 : C 1 0 2 = 0 := by
    linear_combination (-1) * n150

  have r11 : C 1 1 0 + C 2 2 0 = 0 := by
    linear_combination (-1) * n127 + n154 + n198

  have r12 : C 1 1 1 + C 1 2 2 + C 2 1 2 + C 2 2 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h2
    linear_combination (-1) * n129 + (-1) * n173

  have r13 : C 1 1 2 + C 1 2 1 + C 2 1 1 + C 2 2 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h2
    linear_combination (-1) * n129 + n173

  have r14 : C 1 2 0 = 0 := by
    linear_combination (-1) * n154

  have r15 : C 2 0 0 - C 2 1 1 = 0 := by
    linear_combination (-1) * n192 + (-1) * n194 + n198

  have r16 : C 2 0 1 = 0 := by
    linear_combination (-1) * n194

  have r17 : C 2 1 0 = 0 := by
    linear_combination (-1) * n198

  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩

end Zpd.FZPDM2.M8
