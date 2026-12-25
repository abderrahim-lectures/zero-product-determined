import Research.Zpd.FzpdM2OrthMain

/-!
# The normal form for the basic trilinear map `FcFn`

This file proves `lem:F0-form`.  The four pairs and three diagonal triples are
the exact zero certificate from the paper.  Instead of formalizing a matrix
rank calculation, we use the same equations to obtain the two elementary
relations `c₂ U(eᵢ) = c₁ V(eᵢ)` and `U(eᵢ)+V(eᵢ)+W(eᵢ)=0`.
-/

open Matrix

namespace Zpd.FZPDM2.M9

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {F : Type*} [Field F]

/-- A linear form is evaluated on an explicit coordinate vector by expanding
in the basis `eb0, eb1, eb2`. -/
lemma linForm_linComb (L : Sl2 F →ₗ[F] F) (X : Fin 3 → F) :
    L (linComb X) = X 0 * L eb0 + X 1 * L eb1 + X 2 * L eb2 := by
  simp only [linComb, map_add, map_smul, smul_eq_mul]

/-- Addition of traceless matrices is computed coordinatewise. -/
lemma coords_add (x y : Sl2 F) : coords (x + y) = coords x + coords y := by
  funext i
  fin_cases i <;>
    simp only [coords_zero, coords_one, coords_two, Pi.add_apply,
      Submodule.coe_add, Matrix.add_apply, Fin.reduceFinMk, Fin.reduceEq]
  all_goals ring

/-- Scalar multiplication of traceless matrices is computed coordinatewise. -/
lemma coords_smul (c : F) (x : Sl2 F) : coords (c • x) = c • coords x := by
  funext i
  fin_cases i <;>
    simp only [coords_zero, coords_one, coords_two, Pi.smul_apply,
      Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, Fin.reduceFinMk,
      Fin.reduceEq]
  all_goals ring

/-- Coordinates determine a traceless matrix in characteristic not two. -/
lemma eq_zero_of_coords_eq_zero (h2 : (2 : F) ≠ 0) {w : Sl2 F}
    (h : coords w = 0) : w = 0 := by
  have hw := eq_linComb_coords h2 w
  rw [h] at hw
  rw [← hw]
  simp only [linComb, Pi.zero_apply, zero_smul, add_zero]

/-- The coordinates of `FcFn` are the corresponding scalar combination of the
coordinates of its three inputs. -/
lemma FcFn_coords (c1 c2 c3 : F) (x y z : Sl2 F) :
    coords (FcFn c1 c2 c3 x y z) =
      (c1 * sl2g y z) • coords x + (c2 * sl2g x z) • coords y +
        (c3 * sl2g x y) • coords z := by
  rw [FcFn, coords_add, coords_add, coords_smul, coords_smul, coords_smul]

/-- The symmetric coordinate bilinear form with diagonal `(1,1,-1)`. -/
def B2 (X Y : Fin 3 → F) : F :=
  X 0 * Y 0 + X 1 * Y 1 - X 2 * Y 2

/-- The coordinate certificate for a zero of `FcFn`. -/
lemma FcFn_linComb_zero (h2 : (2 : F) ≠ 0) (c1 c2 c3 : F)
    (_hc3 : c3 = -c1 - c2) (X Y Z : Fin 3 → F)
    (hzero : ∀ i : Fin 3,
      c1 * (2 * B2 Y Z) * X i + c2 * (2 * B2 X Z) * Y i +
        c3 * (2 * B2 X Y) * Z i = 0) :
    FcFn c1 c2 c3 (linComb X) (linComb Y) (linComb Z) = 0 := by
  apply eq_zero_of_coords_eq_zero h2
  rw [FcFn_coords]
  simp only [coords_linComb h2, sl2g_linComb h2]
  funext i
  have hi := hzero i
  simp only [B2, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- The coefficient vector of a linear form in the basis `eb`. -/
def coeff (L : Sl2 F →ₗ[F] F) : Fin 3 → F := fun i => L (eb i)

/-- The scalar trilinear coordinate expression associated to three linear
forms.  The factor `2` in `sl2g = 2*B2` is deliberately omitted. -/
def evalCoord (a b c X Y Z : Fin 3 → F) : F :=
  B2 Y Z * (X 0 * a 0 + X 1 * a 1 + X 2 * a 2) +
    B2 X Z * (Y 0 * b 0 + Y 1 * b 1 + Y 2 * b 2) +
    B2 X Y * (Z 0 * c 0 + Z 1 * c 1 + Z 2 * c 2)

/-- Every certified coordinate zero of `FcFn` gives a scalar equation for the
three forms supplied by `lem:orth-triple`. -/
lemma eval_zero_relation (h2 : (2 : F) ≠ 0) (c1 c2 c3 : F)
    (hc3 : c3 = -c1 - c2)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (hψ : ∀ x y z : Sl2 F, FcFn c1 c2 c3 x y z = 0 → ψ ![x, y, z] = 0)
    (U V W : Sl2 F →ₗ[F] F)
    (hform : ∀ x y z : Sl2 F,
      ψ ![x, y, z] = sl2g y z * U x + sl2g x z * V y + sl2g x y * W z)
    (X Y Z : Fin 3 → F)
    (hzero : ∀ i : Fin 3,
      c1 * (2 * B2 Y Z) * X i + c2 * (2 * B2 X Z) * Y i +
        c3 * (2 * B2 X Y) * Z i = 0) :
    evalCoord (coeff U) (coeff V) (coeff W) X Y Z = 0 := by
  have h := hψ (linComb X) (linComb Y) (linComb Z)
    (FcFn_linComb_zero h2 c1 c2 c3 hc3 X Y Z hzero)
  rw [hform] at h
  simp only [sl2g_linComb h2, linForm_linComb, coeff, eb_zero, eb_one,
    eb_two] at h
  apply (mul_left_cancel₀ h2)
  rw [mul_zero]
  simp only [evalCoord, B2, coeff, eb_zero, eb_one, eb_two]
  linear_combination h

/-- Two linear forms agreeing on the explicit basis are equal. -/
lemma linForm_ext_eb (h2 : (2 : F) ≠ 0) {L M : Sl2 F →ₗ[F] F}
    (h : ∀ i : Fin 3, L (eb i) = M (eb i)) : L = M := by
  apply LinearMap.ext
  intro x
  rw [← eq_linComb_coords h2 x]
  have h0 := h 0
  have h1 := h 1
  have h2' := h 2
  simp only [eb_zero, eb_one, eb_two] at h0 h1 h2'
  simp only [linComb, map_add, map_smul, h0, h1, h2']

/-- `lem:F0-form`. -/
theorem paper_lem_F0_form : Statement_F0_form := by
  intro F _ hchar c1 c2 c3 hc hsum ψ hψ
  have h2 : (2 : F) ≠ 0 := by
    intro hz
    exact hchar ((CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr hz)
  have hc3 : c3 = -c1 - c2 := by linear_combination hsum
  subst c3
  have horth : ∀ x y z : Sl2 F,
      sl2g x y = 0 → sl2g x z = 0 → sl2g y z = 0 → ψ ![x, y, z] = 0 := by
    intro x y z hxy hxz hyz
    apply hψ
    simp only [FcFn, hxy, hxz, hyz, mul_zero, zero_smul, add_zero]
  obtain ⟨U, V, W, hform, -⟩ := paper_lem_orth_triple F hchar ψ horth
  let a : Fin 3 → F := coeff U
  let b : Fin 3 → F := coeff V
  let d : Fin 3 → F := coeff W
  have evalZero := eval_zero_relation h2 c1 c2 (-c1-c2) rfl ψ hψ U V W hform
  have hdiag : ∀ i : Fin 3, a i + b i + d i = 0 := by
    intro i
    fin_cases i
    · have h := evalZero ![1,0,0] ![1,0,0] ![1,0,0] (by
        intro j
        fin_cases j <;>
          simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Fin.reduceFinMk, Fin.reduceEq] <;> ring)
      simp only [evalCoord, B2, coeff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] at h
      change a 0 + b 0 + d 0 = 0
      dsimp only [a, b, d, coeff]
      linear_combination h
    · have h := evalZero ![0,1,0] ![0,1,0] ![0,1,0] (by
        intro j
        fin_cases j <;>
          simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Fin.reduceFinMk, Fin.reduceEq] <;> ring)
      simp only [evalCoord, B2, coeff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] at h
      change a 1 + b 1 + d 1 = 0
      dsimp only [a, b, d, coeff]
      linear_combination h
    · have h := evalZero ![0,0,1] ![0,0,1] ![0,0,1] (by
        intro j
        fin_cases j <;>
          simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Fin.reduceFinMk, Fin.reduceEq] <;> ring)
      simp only [evalCoord, B2, coeff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] at h
      change a 2 + b 2 + d 2 = 0
      dsimp only [a, b, d, coeff]
      linear_combination -h
  have hE0 : evalCoord a b d ![1,1,1] ![0,1,0]
      ![c1,c1+c2,c1] = 0 := by
    apply evalZero
    intro j
    fin_cases j <;>
      simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk, Fin.reduceEq] <;> ring
  have hE1 : evalCoord a b d ![1,1,-1] ![0,1,0]
      ![c1,c1+c2,-c1] = 0 := by
    apply evalZero
    intro j
    fin_cases j <;>
      simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk, Fin.reduceEq] <;> ring
  have hE2 : evalCoord a b d ![1,1,1] ![1,0,0]
      ![c1+c2,c1,c1] = 0 := by
    apply evalZero
    intro j
    fin_cases j <;>
      simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk, Fin.reduceEq] <;> ring
  have hE3 : evalCoord a b d ![1,1,-1] ![1,0,0]
      ![c1+c2,c1,-c1] = 0 := by
    apply evalZero
    intro j
    fin_cases j <;>
      simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceFinMk, Fin.reduceEq] <;> ring
  simp only [evalCoord, B2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Fin.reduceFinMk, Fin.reduceEq] at hE0 hE1 hE2 hE3
  have hrel : ∀ i : Fin 3, c2 * a i = c1 * b i := by
    have h0 : 2 * (c2 * a 0 - c1 * b 0) = 0 := by
      linear_combination hE0 + hE1 - 2*c1*(hdiag 0) - 2*(c1+c2)*(hdiag 1)
    have h1 : 2 * (c2 * a 1 - c1 * b 1) = 0 := by
      linear_combination hE2 + hE3 - 2*(c1+c2)*(hdiag 0) - 2*c1*(hdiag 1)
    have h2' : 2 * (c2 * a 2 - c1 * b 2) = 0 := by
      linear_combination hE0 - hE1 - 2*c1*(hdiag 2)
    have hr0 : c2 * a 0 - c1 * b 0 = 0 :=
      (mul_eq_zero.mp h0).resolve_left h2
    have hr1 : c2 * a 1 - c1 * b 1 = 0 :=
      (mul_eq_zero.mp h1).resolve_left h2
    have hr2 : c2 * a 2 - c1 * b 2 = 0 :=
      (mul_eq_zero.mp h2').resolve_left h2
    intro i
    fin_cases i
    · change c2 * a 0 = c1 * b 0
      linear_combination hr0
    · change c2 * a 1 = c1 * b 1
      linear_combination hr1
    · change c2 * a 2 = c1 * b 2
      linear_combination hr2
  by_cases hc1 : c1 = 0
  · subst c1
    have hc2 : c2 ≠ 0 := by
      intro hz
      have h0 := hc
      rw [hz] at h0
      norm_num at h0
    let τ : Sl2 F →ₗ[F] F := c2⁻¹ • V
    have ha : U = 0 • τ := by
      apply linForm_ext_eb h2
      intro i
      have hi := hrel i
      simp only [a, b, coeff, zero_mul] at hi
      simp only [LinearMap.zero_apply, zero_smul]
      exact (mul_eq_zero.mp hi).resolve_left hc2
    have hb : V = c2 • τ := by
      apply linForm_ext_eb h2
      intro i
      simp only [τ, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hc2]
    have hd : W = (-0-c2) • τ := by
      apply linForm_ext_eb h2
      intro i
      have hi := hdiag i
      have hbi := congrArg (fun L : Sl2 F →ₗ[F] F => L (eb i)) hb
      have hai := congrArg (fun L : Sl2 F →ₗ[F] F => L (eb i)) ha
      simp only [a, b, d, coeff] at hi
      simp only [LinearMap.smul_apply, LinearMap.zero_apply, zero_smul,
        smul_eq_mul] at hbi hai ⊢
      linear_combination hi - hai - hbi
    refine ⟨τ, fun x y z => ?_⟩
    rw [hform, ha, hb, hd]
    simp only [FcFn, map_add, map_smul, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul]
    ring
  · let τ : Sl2 F →ₗ[F] F := c1⁻¹ • U
    have ha : U = c1 • τ := by
      apply linForm_ext_eb h2
      intro i
      simp only [τ, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hc1]
    have hb : V = c2 • τ := by
      apply linForm_ext_eb h2
      intro i
      have hi := hrel i
      simp only [a, b, coeff] at hi
      simp only [τ, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hc1]
      linear_combination -hi
    have hd : W = (-c1-c2) • τ := by
      apply linForm_ext_eb h2
      intro i
      have hi := hdiag i
      have hai := congrArg (fun L : Sl2 F →ₗ[F] F => L (eb i)) ha
      have hbi := congrArg (fun L : Sl2 F →ₗ[F] F => L (eb i)) hb
      simp only [a, b, d, coeff] at hi
      simp only [LinearMap.smul_apply, smul_eq_mul] at hai hbi ⊢
      linear_combination hi - hai - hbi
    refine ⟨τ, fun x y z => ?_⟩
    rw [hform, ha, hb, hd]
    simp only [FcFn, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end Zpd.FZPDM2.M9
