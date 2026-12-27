import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2Cert4

/-!
# Proposition `prop:s4plus`

This module proves `Statement_s4plus` for the even-permutation quartic
`s4plusCoeff (ZMod 2)` by exact finite certificates:

* in `(h,x,y,i)` coordinates (`h = trace`, `x = entry 01`, `y = entry 10`,
  `i = entry 11`), the four entries of `s4plus` depend only on `(h,x,y)`;
  explicit polynomial identities prove that the three witnesses `W1,W2,W3`
  vanish on every zero of `s4plus`;
* an explicit triangular certificate of 250 zero quadruples gives
  `dim E_f >= 250`, and the six independent forms `(phi0,phi1,phi2,W1,W2,W3)`
  give `dim E_f <= 250`, hence `dim E_f = 250` and `r_f = 3`.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Module
open Zpd.FZPDM2.Bits4
open Zpd.FZPDM2.PaperBits

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.S4plusM4

local notation "F2" => ZMod 2

/-! ## `(h,x,y)` coordinates and the entries of `s4plus` -/

def hA (a : M2 F2) : F2 := a 0 0 + a 1 1
def xA (a : M2 F2) : F2 := a 0 1
def yA (a : M2 F2) : F2 := a 1 0

def det3hxy (a b c : M2 F2) : F2 :=
  hA a * (xA b * yA c + yA b * xA c)
    + xA a * (hA b * yA c + yA b * hA c)
    + yA a * (hA b * xA c + xA b * hA c)

def F0hxy (a b c d : M2 F2) : F2 :=
  hA a * hA b * (xA c * yA d + xA d * yA c)
    + hA a * hA c * (xA b * yA d + xA d * yA b)
    + hA a * hA d * (xA b * yA c + xA c * yA b)
    + hA b * hA c * (xA a * yA d + xA d * yA a)
    + hA b * hA d * (xA a * yA c + xA c * yA a)
    + hA c * hA d * (xA a * yA b + xA b * yA a)

def F1hxy (a b c d : M2 F2) : F2 :=
  xA a * hA b * hA c * hA d
    + xA b * hA a * hA c * hA d
    + xA c * hA a * hA b * hA d
    + xA d * hA a * hA b * hA c

def F2hxy (a b c d : M2 F2) : F2 :=
  yA a * hA b * hA c * hA d
    + yA b * hA a * hA c * hA d
    + yA c * hA a * hA b * hA d
    + yA d * hA a * hA b * hA c

lemma zmod2_sq_add_self (z : F2) : z ^ 2 + z = 0 := by
  have h : z ^ 2 = z := by fin_cases z <;> rfl
  rw [h]
  fin_cases z <;> rfl

lemma eval4_s4plus_entry00 (a b c d : M2 F2) :
    (eval4 (s4plusCoeff F2) ![a, b, c, d]) 0 0 = F0hxy a b c d := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [s4plusCoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [F0hxy, hA, xA, yA]
  ring_nf
  reduce_mod_char!

lemma eval4_s4plus_entry01 (a b c d : M2 F2) :
    (eval4 (s4plusCoeff F2) ![a, b, c, d]) 0 1 = F1hxy a b c d := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [s4plusCoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [F1hxy, hA, xA, yA]
  ring_nf
  reduce_mod_char!

lemma eval4_s4plus_entry10 (a b c d : M2 F2) :
    (eval4 (s4plusCoeff F2) ![a, b, c, d]) 1 0 = F2hxy a b c d := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [s4plusCoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [F2hxy, hA, xA, yA]
  ring_nf
  reduce_mod_char!

lemma eval4_s4plus_entry11 (a b c d : M2 F2) :
    (eval4 (s4plusCoeff F2) ![a, b, c, d]) 1 1 = F0hxy a b c d := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [s4plusCoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [F0hxy, hA, xA, yA]
  ring_nf
  reduce_mod_char!

/-! ## Linear products of slot functionals and the six test forms -/

noncomputable def linProd4 (l : Fin 4 → (M2 F2 →ₗ[F2] F2)) : WGen F2 4 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin 4) F2).compLinearMap l

lemma linProd4_apply (l : Fin 4 → (M2 F2 →ₗ[F2] F2)) (x : Fin 4 → M2 F2) :
    linProd4 l x = l 0 (x 0) * l 1 (x 1) * l 2 (x 2) * l 3 (x 3) := by
  rw [linProd4, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]

noncomputable def term4 (i0 i1 i2 i3 : Fin 4) : WGen F2 4 :=
  linProd4 ![basisLM F2 i0, basisLM F2 i1, basisLM F2 i2, basisLM F2 i3]

lemma term4_apply (i0 i1 i2 i3 : Fin 4) (a b c d : M2 F2) :
    term4 i0 i1 i2 i3 ![a, b, c, d] =
      basisLM F2 i0 a * basisLM F2 i1 b * basisLM F2 i2 c * basisLM F2 i3 d := by
  rw [term4, linProd4_apply]
  rfl

lemma basisLM_zero_apply (a : M2 F2) : basisLM F2 0 a = hA a := rfl
lemma basisLM_one_apply (a : M2 F2) : basisLM F2 1 a = xA a := rfl
lemma basisLM_two_apply (a : M2 F2) : basisLM F2 2 a = yA a := rfl

noncomputable def phi0f : WGen F2 4 :=
  term4 0 0 1 2 + term4 0 0 2 1
  + term4 0 1 0 2 + term4 0 2 0 1
  + term4 0 1 2 0 + term4 0 2 1 0
  + term4 1 0 0 2 + term4 2 0 0 1
  + term4 1 0 2 0 + term4 2 0 1 0
  + term4 1 2 0 0 + term4 2 1 0 0

noncomputable def phi1f : WGen F2 4 :=
  term4 1 0 0 0 + term4 0 1 0 0 + term4 0 0 1 0 + term4 0 0 0 1

noncomputable def phi2f : WGen F2 4 :=
  term4 2 0 0 0 + term4 0 2 0 0 + term4 0 0 2 0 + term4 0 0 0 2

noncomputable def W1f : WGen F2 4 :=
  term4 0 0 1 2 + term4 0 0 2 1 + term4 1 2 0 0 + term4 2 1 0 0

noncomputable def W2f : WGen F2 4 :=
  term4 0 1 0 2 + term4 0 2 0 1 + term4 1 0 2 0 + term4 2 0 1 0

noncomputable def W3f : WGen F2 4 :=
  term4 0 1 2 0 + term4 0 2 1 0 + term4 1 0 2 0
  + term4 1 2 0 0 + term4 2 0 1 0 + term4 2 1 0 0

lemma phi0f_apply (a b c d : M2 F2) :
    phi0f ![a, b, c, d] = F0hxy a b c d := by
  simp only [phi0f, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply, F0hxy]
  ring_nf

lemma phi1f_apply (a b c d : M2 F2) :
    phi1f ![a, b, c, d] = F1hxy a b c d := by
  simp only [phi1f, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply, F1hxy]
  ring_nf

lemma phi2f_apply (a b c d : M2 F2) :
    phi2f ![a, b, c, d] = F2hxy a b c d := by
  simp only [phi2f, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply, F2hxy]
  ring_nf

lemma W1f_apply (a b c d : M2 F2) :
    W1f ![a, b, c, d] =
      hA a * hA b * (xA c * yA d + xA d * yA c)
        + hA c * hA d * (xA a * yA b + xA b * yA a) := by
  simp only [W1f, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply]
  ring_nf

lemma W2f_apply (a b c d : M2 F2) :
    W2f ![a, b, c, d] =
      hA a * hA c * (xA b * yA d + xA d * yA b)
        + hA b * hA d * (xA a * yA c + xA c * yA a) := by
  simp only [W2f, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply]
  ring_nf

lemma W3f_apply (a b c d : M2 F2) :
    W3f ![a, b, c, d] = hA d * det3hxy a b c := by
  simp only [W3f, det3hxy, add_apply, term4_apply, basisLM_zero_apply,
    basisLM_one_apply, basisLM_two_apply]
  ring_nf

/-! ## Polynomial identities over `F_2` -/

lemma poly_W1 (ha xa ya hb xb yb hc xc yc hd xd yd : F2) :
    (ha * hb * (xc * yd + xd * yc) + hc * hd * (xa * yb + xb * ya))
      = (ha * hb * (xc * yd + xd * yc)
    + ha * hc * (xb * yd + xd * yb)
    + ha * hd * (xb * yc + xc * yb)
    + hb * hc * (xa * yd + xd * ya)
    + hb * hd * (xa * yc + xc * ya)
    + hc * hd * (xa * yb + xb * ya)) * (1 + ha + hb)
        + (xa * hb * hc * hd
    + xb * ha * hc * hd
    + xc * ha * hb * hd
    + xd * ha * hb * hc) * (ya + yb)
        + (ya * hb * hc * hd
    + yb * ha * hc * hd
    + yc * ha * hb * hd
    + yd * ha * hb * hc) * (xa + xb)
        + (ha ^ 2 + ha) * (hb * (xc * yd + yc * xd)
    + xb * (hc * yd + yc * hd)
    + yb * (hc * xd + xc * hd))
        + (hb ^ 2 + hb) * (ha * (xc * yd + yc * xd)
    + xa * (hc * yd + yc * hd)
    + ya * (hc * xd + xc * hd)) := by
  ring_nf
  reduce_mod_char!

lemma poly_W2 (ha xa ya hb xb yb hc xc yc hd xd yd : F2) :
    (ha * hc * (xb * yd + xd * yb) + hb * hd * (xa * yc + xc * ya))
      = (ha * hb * (xc * yd + xd * yc)
    + ha * hc * (xb * yd + xd * yb)
    + ha * hd * (xb * yc + xc * yb)
    + hb * hc * (xa * yd + xd * ya)
    + hb * hd * (xa * yc + xc * ya)
    + hc * hd * (xa * yb + xb * ya)) * (1 + ha + hc)
        + (xa * hb * hc * hd
    + xb * ha * hc * hd
    + xc * ha * hb * hd
    + xd * ha * hb * hc) * (ya + yc)
        + (ya * hb * hc * hd
    + yb * ha * hc * hd
    + yc * ha * hb * hd
    + yd * ha * hb * hc) * (xa + xc)
        + (ha ^ 2 + ha) * (hb * (xc * yd + yc * xd)
    + xb * (hc * yd + yc * hd)
    + yb * (hc * xd + xc * hd))
        + (hc ^ 2 + hc) * (ha * (xb * yd + yb * xd)
    + xa * (hb * yd + yb * hd)
    + ya * (hb * xd + xb * hd)) := by
  ring_nf
  reduce_mod_char!

lemma poly_W3 (ha xa ya hb xb yb hc xc yc hd xd yd : F2) :
    (hd * (ha * (xb * yc + yb * xc) + xa * (hb * yc + yb * hc)
        + ya * (hb * xc + xb * hc)))
      = (ha * hb * (xc * yd + xd * yc)
    + ha * hc * (xb * yd + xd * yb)
    + ha * hd * (xb * yc + xc * yb)
    + hb * hc * (xa * yd + xd * ya)
    + hb * hd * (xa * yc + xc * ya)
    + hc * hd * (xa * yb + xb * ya)) * (ha + hb + hc)
        + (xa * hb * hc * hd
    + xb * ha * hc * hd
    + xc * ha * hb * hd
    + xd * ha * hb * hc) * (ya + yb + yc)
        + (ya * hb * hc * hd
    + yb * ha * hc * hd
    + yc * ha * hb * hd
    + yd * ha * hb * hc) * (xa + xb + xc)
        + (ha ^ 2 + ha) * (hb * (xc * yd + yc * xd)
    + xb * (hc * yd + yc * hd)
    + yb * (hc * xd + xc * hd))
        + (hb ^ 2 + hb) * (ha * (xc * yd + yc * xd)
    + xa * (hc * yd + yc * hd)
    + ya * (hc * xd + xc * hd))
        + (hc ^ 2 + hc) * (ha * (xb * yd + yb * xd)
    + xa * (hb * yd + yb * hd)
    + ya * (hb * xd + xb * hd)) := by
  ring_nf
  reduce_mod_char!

lemma W1f_identity (a b c d : M2 F2) :
    W1f ![a, b, c, d] =
      F0hxy a b c d * (1 + hA a + hA b)
        + F1hxy a b c d * (yA a + yA b)
        + F2hxy a b c d * (xA a + xA b)
        + (hA a ^ 2 + hA a) * det3hxy b c d
        + (hA b ^ 2 + hA b) * det3hxy a c d := by
  rw [W1f_apply]
  simp only [F0hxy, F1hxy, F2hxy, det3hxy]
  exact poly_W1 (hA a) (xA a) (yA a) (hA b) (xA b) (yA b)
    (hA c) (xA c) (yA c) (hA d) (xA d) (yA d)

lemma W2f_identity (a b c d : M2 F2) :
    W2f ![a, b, c, d] =
      F0hxy a b c d * (1 + hA a + hA c)
        + F1hxy a b c d * (yA a + yA c)
        + F2hxy a b c d * (xA a + xA c)
        + (hA a ^ 2 + hA a) * det3hxy b c d
        + (hA c ^ 2 + hA c) * det3hxy a b d := by
  rw [W2f_apply]
  simp only [F0hxy, F1hxy, F2hxy, det3hxy]
  exact poly_W2 (hA a) (xA a) (yA a) (hA b) (xA b) (yA b)
    (hA c) (xA c) (yA c) (hA d) (xA d) (yA d)

lemma W3f_identity (a b c d : M2 F2) :
    W3f ![a, b, c, d] =
      F0hxy a b c d * (hA a + hA b + hA c)
        + F1hxy a b c d * (yA a + yA b + yA c)
        + F2hxy a b c d * (xA a + xA b + xA c)
        + (hA a ^ 2 + hA a) * det3hxy b c d
        + (hA b ^ 2 + hA b) * det3hxy a c d
        + (hA c ^ 2 + hA c) * det3hxy a b d := by
  rw [W3f_apply]
  simp only [F0hxy, F1hxy, F2hxy, det3hxy]
  exact poly_W3 (hA a) (xA a) (yA a) (hA b) (xA b) (yA b)
    (hA c) (xA c) (yA c) (hA d) (xA d) (yA d)

/-! ## Entry vanishing on zeros and vanishing of the witness forms -/

lemma vec4_eq (x : Fin 4 → M2 F2) :
    (![x 0, x 1, x 2, x 3] : Fin 4 → M2 F2) = x := by
  funext s
  fin_cases s <;> rfl

lemma entry00_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) :
    F0hxy (x 0) (x 1) (x 2) (x 3) = 0 := by
  have h := congrArg (fun M : M2 F2 => M 0 0) hx
  rw [evalMap_coeffP4_apply, ← vec4_eq x, ← eval4_eq_evalP4, eval4_s4plus_entry00] at h
  exact h

lemma entry01_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) :
    F1hxy (x 0) (x 1) (x 2) (x 3) = 0 := by
  have h := congrArg (fun M : M2 F2 => M 0 1) hx
  rw [evalMap_coeffP4_apply, ← vec4_eq x, ← eval4_eq_evalP4, eval4_s4plus_entry01] at h
  exact h

lemma entry10_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) :
    F2hxy (x 0) (x 1) (x 2) (x 3) = 0 := by
  have h := congrArg (fun M : M2 F2 => M 1 0) hx
  rw [evalMap_coeffP4_apply, ← vec4_eq x, ← eval4_eq_evalP4, eval4_s4plus_entry10] at h
  exact h

lemma phi0f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : phi0f x = 0 := by
  rw [← vec4_eq x, phi0f_apply]
  exact entry00_eq_zero hx

lemma phi1f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : phi1f x = 0 := by
  rw [← vec4_eq x, phi1f_apply]
  exact entry01_eq_zero hx

lemma phi2f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : phi2f x = 0 := by
  rw [← vec4_eq x, phi2f_apply]
  exact entry10_eq_zero hx

lemma W1f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : W1f x = 0 := by
  have h0 := entry00_eq_zero hx
  have h1 := entry01_eq_zero hx
  have h2 := entry10_eq_zero hx
  rw [← vec4_eq x, W1f_identity, h0, h1, h2]
  have hA' : hA (x 0) ^ 2 + hA (x 0) = 0 := zmod2_sq_add_self _
  have hB' : hA (x 1) ^ 2 + hA (x 1) = 0 := zmod2_sq_add_self _
  simp only [hA', hB', zero_mul, add_zero, zero_add]

lemma W2f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : W2f x = 0 := by
  have h0 := entry00_eq_zero hx
  have h1 := entry01_eq_zero hx
  have h2 := entry10_eq_zero hx
  rw [← vec4_eq x, W2f_identity, h0, h1, h2]
  have hA' : hA (x 0) ^ 2 + hA (x 0) = 0 := zmod2_sq_add_self _
  have hC' : hA (x 2) ^ 2 + hA (x 2) = 0 := zmod2_sq_add_self _
  simp only [hA', hC', zero_mul, add_zero]

lemma W3f_eq_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) : W3f x = 0 := by
  have h0 := entry00_eq_zero hx
  have h1 := entry01_eq_zero hx
  have h2 := entry10_eq_zero hx
  rw [← vec4_eq x, W3f_identity, h0, h1, h2]
  have hA' : hA (x 0) ^ 2 + hA (x 0) = 0 := zmod2_sq_add_self _
  have hB' : hA (x 1) ^ 2 + hA (x 1) = 0 := zmod2_sq_add_self _
  have hC' : hA (x 2) ^ 2 + hA (x 2) = 0 := zmod2_sq_add_self _
  simp only [hA', hB', hC', zero_mul, add_zero]

/-! ## Image rank: `r_f = 3` -/

lemma trace_eval4_s4plus (x : Fin 4 → M2 F2) :
    traceM (eval4 (s4plusCoeff F2) x) = 0 := by
  rw [← vec4_eq x]
  unfold traceM
  rw [eval4_s4plus_entry00, eval4_s4plus_entry11]
  exact CharTwo.add_self_eq_zero _

def mE00 : M2 F2 := !![1, 0; 0, 0]
def mE01 : M2 F2 := !![0, 1; 0, 0]
def mE10 : M2 F2 := !![0, 0; 1, 0]
def mI : M2 F2 := !![1, 0; 0, 1]

lemma eval4_tup_E01 :
    eval4 (s4plusCoeff F2) ![mE01, mE00, mE00, mE00] = mE01 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceEq]
  · rw [eval4_s4plus_entry00]
    norm_num [F0hxy, hA, xA, yA, mE01, mE00]
  · rw [eval4_s4plus_entry01]
    norm_num [F1hxy, hA, xA, mE01, mE00]
  · rw [eval4_s4plus_entry10]
    norm_num [F2hxy, hA, xA, yA, mE01, mE00]
  · rw [eval4_s4plus_entry11]
    norm_num [F0hxy, hA, xA, yA, mE01, mE00]

lemma eval4_tup_E10 :
    eval4 (s4plusCoeff F2) ![mE10, mE00, mE00, mE00] = mE10 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceEq]
  · rw [eval4_s4plus_entry00]
    norm_num [F0hxy, hA, xA, yA, mE10, mE00]
  · rw [eval4_s4plus_entry01]
    norm_num [F1hxy, hA, xA, mE10, mE00]
  · rw [eval4_s4plus_entry10]
    norm_num [F2hxy, hA, xA, yA, mE10, mE00]
  · rw [eval4_s4plus_entry11]
    norm_num [F0hxy, hA, xA, yA, mE10, mE00]

lemma eval4_tup_I :
    eval4 (s4plusCoeff F2) ![mE00, mE00, mE01, mE10] = mI := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceEq]
  · rw [eval4_s4plus_entry00]
    norm_num [F0hxy, hA, xA, yA, mE01, mE10, mE00, mI]
  · rw [eval4_s4plus_entry01]
    norm_num [F1hxy, hA, xA, mE01, mE10, mE00, mI]
  · rw [eval4_s4plus_entry10]
    norm_num [F2hxy, hA, xA, yA, mE01, mE10, mE00, mI]
  · rw [eval4_s4plus_entry11]
    norm_num [F0hxy, hA, xA, yA, mE01, mE10, mE00, mI]

lemma eq_comb_of_trace_zero (M : M2 F2) (h : traceM M = 0) :
    M = M 0 1 • mE01 + M 1 0 • mE10 + M 0 0 • mI := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mE01, mE10, mI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [mE01, mE10, mI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [mE01, mE10, mI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · have hEq : M 0 0 = M 1 1 :=
      (CharTwo.add_eq_zero (R := F2)).mp (by simpa [traceM] using h)
    simp [mE01, mE10, mI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hEq]

theorem rf_s4plus : rf (coeffP4 (s4plusCoeff F2)) = 3 := by
  rw [rf]
  have hrange : Set.range (evalMap (coeffP4 (s4plusCoeff F2))) =
      Set.range (fun x : Fin 4 → M2 F2 => eval4 (s4plusCoeff F2) x) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (evalMap_coeffP4_apply _ x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (evalMap_coeffP4_apply _ x)⟩
  rw [hrange]
  have hspaneq : Submodule.span F2
      (Set.range (fun x : Fin 4 → M2 F2 => eval4 (s4plusCoeff F2) x)) =
      LinearMap.ker (traceLM F2) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, traceLM_apply]
      exact trace_eval4_s4plus x
    · intro M hM
      rw [LinearMap.mem_ker, traceLM_apply] at hM
      rw [eq_comb_of_trace_zero M hM]
      have hmem : ∀ N : M2 F2,
          (∃ x : Fin 4 → M2 F2, eval4 (s4plusCoeff F2) x = N) →
          N ∈ Submodule.span F2 (Set.range (fun x : Fin 4 → M2 F2 =>
            eval4 (s4plusCoeff F2) x)) :=
        fun N h => Submodule.subset_span h
      have h1 : mE01 ∈ Submodule.span F2
          (Set.range (fun x : Fin 4 → M2 F2 => eval4 (s4plusCoeff F2) x)) :=
        hmem _ ⟨![mE01, mE00, mE00, mE00], eval4_tup_E01⟩
      have h2 : mE10 ∈ Submodule.span F2
          (Set.range (fun x : Fin 4 → M2 F2 => eval4 (s4plusCoeff F2) x)) :=
        hmem _ ⟨![mE10, mE00, mE00, mE00], eval4_tup_E10⟩
      have h3 : mI ∈ Submodule.span F2
          (Set.range (fun x : Fin 4 → M2 F2 => eval4 (s4plusCoeff F2) x)) :=
        hmem _ ⟨![mE00, mE00, mE01, mE10], eval4_tup_I⟩
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
        (Submodule.smul_mem _ _ h3)
  rw [hspaneq]
  exact Zpd.FZPDM2.PaperDeg3.finrank_traceKer (F := F2)

/-! ## Explicit 250-tuple triangular certificate for `dim E_f >= 250` -/

def kExtra : Nat := 16
def Zc0 : Fin 250 → Nat := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 5, 5, 6, 5, 1, 1, 1, 5, 9, 1, 9, 4, 4, 1, 1, 2, 2, 9, 2, 1, 3, 9, 5, 9, 9, 2, 11, 5, 9, 2, 1, 6, 4, 2, 9, 13, 2, 13, 9, 9, 9, 2, 4, 1, 4, 1, 2, 1, 4, 9, 2, 6, 11, 2, 1, 2, 2, 13, 4, 2, 4, 2, 1, 1, 4, 4, 2, 9, 4, 2, 9, 6, 2, 6, 2, 4, 2, 2, 9, 4, 5, 2, 1, 4, 4, 4, 1, 9, 2, 1, 9, 2, 3, 11, 1, 2, 13, 11, 2, 2, 2, 13, 9, 4, 13, 13, 9, 9, 1, 4, 5, 4, 9, 5, 9, 2, 9, 9, 4, 8, 4, 5, 2, 9, 9, 1, 9, 4, 1, 9, 9, 2, 6, 4, 9, 4, 9, 4, 2, 9, 9, 2, 1, 2, 9, 1, 1, 13, 4, 9, 9, 9, 2, 2, 6, 2, 8, 4, 4, 9, 1, 9, 9, 4, 4, 4, 9, 4, 1, 4, 4, 1, 8, 2, 11, 4, 9, 9, 11, 2, 2, 1, 9, 4, 9, 3, 4, 2, 1, 4, 13, 5, 1, 2, 9, 1, 1, 4, 1, 9, 8, 1, 1, 4, 1, 13, 4, 4, 9, 9, 1, 2, 4, 1, 1, 1, 9, 2, 3, 4, 9, 4, 1, 9, 1, 4, 1, 9, 1, 1, 2, 4, 9, 1, 1, 2, 2]
def Zc1 : Fin 250 → Nat := ![1, 1, 1, 2, 2, 3, 6, 6, 1, 1, 1, 3, 5, 3, 3, 1, 5, 5, 1, 9, 4, 1, 9, 3, 13, 9, 4, 4, 2, 9, 9, 9, 9, 9, 9, 2, 9, 9, 13, 4, 9, 1, 13, 9, 9, 8, 13, 9, 9, 11, 2, 1, 9, 3, 2, 1, 13, 13, 9, 9, 9, 11, 9, 4, 9, 2, 9, 4, 9, 1, 1, 3, 13, 1, 11, 9, 1, 9, 9, 11, 4, 4, 5, 1, 9, 3, 1, 5, 3, 4, 4, 9, 9, 9, 6, 9, 2, 1, 3, 9, 4, 1, 1, 2, 9, 1, 4, 1, 2, 2, 1, 2, 6, 4, 4, 1, 4, 4, 9, 9, 8, 1, 4, 2, 5, 1, 1, 2, 2, 5, 9, 4, 9, 1, 1, 2, 6, 2, 3, 2, 6, 4, 13, 4, 6, 2, 3, 6, 2, 1, 9, 2, 4, 2, 1, 9, 2, 1, 6, 6, 2, 6, 4, 6, 11, 13, 4, 4, 1, 4, 4, 6, 2, 2, 1, 1, 13, 2, 4, 4, 3, 2, 9, 5, 13, 1, 1, 1, 4, 2, 2, 4, 2, 6, 2, 2, 13, 2, 1, 9, 3, 1, 2, 4, 1, 9, 3, 2, 4, 6, 1, 6, 13, 4, 4, 9, 4, 2, 4, 2, 4, 9, 8, 1, 2, 1, 2, 2, 4, 1, 1, 9, 2, 2, 4, 2, 2, 1, 5, 2, 4, 2, 11, 1, 1, 2, 2, 2, 2, 1]
def Zc2 : Fin 250 → Nat := ![3, 6, 8, 1, 2, 1, 1, 6, 1, 2, 1, 5, 3, 3, 5, 1, 1, 1, 5, 5, 4, 3, 1, 9, 9, 11, 4, 4, 1, 4, 5, 9, 3, 1, 4, 9, 6, 8, 4, 2, 4, 4, 9, 4, 1, 9, 9, 8, 1, 9, 1, 9, 9, 2, 13, 9, 2, 2, 9, 2, 9, 2, 3, 11, 2, 2, 2, 9, 1, 2, 1, 1, 4, 2, 2, 9, 1, 2, 5, 1, 1, 4, 9, 11, 1, 1, 4, 4, 4, 8, 13, 9, 1, 2, 4, 6, 11, 4, 2, 9, 13, 2, 2, 1, 1, 9, 1, 9, 11, 2, 1, 2, 1, 1, 9, 3, 4, 4, 9, 2, 9, 2, 11, 9, 2, 8, 9, 9, 4, 4, 2, 9, 2, 2, 9, 4, 1, 5, 4, 1, 2, 2, 2, 2, 4, 4, 4, 4, 5, 5, 3, 9, 2, 13, 2, 1, 6, 6, 9, 1, 4, 1, 13, 9, 9, 4, 2, 1, 4, 2, 3, 1, 1, 2, 1, 4, 4, 9, 1, 5, 2, 8, 1, 4, 2, 9, 9, 4, 6, 6, 3, 9, 8, 2, 8, 9, 1, 13, 9, 4, 2, 9, 9, 1, 9, 1, 1, 2, 6, 2, 13, 9, 2, 9, 8, 2, 9, 9, 4, 4, 1, 2, 4, 4, 2, 5, 9, 4, 1, 4, 9, 4, 4, 9, 9, 5, 11, 1, 1, 2, 4, 4, 4, 1, 2, 9, 13, 2, 2, 9]
def Zc3 : Fin 250 → Nat := ![3, 6, 8, 9, 1, 3, 6, 1, 9, 1, 3, 5, 5, 5, 3, 6, 1, 5, 5, 1, 2, 4, 3, 4, 2, 1, 5, 8, 8, 4, 1, 8, 1, 1, 2, 9, 4, 4, 2, 4, 2, 5, 2, 2, 1, 9, 1, 9, 2, 4, 2, 11, 13, 2, 4, 1, 2, 1, 1, 11, 2, 4, 1, 1, 2, 4, 5, 3, 6, 5, 4, 9, 1, 11, 4, 9, 8, 3, 1, 2, 6, 5, 2, 1, 9, 9, 2, 4, 2, 9, 1, 2, 6, 9, 2, 4, 2, 8, 4, 4, 2, 2, 11, 2, 9, 1, 9, 3, 2, 1, 2, 13, 4, 4, 1, 9, 13, 4, 4, 5, 1, 2, 9, 2, 4, 1, 9, 6, 13, 1, 11, 3, 9, 4, 2, 5, 9, 4, 4, 5, 9, 2, 1, 5, 1, 2, 1, 2, 4, 1, 1, 8, 6, 9, 8, 4, 1, 9, 2, 9, 1, 9, 9, 9, 4, 9, 2, 2, 4, 4, 2, 4, 8, 13, 1, 11, 4, 1, 13, 2, 9, 2, 5, 4, 4, 9, 9, 9, 2, 1, 9, 4, 9, 9, 9, 13, 1, 1, 2, 9, 9, 13, 4, 1, 4, 9, 2, 11, 9, 9, 4, 9, 9, 4, 4, 4, 6, 8, 2, 9, 5, 9, 9, 9, 8, 4, 4, 4, 4, 9, 4, 9, 2, 8, 2, 2, 9, 9, 4, 3, 2, 2, 9, 2, 9, 9, 9, 11, 11, 2]
def pivT : Fin 234 → Fin 256 := ![⟨2, by norm_num⟩, ⟨8, by norm_num⟩, ⟨128, by norm_num⟩, ⟨44, by norm_num⟩, ⟨104, by norm_num⟩, ⟨147, by norm_num⟩, ⟨76, by norm_num⟩, ⟨179, by norm_num⟩, ⟨126, by norm_num⟩, ⟨62, by norm_num⟩, ⟨168, by norm_num⟩, ⟨40, by norm_num⟩, ⟨5, by norm_num⟩, ⟨173, by norm_num⟩, ⟨47, by norm_num⟩, ⟨253, by norm_num⟩, ⟨28, by norm_num⟩, ⟨12, by norm_num⟩, ⟨111, by norm_num⟩, ⟨246, by norm_num⟩, ⟨175, by norm_num⟩, ⟨143, by norm_num⟩, ⟨109, by norm_num⟩, ⟨153, by norm_num⟩, ⟨110, by norm_num⟩, ⟨163, by norm_num⟩, ⟨125, by norm_num⟩, ⟨108, by norm_num⟩, ⟨13, by norm_num⟩, ⟨254, by norm_num⟩, ⟨61, by norm_num⟩, ⟨207, by norm_num⟩, ⟨79, by norm_num⟩, ⟨189, by norm_num⟩, ⟨70, by norm_num⟩, ⟨115, by norm_num⟩, ⟨255, by norm_num⟩, ⟨83, by norm_num⟩, ⟨181, by norm_num⟩, ⟨50, by norm_num⟩, ⟨92, by norm_num⟩, ⟨26, by norm_num⟩, ⟨60, by norm_num⟩, ⟨221, by norm_num⟩, ⟨124, by norm_num⟩, ⟨158, by norm_num⟩, ⟨15, by norm_num⟩, ⟨25, by norm_num⟩, ⟨93, by norm_num⟩, ⟨151, by norm_num⟩, ⟨29, by norm_num⟩, ⟨56, by norm_num⟩, ⟨141, by norm_num⟩, ⟨145, by norm_num⟩, ⟨131, by norm_num⟩, ⟨194, by norm_num⟩, ⟨45, by norm_num⟩, ⟨82, by norm_num⟩, ⟨157, by norm_num⟩, ⟨252, by norm_num⟩, ⟨0, by norm_num⟩, ⟨94, by norm_num⟩, ⟨46, by norm_num⟩, ⟨77, by norm_num⟩, ⟨139, by norm_num⟩, ⟨42, by norm_num⟩, ⟨121, by norm_num⟩, ⟨19, by norm_num⟩, ⟨206, by norm_num⟩, ⟨193, by norm_num⟩, ⟨97, by norm_num⟩, ⟨169, by norm_num⟩, ⟨98, by norm_num⟩, ⟨249, by norm_num⟩, ⟨57, by norm_num⟩, ⟨127, by norm_num⟩, ⟨78, by norm_num⟩, ⟨222, by norm_num⟩, ⟨105, by norm_num⟩, ⟨172, by norm_num⟩, ⟨86, by norm_num⟩, ⟨226, by norm_num⟩, ⟨150, by norm_num⟩, ⟨188, by norm_num⟩, ⟨123, by norm_num⟩, ⟨81, by norm_num⟩, ⟨208, by norm_num⟩, ⟨71, by norm_num⟩, ⟨205, by norm_num⟩, ⟨49, by norm_num⟩, ⟨201, by norm_num⟩, ⟨48, by norm_num⟩, ⟨117, by norm_num⟩, ⟨22, by norm_num⟩, ⟨67, by norm_num⟩, ⟨149, by norm_num⟩, ⟨133, by norm_num⟩, ⟨137, by norm_num⟩, ⟨59, by norm_num⟩, ⟨195, by norm_num⟩, ⟨234, by norm_num⟩, ⟨171, by norm_num⟩, ⟨190, by norm_num⟩, ⟨159, by norm_num⟩, ⟨63, by norm_num⟩, ⟨80, by norm_num⟩, ⟨250, by norm_num⟩, ⟨118, by norm_num⟩, ⟨154, by norm_num⟩, ⟨51, by norm_num⟩, ⟨242, by norm_num⟩, ⟨119, by norm_num⟩, ⟨229, by norm_num⟩, ⟨43, by norm_num⟩, ⟨95, by norm_num⟩, ⟨58, by norm_num⟩, ⟨220, by norm_num⟩, ⟨146, by norm_num⟩, ⟨114, by norm_num⟩, ⟨165, by norm_num⟩, ⟨203, by norm_num⟩, ⟨167, by norm_num⟩, ⟨160, by norm_num⟩, ⟨135, by norm_num⟩, ⟨218, by norm_num⟩, ⟨88, by norm_num⟩, ⟨31, by norm_num⟩, ⟨27, by norm_num⟩, ⟨41, by norm_num⟩, ⟨101, by norm_num⟩, ⟨34, by norm_num⟩, ⟨103, by norm_num⟩, ⟨166, by norm_num⟩, ⟨35, by norm_num⟩, ⟨30, by norm_num⟩, ⟨53, by norm_num⟩, ⟨91, by norm_num⟩, ⟨231, by norm_num⟩, ⟨17, by norm_num⟩, ⟨140, by norm_num⟩, ⟨37, by norm_num⟩, ⟨211, by norm_num⟩, ⟨120, by norm_num⟩, ⟨200, by norm_num⟩, ⟨38, by norm_num⟩, ⟨198, by norm_num⟩, ⟨235, by norm_num⟩, ⟨251, by norm_num⟩, ⟨191, by norm_num⟩, ⟨233, by norm_num⟩, ⟨89, by norm_num⟩, ⟨73, by norm_num⟩, ⟨161, by norm_num⟩, ⟨155, by norm_num⟩, ⟨74, by norm_num⟩, ⟨134, by norm_num⟩, ⟨7, by norm_num⟩, ⟨148, by norm_num⟩, ⟨3, by norm_num⟩, ⟨99, by norm_num⟩, ⟨174, by norm_num⟩, ⟨54, by norm_num⟩, ⟨202, by norm_num⟩, ⟨75, by norm_num⟩, ⟨214, by norm_num⟩, ⟨116, by norm_num⟩, ⟨142, by norm_num⟩, ⟨170, by norm_num⟩, ⟨152, by norm_num⟩, ⟨243, by norm_num⟩, ⟨241, by norm_num⟩, ⟨225, by norm_num⟩, ⟨90, by norm_num⟩, ⟨23, by norm_num⟩, ⟨199, by norm_num⟩, ⟨185, by norm_num⟩, ⟨197, by norm_num⟩, ⟨217, by norm_num⟩, ⟨196, by norm_num⟩, ⟨183, by norm_num⟩, ⟨14, by norm_num⟩, ⟨39, by norm_num⟩, ⟨112, by norm_num⟩, ⟨238, by norm_num⟩, ⟨209, by norm_num⟩, ⟨240, by norm_num⟩, ⟨182, by norm_num⟩, ⟨11, by norm_num⟩, ⟨176, by norm_num⟩, ⟨204, by norm_num⟩, ⟨69, by norm_num⟩, ⟨87, by norm_num⟩, ⟨232, by norm_num⟩, ⟨216, by norm_num⟩, ⟨178, by norm_num⟩, ⟨248, by norm_num⟩, ⟨219, by norm_num⟩, ⟨187, by norm_num⟩, ⟨184, by norm_num⟩, ⟨156, by norm_num⟩, ⟨186, by norm_num⟩, ⟨52, by norm_num⟩, ⟨106, by norm_num⟩, ⟨230, by norm_num⟩, ⟨10, by norm_num⟩, ⟨223, by norm_num⟩, ⟨239, by norm_num⟩, ⟨224, by norm_num⟩, ⟨21, by norm_num⟩, ⟨162, by norm_num⟩, ⟨180, by norm_num⟩, ⟨164, by norm_num⟩, ⟨136, by norm_num⟩, ⟨227, by norm_num⟩, ⟨177, by norm_num⟩, ⟨237, by norm_num⟩, ⟨102, by norm_num⟩, ⟨55, by norm_num⟩, ⟨122, by norm_num⟩, ⟨68, by norm_num⟩, ⟨215, by norm_num⟩, ⟨192, by norm_num⟩, ⟨138, by norm_num⟩, ⟨20, by norm_num⟩, ⟨107, by norm_num⟩, ⟨100, by norm_num⟩, ⟨236, by norm_num⟩, ⟨65, by norm_num⟩, ⟨210, by norm_num⟩, ⟨247, by norm_num⟩, ⟨228, by norm_num⟩, ⟨84, by norm_num⟩, ⟨85, by norm_num⟩, ⟨113, by norm_num⟩]
def extraSupp : Fin 16 → List (Fin 256) := ![
  [⟨9, by norm_num⟩, ⟨16, by norm_num⟩, ⟨33, by norm_num⟩, ⟨72, by norm_num⟩, ⟨132, by norm_num⟩],
  [⟨16, by norm_num⟩, ⟨144, by norm_num⟩],
  [⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨26, by norm_num⟩, ⟨28, by norm_num⟩, ⟨30, by norm_num⟩, ⟨32, by norm_num⟩, ⟨33, by norm_num⟩, ⟨42, by norm_num⟩, ⟨44, by norm_num⟩, ⟨46, by norm_num⟩, ⟨62, by norm_num⟩, ⟨76, by norm_num⟩, ⟨78, by norm_num⟩, ⟨79, by norm_num⟩, ⟨93, by norm_num⟩, ⟨94, by norm_num⟩, ⟨96, by norm_num⟩, ⟨115, by norm_num⟩, ⟨128, by norm_num⟩, ⟨129, by norm_num⟩, ⟨130, by norm_num⟩, ⟨131, by norm_num⟩, ⟨134, by norm_num⟩, ⟨138, by norm_num⟩, ⟨142, by norm_num⟩, ⟨144, by norm_num⟩, ⟨147, by norm_num⟩, ⟨162, by norm_num⟩, ⟨166, by norm_num⟩, ⟨170, by norm_num⟩, ⟨171, by norm_num⟩, ⟨174, by norm_num⟩, ⟨176, by norm_num⟩, ⟨178, by norm_num⟩, ⟨194, by norm_num⟩, ⟨198, by norm_num⟩, ⟨202, by norm_num⟩, ⟨221, by norm_num⟩, ⟨234, by norm_num⟩, ⟨240, by norm_num⟩, ⟨242, by norm_num⟩, ⟨243, by norm_num⟩, ⟨254, by norm_num⟩],
  [⟨52, by norm_num⟩, ⟨196, by norm_num⟩, ⟨200, by norm_num⟩, ⟨228, by norm_num⟩, ⟨233, by norm_num⟩, ⟨236, by norm_num⟩, ⟨237, by norm_num⟩, ⟨244, by norm_num⟩, ⟨246, by norm_num⟩, ⟨248, by norm_num⟩],
  [⟨20, by norm_num⟩, ⟨40, by norm_num⟩, ⟨84, by norm_num⟩, ⟨148, by norm_num⟩, ⟨168, by norm_num⟩, ⟨212, by norm_num⟩, ⟨216, by norm_num⟩, ⟨232, by norm_num⟩],
  [⟨4, by norm_num⟩, ⟨72, by norm_num⟩, ⟨96, by norm_num⟩, ⟨132, by norm_num⟩],
  [⟨72, by norm_num⟩],
  [⟨33, by norm_num⟩, ⟨36, by norm_num⟩, ⟨96, by norm_num⟩],
  [⟨5, by norm_num⟩, ⟨36, by norm_num⟩, ⟨53, by norm_num⟩, ⟨96, by norm_num⟩, ⟨193, by norm_num⟩, ⟨197, by norm_num⟩, ⟨245, by norm_num⟩],
  [⟨17, by norm_num⟩, ⟨21, by norm_num⟩, ⟨25, by norm_num⟩, ⟨29, by norm_num⟩, ⟨36, by norm_num⟩, ⟨37, by norm_num⟩, ⟨41, by norm_num⟩, ⟨45, by norm_num⟩, ⟨57, by norm_num⟩, ⟨61, by norm_num⟩, ⟨85, by norm_num⟩, ⟨96, by norm_num⟩, ⟨117, by norm_num⟩, ⟨132, by norm_num⟩, ⟨144, by norm_num⟩, ⟨145, by norm_num⟩, ⟨149, by norm_num⟩, ⟨151, by norm_num⟩, ⟨157, by norm_num⟩, ⟨165, by norm_num⟩, ⟨181, by norm_num⟩, ⟨189, by norm_num⟩, ⟨209, by norm_num⟩, ⟨213, by norm_num⟩, ⟨217, by norm_num⟩, ⟨229, by norm_num⟩, ⟨253, by norm_num⟩],
  [⟨64, by norm_num⟩, ⟨96, by norm_num⟩],
  [⟨36, by norm_num⟩, ⟨96, by norm_num⟩],
  [⟨132, by norm_num⟩, ⟨144, by norm_num⟩],
  [⟨144, by norm_num⟩],
  [⟨96, by norm_num⟩],
  [⟨129, by norm_num⟩]]


def Zcodes (i : Fin 250) (s : Fin 4) : Nat :=
  match s with
  | ⟨0, _⟩ => Zc0 i
  | ⟨1, _⟩ => Zc1 i
  | ⟨2, _⟩ => Zc2 i
  | _ => Zc3 i

def Z4codes (i : Fin 250) : Fin 4 → Nat := fun s => Zcodes i s

def Ztuple (i : Fin 250) : Fin 4 → M2 F2 :=
  fun s => matBits (F := F2) (matOfCode (Zcodes i s))

def s4bits : Fin 24 → Bool :=
  ![true, false, false, true, true, false, false, true,
    true, false, false, true, true, false, false, true,
    true, false, false, true, true, false, false, true]

lemma coeffOfBits4_s4bits :
    coeffOfBits4 (F := F2) s4bits = s4plusCoeff F2 := by
  funext j
  fin_cases j <;> rfl

def isZeroBM (b : BitMat) : Bool :=
  (!(b 0 0) && !(b 0 1)) && (!(b 1 0) && !(b 1 1))

lemma isZeroBM_eq_true {b : BitMat} (h : isZeroBM b = true) : b = zeroBit := by
  have hA : (!(b 0 0) && !(b 0 1)) = true := ((Bool.and_eq_true _ _).mp h).1
  have hB : (!(b 1 0) && !(b 1 1)) = true := ((Bool.and_eq_true _ _).mp h).2
  have h00 : b 0 0 = false := by
    have h1 := ((Bool.and_eq_true _ _).mp hA).1
    cases hb : b 0 0 <;> simp_all
  have h01 : b 0 1 = false := by
    have h1 := ((Bool.and_eq_true _ _).mp hA).2
    cases hb : b 0 1 <;> simp_all
  have h10 : b 1 0 = false := by
    have h1 := ((Bool.and_eq_true _ _).mp hB).1
    cases hb : b 1 0 <;> simp_all
  have h11 : b 1 1 = false := by
    have h1 := ((Bool.and_eq_true _ _).mp hB).2
    cases hb : b 1 1 <;> simp_all
  funext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

def zeroCheck250 : Bool :=
  allFin 250 fun i =>
    isZeroBM (evalBit4 s4bits (Z4 (Zc0 i) (Zc1 i) (Zc2 i) (Zc3 i)))

lemma zeroCheck250_true : zeroCheck250 = true := by rfl

lemma evalMap_Z_eq_zero (i : Fin 250) :
    evalMap (coeffP4 (s4plusCoeff F2)) (Ztuple i) = 0 := by
  have hbit : evalBit4 s4bits (Z4 (Zc0 i) (Zc1 i) (Zc2 i) (Zc3 i)) = zeroBit :=
    isZeroBM_eq_true (allFin_spec zeroCheck250_true i)
  have h1 := evalP4_coeffOfBits4 (F := F2) s4bits
    (Z4 (Zc0 i) (Zc1 i) (Zc2 i) (Zc3 i))
  rw [coeffOfBits4_s4bits, hbit, matBits_zeroBit] at h1
  rw [evalMap_coeffP4_apply]
  have hZ : (fun s => matBits (F := F2)
      (Z4 (Zc0 i) (Zc1 i) (Zc2 i) (Zc3 i) s)) = Ztuple i := by
    funext s
    fin_cases s <;> rfl
  rw [← hZ]
  exact h1

/-! ### Auxiliary forms from sparse coordinate supports -/

noncomputable def formOfSupp : List (Fin 256) → WGen F2 4
  | [] => 0
  | q :: qs => coordForm4 (F := F2) q + formOfSupp qs

lemma formOfSupp_apply (l : List (Fin 256)) (x : Fin 4 → M2 F2) :
    formOfSupp l x = (l.map fun q => coordForm4 (F := F2) q x).sum := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
      simp only [formOfSupp, List.map_cons, List.sum_cons, add_apply, ih]

def bitListXor (l : List Bool) : Bool := l.foldr Bool.xor false

lemma bitF_list_sum (l : List Bool) :
    ((l.map (bitF (F := F2))).sum) = bitF (F := F2) (bitListXor l) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, bitListXor, List.foldr_cons, ih, bitF_add]

def suppBit (supp : List (Fin 256)) (z : Fin 4 → Nat) : Bool :=
  bitListXor (supp.map fun q => coordBit4 q z)

lemma formOfSupp_apply_coded (supp : List (Fin 256)) (z : Fin 4 → Nat) :
    formOfSupp supp (fun s => matBits (F := F2) (matOfCode (z s))) =
      bitF (F := F2) (suppBit supp z) := by
  rw [formOfSupp_apply]
  have hmap : (supp.map fun q : Fin 256 =>
      coordForm4 (F := F2) q (fun s => matBits (F := F2) (matOfCode (z s)))) =
      supp.map (fun q => bitF (F := F2) (coordBit4 q z)) := by
    apply List.map_congr_left
    intro q _
    exact coordForm4_apply_matBits q z
  rw [hmap]
  have h2 := bitF_list_sum (l := supp.map fun q => coordBit4 q z)
  simpa only [suppBit, Function.comp_def, List.map_map] using h2

def formSupp (j : Fin 250) : List (Fin 256) :=
  if h : j.val < 16 then extraSupp ⟨j.val, h⟩
  else [pivT ⟨j.val - 16, by have := j.isLt; omega⟩]

def formBit (j : Fin 250) (z : Fin 4 → Nat) : Bool :=
  suppBit (formSupp j) z

def triCheck : Bool :=
  allFin 250 fun i => allFin 250 fun j =>
    if j.val < i.val then !(formBit j (Zcodes i))
    else if j.val = i.val then formBit j (Zcodes i)
    else true

lemma triCheck_true : triCheck = true := by rfl

lemma formBit_diag (j : Fin 250) : formBit j (Zcodes j) = true := by
  have h := allFin_spec (allFin_spec triCheck_true j) j
  simpa only [lt_irrefl, if_false, if_true] using h

lemma formBit_off (j i : Fin 250) (hji : j.val < i.val) :
    formBit j (Zcodes i) = false := by
  have h := allFin_spec (allFin_spec triCheck_true i) j
  rw [if_pos hji] at h
  exact Bool.eq_false_of_not_eq_true' h

noncomputable def psi (j : Fin 250) : WGen F2 4 :=
  formOfSupp (formSupp j)

lemma psi_eval_Ztuple (j i : Fin 250) :
    psi j (Ztuple i) = bitF (F := F2) (formBit j (Zcodes i)) := by
  have hZ : Ztuple i = fun s => matBits (F := F2) (matOfCode (Zcodes i s)) := rfl
  rw [hZ]
  exact formOfSupp_apply_coded (formSupp j) (Zcodes i)

lemma psi_diag (j : Fin 250) : psi j (Ztuple j) = 1 := by
  rw [psi_eval_Ztuple, formBit_diag j]
  rfl

lemma psi_off (j i : Fin 250) (hji : j.val < i.val) :
    psi j (Ztuple i) = 0 := by
  rw [psi_eval_Ztuple, formBit_off j i hji]
  rfl

lemma linearIndependent_evAt_of_triangular {N : ℕ}
    (Z : Fin N → Fin 4 → M2 F2) (ψ : Fin N → WGen F2 4)
    (hdiag : ∀ i, ψ i (Z i) = 1)
    (htri : ∀ i j, j < i → ψ j (Z i) = 0) :
    LinearIndependent F2 (fun i : Fin N => evAt (Z i)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval : ∀ l : Fin N,
      ∑ i ∈ s, g i * ψ l (Z i) = 0 := by
    intro l
    have h : (∑ i ∈ s, g i • evAt (Z i)) (ψ l) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F2 (WGen F2 4) => Φ (ψ l)) hg
    simpa [evAt_apply] using h
  have H : ∀ n : ℕ, ∀ l : Fin N, l.val < n → l ∈ s → g l = 0 := by
    intro n
    induction n with
    | zero =>
        intro l hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro l hlt hl
        have hcollapse : ∑ i ∈ s, g i * ψ l (Z i) = g l := by
          rw [Finset.sum_eq_single l]
          · rw [hdiag l]
            simp only [mul_one]
          · intro b hb hbl
            by_cases hltb : b.val < l.val
            · have hbn : b.val < n :=
                Nat.lt_of_lt_of_le hltb (Nat.le_of_lt_succ hlt)
              rw [ih b hbn hb]
              simp only [zero_mul]
            · have hle : l.val ≤ b.val := Nat.le_of_not_lt hltb
              have hne : l.val ≠ b.val := by
                intro hEq
                apply hbl
                exact Fin.ext hEq.symm
              have hltl : l < b := Nat.lt_of_le_of_ne hle hne
              rw [htri b l hltl]
              simp only [mul_zero]
          · intro hnot
            exact absurd hl hnot
        have hl' := heval l
        rw [hcollapse] at hl'
        exact hl'
  exact H (j.val + 1) j (Nat.lt_succ_self _) hj

lemma linearIndependent_evAt_Z :
    LinearIndependent F2 (fun i : Fin 250 => evAt (Ztuple i)) :=
  linearIndependent_evAt_of_triangular Ztuple psi psi_diag
    (fun i j hij => psi_off j i hij)

lemma evAt_Z_mem_Ef (i : Fin 250) :
    evAt (Ztuple i) ∈ Ef (coeffP4 (s4plusCoeff F2)) :=
  Submodule.subset_span ⟨⟨Ztuple i, evalMap_Z_eq_zero i⟩, rfl⟩

/-! ## The six forms and linear independence -/

noncomputable def sixForms : Fin 6 → WGen F2 4 :=
  ![phi0f, phi1f, phi2f, W1f, W2f, W3f]

lemma sixForms_zero {x : Fin 4 → M2 F2}
    (hx : evalMap (coeffP4 (s4plusCoeff F2)) x = 0) :
    ∀ j : Fin 6, sixForms j x = 0 := by
  intro j
  fin_cases j
  · exact phi0f_eq_zero hx
  · exact phi1f_eq_zero hx
  · exact phi2f_eq_zero hx
  · exact W1f_eq_zero hx
  · exact W2f_eq_zero hx
  · exact W3f_eq_zero hx

def X0 : Fin 4 → M2 F2 := ![mE01, mE00, mE00, mE10]
def X1 : Fin 4 → M2 F2 := ![mE00, mE00, mE00, mE01]
def X2 : Fin 4 → M2 F2 := ![mE00, mE00, mE00, mE10]
def X3 : Fin 4 → M2 F2 := ![mE00, mE00, mE01, mE10]
def X4 : Fin 4 → M2 F2 := ![mE00, mE01, mE00, mE10]
def X5 : Fin 4 → M2 F2 := ![mE00, mE01, mE10, mE00]

def Xpt : Fin 6 → Fin 4 → M2 F2 := ![X0, X1, X2, X3, X4, X5]

lemma eval_phi_forms (a b c d : M2 F2) :
    phi0f ![a, b, c, d] = F0hxy a b c d ∧
    phi1f ![a, b, c, d] = F1hxy a b c d ∧
    phi2f ![a, b, c, d] = F2hxy a b c d :=
  ⟨phi0f_apply a b c d, phi1f_apply a b c d, phi2f_apply a b c d⟩

lemma sixForms_X0_0 : sixForms 0 X0 = (1 : F2) := by
  change phi0f ![mE01, mE00, mE00, mE10] = (1 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X0_1 : sixForms 1 X0 = (0 : F2) := by
  change phi1f ![mE01, mE00, mE00, mE10] = (0 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X0_2 : sixForms 2 X0 = (0 : F2) := by
  change phi2f ![mE01, mE00, mE00, mE10] = (0 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X0_3 : sixForms 3 X0 = (0 : F2) := by
  change W1f ![mE01, mE00, mE00, mE10] = (0 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X0_4 : sixForms 4 X0 = (0 : F2) := by
  change W2f ![mE01, mE00, mE00, mE10] = (0 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X0_5 : sixForms 5 X0 = (0 : F2) := by
  change W3f ![mE01, mE00, mE00, mE10] = (0 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X1_0 : sixForms 0 X1 = (0 : F2) := by
  change phi0f ![mE00, mE00, mE00, mE01] = (0 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X1_1 : sixForms 1 X1 = (1 : F2) := by
  change phi1f ![mE00, mE00, mE00, mE01] = (1 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X1_2 : sixForms 2 X1 = (0 : F2) := by
  change phi2f ![mE00, mE00, mE00, mE01] = (0 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X1_3 : sixForms 3 X1 = (0 : F2) := by
  change W1f ![mE00, mE00, mE00, mE01] = (0 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X1_4 : sixForms 4 X1 = (0 : F2) := by
  change W2f ![mE00, mE00, mE00, mE01] = (0 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X1_5 : sixForms 5 X1 = (0 : F2) := by
  change W3f ![mE00, mE00, mE00, mE01] = (0 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X2_0 : sixForms 0 X2 = (0 : F2) := by
  change phi0f ![mE00, mE00, mE00, mE10] = (0 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X2_1 : sixForms 1 X2 = (0 : F2) := by
  change phi1f ![mE00, mE00, mE00, mE10] = (0 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X2_2 : sixForms 2 X2 = (1 : F2) := by
  change phi2f ![mE00, mE00, mE00, mE10] = (1 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X2_3 : sixForms 3 X2 = (0 : F2) := by
  change W1f ![mE00, mE00, mE00, mE10] = (0 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X2_4 : sixForms 4 X2 = (0 : F2) := by
  change W2f ![mE00, mE00, mE00, mE10] = (0 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X2_5 : sixForms 5 X2 = (0 : F2) := by
  change W3f ![mE00, mE00, mE00, mE10] = (0 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X3_0 : sixForms 0 X3 = (1 : F2) := by
  change phi0f ![mE00, mE00, mE01, mE10] = (1 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X3_1 : sixForms 1 X3 = (0 : F2) := by
  change phi1f ![mE00, mE00, mE01, mE10] = (0 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X3_2 : sixForms 2 X3 = (0 : F2) := by
  change phi2f ![mE00, mE00, mE01, mE10] = (0 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X3_3 : sixForms 3 X3 = (1 : F2) := by
  change W1f ![mE00, mE00, mE01, mE10] = (1 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X3_4 : sixForms 4 X3 = (0 : F2) := by
  change W2f ![mE00, mE00, mE01, mE10] = (0 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X3_5 : sixForms 5 X3 = (0 : F2) := by
  change W3f ![mE00, mE00, mE01, mE10] = (0 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X4_0 : sixForms 0 X4 = (1 : F2) := by
  change phi0f ![mE00, mE01, mE00, mE10] = (1 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X4_1 : sixForms 1 X4 = (0 : F2) := by
  change phi1f ![mE00, mE01, mE00, mE10] = (0 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X4_2 : sixForms 2 X4 = (0 : F2) := by
  change phi2f ![mE00, mE01, mE00, mE10] = (0 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X4_3 : sixForms 3 X4 = (0 : F2) := by
  change W1f ![mE00, mE01, mE00, mE10] = (0 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X4_4 : sixForms 4 X4 = (1 : F2) := by
  change W2f ![mE00, mE01, mE00, mE10] = (1 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X4_5 : sixForms 5 X4 = (0 : F2) := by
  change W3f ![mE00, mE01, mE00, mE10] = (0 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X5_0 : sixForms 0 X5 = (1 : F2) := by
  change phi0f ![mE00, mE01, mE10, mE00] = (1 : F2)
  rw [phi0f_apply]
  norm_num [F0hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X5_1 : sixForms 1 X5 = (0 : F2) := by
  change phi1f ![mE00, mE01, mE10, mE00] = (0 : F2)
  rw [phi1f_apply]
  norm_num [F1hxy, hA, xA, mE01, mE00, mE10]

lemma sixForms_X5_2 : sixForms 2 X5 = (0 : F2) := by
  change phi2f ![mE00, mE01, mE10, mE00] = (0 : F2)
  rw [phi2f_apply]
  norm_num [F2hxy, hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X5_3 : sixForms 3 X5 = (0 : F2) := by
  change W1f ![mE00, mE01, mE10, mE00] = (0 : F2)
  rw [W1f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X5_4 : sixForms 4 X5 = (0 : F2) := by
  change W2f ![mE00, mE01, mE10, mE00] = (0 : F2)
  rw [W2f_apply]
  norm_num [hA, xA, yA, mE01, mE00, mE10]

lemma sixForms_X5_5 : sixForms 5 X5 = (1 : F2) := by
  change W3f ![mE00, mE01, mE10, mE00] = (1 : F2)
  rw [W3f_apply]
  norm_num [det3hxy, hA, xA, yA, mE01, mE00, mE10]


lemma linearIndependent_sixForms : LinearIndependent F2 sixForms := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hEval : ∀ k : Fin 6, ∑ j : Fin 6, g j * sixForms j (Xpt k) = 0 := by
    intro k
    have h : (∑ j : Fin 6, g j • sixForms j) (Xpt k) = 0 := by
      simpa using congrArg (fun φ : WGen F2 4 => φ (Xpt k)) hg
    simpa [_root_.smul_apply] using h
  have h0 : g 0 = 0 := by
    have h := hEval 0
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X0 + g 1 * sixForms 1 X0 + g 2 * sixForms 2 X0 +
      g 3 * sixForms 3 X0 + g 4 * sixForms 4 X0 + g 5 * sixForms 5 X0 = 0 at h
    rw [sixForms_X0_0, sixForms_X0_1, sixForms_X0_2, sixForms_X0_3, sixForms_X0_4, sixForms_X0_5] at h
    norm_num at h
    simpa using h
  have h1 : g 1 = 0 := by
    have h := hEval 1
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X1 + g 1 * sixForms 1 X1 + g 2 * sixForms 2 X1 +
      g 3 * sixForms 3 X1 + g 4 * sixForms 4 X1 + g 5 * sixForms 5 X1 = 0 at h
    rw [sixForms_X1_0, sixForms_X1_1, sixForms_X1_2, sixForms_X1_3, sixForms_X1_4, sixForms_X1_5] at h
    norm_num at h
    simpa [h0] using h
  have h2 : g 2 = 0 := by
    have h := hEval 2
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X2 + g 1 * sixForms 1 X2 + g 2 * sixForms 2 X2 +
      g 3 * sixForms 3 X2 + g 4 * sixForms 4 X2 + g 5 * sixForms 5 X2 = 0 at h
    rw [sixForms_X2_0, sixForms_X2_1, sixForms_X2_2, sixForms_X2_3, sixForms_X2_4, sixForms_X2_5] at h
    norm_num at h
    simpa [h0, h1] using h
  have h3 : g 3 = 0 := by
    have h := hEval 3
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X3 + g 1 * sixForms 1 X3 + g 2 * sixForms 2 X3 +
      g 3 * sixForms 3 X3 + g 4 * sixForms 4 X3 + g 5 * sixForms 5 X3 = 0 at h
    rw [sixForms_X3_0, sixForms_X3_1, sixForms_X3_2, sixForms_X3_3, sixForms_X3_4, sixForms_X3_5] at h
    norm_num at h
    simpa [h0, h1, h2] using h
  have h4 : g 4 = 0 := by
    have h := hEval 4
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X4 + g 1 * sixForms 1 X4 + g 2 * sixForms 2 X4 +
      g 3 * sixForms 3 X4 + g 4 * sixForms 4 X4 + g 5 * sixForms 5 X4 = 0 at h
    rw [sixForms_X4_0, sixForms_X4_1, sixForms_X4_2, sixForms_X4_3, sixForms_X4_4, sixForms_X4_5] at h
    norm_num at h
    simpa [h0, h1, h2, h3] using h
  have h5 : g 5 = 0 := by
    have h := hEval 5
    rw [Fin.sum_univ_six] at h
    change g 0 * sixForms 0 X5 + g 1 * sixForms 1 X5 + g 2 * sixForms 2 X5 +
      g 3 * sixForms 3 X5 + g 4 * sixForms 4 X5 + g 5 * sixForms 5 X5 = 0 at h
    rw [sixForms_X5_0, sixForms_X5_1, sixForms_X5_2, sixForms_X5_3, sixForms_X5_4, sixForms_X5_5] at h
    norm_num at h
    simpa [h0, h1, h2, h3, h4] using h
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-! ## Dimension of `E_f` and the final statement -/

theorem finrank_Ef_s4plus :
    finrank F2 (Ef (coeffP4 (s4plusCoeff F2))) = 250 := by
  apply le_antisymm
  · -- upper bound from six independent vanishing forms
    have hle : Ef (coeffP4 (s4plusCoeff F2)) ≤
        (Submodule.span F2 (Set.range sixForms)).dualAnnihilator := by
      rw [Ef, Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      change evAt x ∈ (Submodule.span F2 (Set.range sixForms)).dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      change w x = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        exact sixForms_zero hx j
      · exact zero_apply _
      · intro a b _ _ ha hb
        simp only [add_apply, ha, hb, add_zero]
      · intro c a _ ha
        simp only [_root_.smul_apply, ha, smul_zero]
    have hspan_fin : finrank F2 (Submodule.span F2 (Set.range sixForms)) = 6 := by
      rw [finrank_span_eq_card linearIndependent_sixForms]
      exact Fintype.card_fin 6
    have hann_fin : finrank F2
        (Submodule.span F2 (Set.range sixForms)).dualAnnihilator = 250 := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
        (K := F2) (V := WGen F2 4) (Submodule.span F2 (Set.range sixForms))
      have hW : finrank F2 (WGen F2 4) = 256 := by
        rw [finrank_WGen (F := F2) (m := 4)]
        norm_num
      rw [hW, hspan_fin] at h
      linarith
    rw [← hann_fin]
    exact Submodule.finrank_mono hle
  · -- lower bound from 250 linearly independent zero evaluation functionals
    have hspan_fin : finrank F2
        (Submodule.span F2 (Set.range (fun i : Fin 250 => evAt (Ztuple i)))) = 250 := by
      rw [finrank_span_eq_card linearIndependent_evAt_Z]
      exact Fintype.card_fin 250
    have hmono : Submodule.span F2 (Set.range (fun i : Fin 250 => evAt (Ztuple i))) ≤
        Ef (coeffP4 (s4plusCoeff F2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact evAt_Z_mem_Ef i
    rw [← hspan_fin]
    exact Submodule.finrank_mono hmono

theorem paper_prop_s4plus : Statement_s4plus := by
  refine ⟨?_, rf_s4plus, finrank_Ef_s4plus⟩
  intro hfz
  have h := (isFZPDGen_iff_finrank_Ef (coeffP4 (s4plusCoeff F2))).mp hfz
  rw [finrank_Ef_s4plus, rf_s4plus] at h
  norm_num at h

end Zpd.FzpdM2.S4plusM4
