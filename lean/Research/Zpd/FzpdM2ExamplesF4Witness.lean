import Research.Zpd.FzpdM2ExamplesF4Algebra
import Research.Zpd.FzpdM2Support

/-!
# The zero-preserving witness for F4

This module proves the explicit witness identity used for both F4 forms.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Module

namespace Zpd.FzpdM2.ExamplesF4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The scalar value of the paper's witness on a quadruple. -/
def phiSFun {F : Type*} [Field F] (x : Fin 4 → M2 F) : F :=
  psiF (x 0) (x 1) (x 2) * (x 3 0 0 + x 3 1 1)

/-- The witness `φ_S(a,b,c,d)=tr(d)Ψ(a,b,c)` as a multilinear form. -/
noncomputable def phiSML (F : Type*) [Field F] : WGen F 4 :=
  MultilinearMap.mk'
    (fun x => phiSFun x)
    (fun m i x y => by
      fin_cases i <;>
        simp [phiSFun, psiF, Matrix.add_apply, add_mul, mul_add] <;> ring)
    (fun m i c x => by
      fin_cases i <;>
        simp [phiSFun, psiF, Matrix.smul_apply, smul_eq_mul, add_mul, mul_add] <;> ring)

@[simp] lemma phiSML_apply {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    phiSML F x = phiSFun x := rfl

/-- If the common quadratic certificate holds, a zero of `α` is a zero of
`tr(d)Ψ(a,b,c)`. -/
lemma psi_trace_eq_zero_of_quadCert {F : Type*} [Field F] [CharP F 2]
    {α : P4c F} (a b c d : M2 F)
    (hcert : quadCert α a b c d = psiF a b c * (d 0 0 + d 1 1) ^ 2)
    (hzero : eval4 α ![a,b,c,d] = 0) :
    psiF a b c * (d 0 0 + d 1 1) = 0 := by
  rw [quadCert, hzero] at hcert
  simp only [Matrix.zero_apply, mul_zero, add_zero] at hcert
  have hs : psiF a b c * (d 0 0 + d 1 1) ^ 2 = 0 := hcert.symm
  rcases mul_eq_zero.mp hs with hp | ht
  · rw [hp, zero_mul]
  · have ht0 : d 0 0 + d 1 1 = 0 := sq_eq_zero_iff.mp ht
    rw [ht0, mul_zero]

/-- `φ_S` vanishes on every zero of `f_S`. -/
lemma phiSML_fs_zero {F : Type*} [Field F] [CharP F 2] (x : Fin 4 → M2 F)
    (hx : evalMap (coeffP4 (fScoeff F)) x = 0) : phiSML F x = 0 := by
  rw [evalMap_coeffP4_apply] at hx
  have hxv : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hxv] at hx
  exact psi_trace_eq_zero_of_quadCert (x 0) (x 1) (x 2) (x 3)
    (quadCert_fs (x 0) (x 1) (x 2) (x 3)) hx

/-- `φ_S` also vanishes on every zero of `f_S'`. -/
lemma phiSML_fp_zero {F : Type*} [Field F] [CharP F 2] (ω : F) (x : Fin 4 → M2 F)
    (hx : evalMap (coeffP4 (fSprimecoeff F ω)) x = 0) : phiSML F x = 0 := by
  rw [evalMap_coeffP4_apply] at hx
  have hxv : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hxv] at hx
  exact psi_trace_eq_zero_of_quadCert (x 0) (x 1) (x 2) (x 3)
    (quadCert_fp ω (x 0) (x 1) (x 2) (x 3)) hx

/-- The four matrix units over an arbitrary field. -/
def mE00 (F : Type*) [Field F] : M2 F := !![1,0;0,0]
def mE01 (F : Type*) [Field F] : M2 F := !![0,1;0,0]
def mE10 (F : Type*) [Field F] : M2 F := !![0,0;1,0]
def mE11 (F : Type*) [Field F] : M2 F := !![0,0;0,1]

/-- Four test quadruples used for the entry-form evaluation matrix. -/
def imageXF (F : Type*) [Field F] : Fin 4 → Fin 4 → M2 F :=
  ![![mE00 F,mE00 F,mE00 F,mE01 F],
    ![mE00 F,mE00 F,mE00 F,mE10 F],
    ![mE00 F,mE00 F,mE01 F,mE10 F],
    ![mE00 F,mE01 F,mE00 F,mE10 F]]

/-- A test quadruple on which the witness is one. -/
def phiXF (F : Type*) [Field F] : Fin 4 → M2 F :=
  ![mE00 F,mE01 F,mE10 F,mE00 F]

/-- The fourth slot is off-diagonal on every entry-form test quadruple. -/
lemma phiSML_imageXF {F : Type*} [Field F] (k : Fin 4) :
    phiSML F (imageXF F k) = 0 := by
  fin_cases k <;>
    norm_num [phiSFun, imageXF, psiF, mE00, mE01, mE10, mE11]

/-- The witness is nonzero, hence cannot be the zero multilinear form. -/
lemma phiSML_phiXF {F : Type*} [Field F] : phiSML F (phiXF F) = 1 := by
  norm_num [phiSFun, phiXF, psiF, mE00, mE01, mE10]

end Zpd.FzpdM2.ExamplesF4
