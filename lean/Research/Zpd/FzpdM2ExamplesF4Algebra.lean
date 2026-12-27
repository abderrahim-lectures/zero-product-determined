import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2

/-!
# Algebraic certificates for the two explicit `F₄` examples

The paper's zero-preserving witness is `tr(d) Ψ(a,b,c)`.  This module
proves a polynomial identity which makes zero preservation immediate for
both forms, without enumerating the `85³` projective triples.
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

/-- The twelve-term trilinear form `Ψ` from the paper. -/
def psiF {F : Type*} [Field F] (a b c : M2 F) : F :=
  a 0 0 * b 0 1 * c 1 0 + a 0 0 * b 1 0 * c 0 1 +
  a 0 1 * b 0 0 * c 1 0 + a 0 1 * b 1 0 * c 0 0 +
  a 0 1 * b 1 0 * c 1 1 + a 0 1 * b 1 1 * c 1 0 +
  a 1 0 * b 0 0 * c 0 1 + a 1 0 * b 0 1 * c 0 0 +
  a 1 0 * b 0 1 * c 1 1 + a 1 0 * b 1 1 * c 0 1 +
  a 1 1 * b 0 1 * c 1 0 + a 1 1 * b 1 0 * c 0 1

/-- The left side of the common quadratic zero-preservation certificate. -/
def quadCert {F : Type*} [Field F] (α : P4c F) (a b c d : M2 F) : F :=
  d 0 0 * (eval4 α ![a,b,c,d]) 1 1 +
  d 1 1 * (eval4 α ![a,b,c,d]) 0 0 +
  d 1 0 * (eval4 α ![a,b,c,d]) 0 1 +
  d 0 1 * (eval4 α ![a,b,c,d]) 1 0

/-- The common certificate for `f_S`: a zero of the form forces
`Ψ(a,b,c) * (d₀₀+d₁₁)² = 0`. -/
lemma quadCert_fs {F : Type*} [Field F] [CharP F 2] (a b c d : M2 F) :
    quadCert (fScoeff F) a b c d = psiF a b c * (d 0 0 + d 1 1) ^ 2 := by
  rw [quadCert, eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [fScoeff, psiF, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    Matrix.mul_apply, Fin.sum_univ_two, zero_mul, add_zero, zero_add,
    Matrix.vecCons]
  norm_num
  ring_nf
  reduce_mod_char!

/-- The same certificate remains valid after adding
`ω(w₁₂₃₄ + w₂₃₁₄)`. -/
lemma quadCert_fp {F : Type*} [Field F] [CharP F 2] (ω : F) (a b c d : M2 F) :
    quadCert (fSprimecoeff F ω) a b c d = psiF a b c * (d 0 0 + d 1 1) ^ 2 := by
  rw [quadCert, eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [fSprimecoeff, fScoeff, psiF, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    Matrix.mul_apply, Fin.sum_univ_two, zero_mul, add_zero, zero_add,
    Matrix.vecCons]
  norm_num
  ring_nf
  reduce_mod_char!

end Zpd.FzpdM2.ExamplesF4
