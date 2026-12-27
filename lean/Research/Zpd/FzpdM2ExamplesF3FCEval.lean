import Research.Zpd.FzpdM2ExamplesF3FCTriFast

/-!
# Evaluation bounds for the fC example

This module proves the upper and lower dimension bounds from the certificates.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fCcoeff (ZMod 3)

/-- The matrix commutator. -/
def comm (a b : M2 F3) : M2 F3 := a * b - b * a

/-- `fC` evaluates to the product of the two commutators. -/
lemma eval4_fC_comm (x : Fin 4 → M2 F3) :
    eval4 α x = comm (x 0) (x 1) * comm (x 2) (x 3) := by
  have hx : x = Zpd.M2Deg4.tr4 (x 0) (x 1) (x 2) (x 3) := by
    funext s
    fin_cases s <;> rfl
  rw [hx, eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [fCcoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [comm, two_smul]
  noncomm_ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.reduceFinMk] <;>
    ring_nf <;> reduce_mod_char! <;> ring

end Zpd.FzpdM2.ExamplesF3.FC
