import Research.Zpd.FzpdM2LiePlane

/-!
# Explicit characteristic-two trace-zero certificates

The main `phi0` is the 12-support functional recovered from the symbolic
Cartan-slice computation.  `phi3` is its rescaling by `A + C + D`, used on the
third hyperplane.  All definitions are direct multilinear maps, so subsequent
zero and evaluation proofs reduce to commutative ring identities.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace Zpd.FzpdM2.TraceZeroChar2

open Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits

universe u

variable {F : Type u} [Field F]

/-- A row-major `2 × 2` matrix. -/
def mat4 (a b c d : F) : M2 F := !![a, b; c, d]

#print axioms Zpd.FzpdM2.TraceZeroChar2.mat4

/-- The 12-support extra functional on the trace-zero plane. -/
noncomputable def phi0 (A B C D : F) : WGen F 3 :=
  (A * C + C ^ 2 + C * D) • coordForm3 24
    + (A ^ 2 + A * C + C * D + D ^ 2) • coordForm3 36
    + (A ^ 2 + A * B + A * C + B * C + B * D + C * D + D ^ 2) • coordForm3 18
    + (A ^ 2 + C ^ 2 + A * D + C * D) • coordForm3 6
    + (A ^ 2 + A * B + B * C + C ^ 2 + B * D + D ^ 2) • coordForm3 54
    + (A * C + C ^ 2 + A * D + D ^ 2) • coordForm3 30
    + (A * C + C ^ 2 + A * D + D ^ 2) • coordForm3 33
    + (A ^ 2 + A * B + B * C + C ^ 2 + B * D + D ^ 2) • coordForm3 9
    + (A ^ 2 + C ^ 2 + A * D + C * D) • coordForm3 57
    + (A ^ 2 + A * B + A * C + B * C + B * D + C * D + D ^ 2) • coordForm3 45
    + (A ^ 2 + A * C + C * D + D ^ 2) • coordForm3 27
    + (A * C + C ^ 2 + C * D) • coordForm3 39

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0

/-- Evaluation of `phi0` is its defining polynomial expression. -/
lemma phi0_apply (A B C D : F) (x : Fin 3 → M2 F) :
    phi0 A B C D x = (A * C + C ^ 2 + C * D) * (x 0 0 0 * x 1 0 1 * x 2 1 0)
    + (A ^ 2 + A * C + C * D + D ^ 2) * (x 0 0 0 * x 1 1 0 * x 2 0 1)
    + (A ^ 2 + A * B + A * C + B * C + B * D + C * D + D ^ 2) * (x 0 0 1 * x 1 0 0 * x 2 1 0)
    + (A ^ 2 + C ^ 2 + A * D + C * D) * (x 0 0 1 * x 1 1 0 * x 2 0 0)
    + (A ^ 2 + A * B + B * C + C ^ 2 + B * D + D ^ 2) * (x 0 0 1 * x 1 1 0 * x 2 1 1)
    + (A * C + C ^ 2 + A * D + D ^ 2) * (x 0 0 1 * x 1 1 1 * x 2 1 0)
    + (A * C + C ^ 2 + A * D + D ^ 2) * (x 0 1 0 * x 1 0 0 * x 2 0 1)
    + (A ^ 2 + A * B + B * C + C ^ 2 + B * D + D ^ 2) * (x 0 1 0 * x 1 0 1 * x 2 0 0)
    + (A ^ 2 + C ^ 2 + A * D + C * D) * (x 0 1 0 * x 1 0 1 * x 2 1 1)
    + (A ^ 2 + A * B + A * C + B * C + B * D + C * D + D ^ 2) * (x 0 1 0 * x 1 1 1 * x 2 0 1)
    + (A ^ 2 + A * C + C * D + D ^ 2) * (x 0 1 1 * x 1 0 1 * x 2 1 0)
    + (A * C + C ^ 2 + C * D) * (x 0 1 1 * x 1 1 0 * x 2 0 1) := by
  simp only [phi0, add_apply, smul_apply, coordForm3,
    MultilinearMap.mk'_apply, smul_eq_mul]
  rw [show slotCoord 24 0 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 24 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 24 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 0 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 18 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 18 1 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 18 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 6 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 6 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 6 2 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 54 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 54 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 54 2 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 1 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 1 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 9 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 9 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 9 2 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 57 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 57 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 57 2 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 45 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 45 1 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 45 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 0 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 39 0 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 39 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 39 2 = (0, 1) from of_decide_eq_true rfl]

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_apply

/-- The rescaled extra functional used on `A + C + D = 0`. -/
noncomputable def phi3 (A B C D : F) : WGen F 3 :=
  (C) • coordForm3 24
    + (A + D) • coordForm3 36
    + (A + B + D) • coordForm3 18
    + (A + C) • coordForm3 6
    + (A + B + C + D) • coordForm3 54
    + (C + D) • coordForm3 30
    + (C + D) • coordForm3 33
    + (A + B + C + D) • coordForm3 9
    + (A + C) • coordForm3 57
    + (A + B + D) • coordForm3 45
    + (A + D) • coordForm3 27
    + (C) • coordForm3 39

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi3

/-- Evaluation of `phi3` is its defining linear-coefficient expression. -/
lemma phi3_apply (A B C D : F) (x : Fin 3 → M2 F) :
    phi3 A B C D x = (C) * (x 0 0 0 * x 1 0 1 * x 2 1 0)
    + (A + D) * (x 0 0 0 * x 1 1 0 * x 2 0 1)
    + (A + B + D) * (x 0 0 1 * x 1 0 0 * x 2 1 0)
    + (A + C) * (x 0 0 1 * x 1 1 0 * x 2 0 0)
    + (A + B + C + D) * (x 0 0 1 * x 1 1 0 * x 2 1 1)
    + (C + D) * (x 0 0 1 * x 1 1 1 * x 2 1 0)
    + (C + D) * (x 0 1 0 * x 1 0 0 * x 2 0 1)
    + (A + B + C + D) * (x 0 1 0 * x 1 0 1 * x 2 0 0)
    + (A + C) * (x 0 1 0 * x 1 0 1 * x 2 1 1)
    + (A + B + D) * (x 0 1 0 * x 1 1 1 * x 2 0 1)
    + (A + D) * (x 0 1 1 * x 1 0 1 * x 2 1 0)
    + (C) * (x 0 1 1 * x 1 1 0 * x 2 0 1) := by
  simp only [phi3, add_apply, smul_apply, coordForm3,
    MultilinearMap.mk'_apply, smul_eq_mul]
  rw [show slotCoord 24 0 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 24 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 24 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 0 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 36 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 18 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 18 1 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 18 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 6 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 6 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 6 2 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 54 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 54 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 54 2 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 0 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 1 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 30 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 1 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 33 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 9 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 9 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 9 2 = (0, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 57 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 57 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 57 2 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 45 0 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 45 1 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 45 2 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 0 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 1 = (0, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 27 2 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 39 0 = (1, 1) from of_decide_eq_true rfl]
  rw [show slotCoord 39 1 = (1, 0) from of_decide_eq_true rfl]
  rw [show slotCoord 39 2 = (0, 1) from of_decide_eq_true rfl]

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi3_apply

/-- The original functional is the `(A + C + D)`-scalar multiple of the
 rescaled one. -/
lemma phi0_eq_smul_phi3 [CharP F 2] (A B C D : F) :
    phi0 A B C D = (A + C + D) • phi3 A B C D := by
  -- Extensionality reduces this to twelve coefficient identities.
  apply MultilinearMap.ext
  intro x
  simp only [phi0_apply, phi3_apply, smul_apply, smul_eq_mul]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_eq_smul_phi3


/-- Evaluation of a trace-zero coefficient vector as the sum of its six words. -/
lemma eval3_traceZeroAlpha (A B C D : F) (x : Fin 3 → M2 F) :
    eval3 (traceZeroAlpha A B C D) x =
      A • (x 0 * x 1 * x 2) + B • (x 0 * x 2 * x 1) +
      C • (x 1 * x 0 * x 2) + D • (x 1 * x 2 * x 0) +
      (-A - D) • (x 2 * x 0 * x 1) + (-B - C) • (x 2 * x 1 * x 0) := by
  -- Expand the six paper-lexicographic coefficients and word permutations.
  rw [eval3_eq_sum, Fin.sum_univ_six]
  simp only [traceZeroAlpha, PaperDeg3.lp0, PaperDeg3.lp1, PaperDeg3.lp2,
    PaperDeg3.lp3, PaperDeg3.lp4, PaperDeg3.lp5, Zpd.wordEval,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  module

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_traceZeroAlpha

/-- First cofactor component used by the generic fixed-pair zero. -/
def genericV0 (A B C D : F) : F :=
  C * D ^ 2 + C ^ 2 * D + B * D ^ 2 + B * C ^ 2 + B ^ 2 * D + B ^ 2 * C +
    A * C * D + A * B * D + A * B * C + A * B ^ 2

#print axioms Zpd.FzpdM2.TraceZeroChar2.genericV0

/-- The other independent cofactor component used by the generic zero. -/
def genericV2 (A B C D : F) : F :=
  C * D ^ 2 + C ^ 2 * D + B * D ^ 2 + B * C ^ 2 + B ^ 2 * D + B ^ 2 * C +
    A * D ^ 2 + A * B ^ 2 + A ^ 2 * D + A ^ 2 * B

#print axioms Zpd.FzpdM2.TraceZeroChar2.genericV2

/-- The generic cofactor zero triple. -/
def genericTriple (A B C D : F) : Fin 3 → M2 F :=
  Zpd.FZPDM2.PaperDeg3.trip3
    (mat4 (genericV0 A B C D) (genericV0 A B C D)
      (genericV2 A B C D) (genericV0 A B C D))
    (mat4 0 0 1 1) (mat4 1 1 0 1)

#print axioms Zpd.FzpdM2.TraceZeroChar2.genericTriple

/-- The generic triple is a zero of the trace-zero form. -/
lemma eval3_genericTriple [CharP F 2] (A B C D : F) :
    eval3 (traceZeroAlpha A B C D) (genericTriple A B C D) = 0 := by
  -- Expand all four output entries and use the cofactor identity.
  rw [eval3_traceZeroAlpha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [genericTriple, genericV0, genericV2, mat4,
      Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    ring_nf <;> reduce_mod_char! <;> rfl

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_genericTriple

/-- The extra functional evaluates on the generic zero to the full cubic
 factor. -/
lemma phi0_genericTriple [CharP F 2] (A B C D : F) :
    phi0 A B C D (genericTriple A B C D) =
      (A + B + C) * (B + D) * (A + C + D) ^ 3 := by
  -- Substitute the two cofactor components and expand the twelve terms.
  rw [phi0_apply]
  simp only [genericTriple, genericV0, genericV2, mat4,
    Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
    Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_genericTriple


lemma phi0_h1General [CharP F 2] (A B C D : F) (hAB : A + B ≠ 0) :
    phi0 A B (A + B) D (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((A + D) / (A + B)) 0 0 1) (mat4 0 0 1 0) (mat4 0 1 0 0)) = (B + D) ^ 3 / (A + B) := by
  -- Substitute the matrix entries and clear the same denominator.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  field_simp [hAB]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h1General

lemma phi0_h1Diagonal [CharP F 2] (A B C D : F) (hB : B ≠ 0) :
    phi0 B B 0 D (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((B + D) / B) 0 1 0) (mat4 0 0 1 0) (mat4 0 1 0 1)) = (B + D) ^ 3 / B := by
  -- Substitute the matrix entries and clear the same denominator.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  field_simp [hB]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h1Diagonal

lemma phi0_h1Origin [CharP F 2] (A B C D : F) :
    phi0 0 0 0 D (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 1 0 1 0) (mat4 0 0 1 0) (mat4 1 1 0 0)) = D ^ 2 := by
  -- Substitute the matrix entries and normalize the characteristic-two sum.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h1Origin

lemma phi0_h2A [CharP F 2] (A B C D : F) (hA : A ≠ 0) :
    phi0 A B C B (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 0 ((B + C) / A) 1 0) (mat4 0 0 0 1) (mat4 0 1 1 0)) = (A + B + C) ^ 3 / A := by
  -- Substitute the matrix entries and clear the same denominator.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  field_simp [hA]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h2A

lemma phi0_h2C [CharP F 2] (A B C D : F) (hC : C ≠ 0) :
    phi0 A B C B (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((A + B) / C) 0 0 1) (mat4 0 0 1 0) (mat4 0 1 0 0)) = (A + B + C) ^ 3 / C := by
  -- Substitute the matrix entries and clear the same denominator.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  field_simp [hC]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h2C

lemma phi0_h2AB [CharP F 2] (A B C D : F) (hAB : A + B ≠ 0) :
    phi0 A B C B (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 (C / (A + B)) 0 0 1) (mat4 0 1 0 0) (mat4 0 0 1 0)) = (A + B + C) ^ 3 / (A + B) := by
  -- Substitute the matrix entries and clear the same denominator.
  rw [phi0_apply]
  simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  field_simp [hAB]
  ring_nf
  try reduce_mod_char!
  try ring_nf

#print axioms Zpd.FzpdM2.TraceZeroChar2.phi0_h2AB

end Zpd.FzpdM2.TraceZeroChar2
