import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3

/-!
# `lem:trace-identity` (trace-zero plane, odd characteristic)

We prove `Zpd.FzpdM2.Statement_trace_identity` from the paper
*Low-Degree f-Zero-Product-Determined Forms on M₂(F)*.
-/

open Matrix

namespace Zpd.FZPDM2.M8

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

variable {F : Type*} [Field F]

/-- The vector notation `![a, b, c]` agrees with `trip3 a b c`. -/
lemma vec3_eq_trip3 (a b c : M2 F) : (![a, b, c] : Fin 3 → M2 F) = trip3 a b c := by
  funext i
  fin_cases i <;> rfl

/-- A `2 × 2` matrix of trace zero has `(1,1)` entry equal to minus its
`(0,0)` entry. -/
lemma entry11_eq_neg_of_trace_zero (X : M2 F) (h : traceM X = 0) :
    X 1 1 = - X 0 0 := by
  simp only [traceM] at h
  linear_combination h

/-- The paper's word expansion of `eval3` at a triple given by `trip3`. -/
lemma eval3_traceZero_trip3 (A B C D : F) (x y z : M2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 x y z) =
      A • (x * y * z) + B • (x * z * y) + C • (y * x * z) +
        D • (y * z * x) + (-A - D) • (z * x * y) +
        (-B - C) • (z * y * x) := by
  rw [eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5,
    tz0, tz1', tz2', tz3', tz4', tz5',
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
    Zpd.wordEval, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2,
    Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2, Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2,
    Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2, Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2,
    Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    trip3_zero, trip3_one, trip3_two]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- Triple matrix product (left-associated), used to keep the expansion
statement readable. -/
private def prod3 (p q r : M2 F) : M2 F := p * q * r

/-- Entrywise expansion lemma for the proof of `lem:trace-identity`: after
expanding all products of the six words at `a₀ I + x`, `b₀ I + y`, `c₀ I + z`,
eliminating the `(1,1)` entries of the traceless parts and collecting terms,
one obtains the paper's formula in every matrix entry. -/
lemma entry_expand_aux (A B C D a0 b0 c0 : F) (x y z : M2 F) (i j : Fin 2)
    (hx11 : x 1 1 = - x 0 0) (hy11 : y 1 1 = - y 0 0) (hz11 : z 1 1 = - z 0 0) :
    (A • prod3 (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y) (c0 • (1 : M2 F) + z)
      + B • prod3 (a0 • (1 : M2 F) + x) (c0 • (1 : M2 F) + z) (b0 • (1 : M2 F) + y)
      + C • prod3 (b0 • (1 : M2 F) + y) (a0 • (1 : M2 F) + x) (c0 • (1 : M2 F) + z)
      + D • prod3 (b0 • (1 : M2 F) + y) (c0 • (1 : M2 F) + z) (a0 • (1 : M2 F) + x)
      + (-A - D) • prod3 (c0 • (1 : M2 F) + z) (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y)
      + (-B - C) • prod3 (c0 • (1 : M2 F) + z) (b0 • (1 : M2 F) + y) (a0 • (1 : M2 F) + x)) i j =
    (((A - C + D) * traceM (y * z)) • x + ((-A + B + C) * traceM (x * z)) • y +
        ((-B - D) * traceM (x * y)) • z +
        (a0 * (A + C + D)) • (y * z - z * y) +
        (b0 * (A + B + C)) • (x * z - z * x) +
        (c0 * (B - D)) • (x * y - y * x)) i j := by
  fin_cases i <;> fin_cases j
  all_goals
    simp only [prod3, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
      traceM, smul_eq_mul]
    rw [hx11, hy11, hz11]
    ring

/-- `lem:trace-identity`. -/
theorem paper_lem_trace_identity : Statement_trace_identity := by
  intro F _ hchar A B C D hα a b c a0 b0 c0 x y z ha hb hc hx hy hz
  subst a; subst b; subst c
  have hx11 := entry11_eq_neg_of_trace_zero x hx
  have hy11 := entry11_eq_neg_of_trace_zero y hy
  have hz11 := entry11_eq_neg_of_trace_zero z hz
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  rw [vec3_eq_trip3, eval3_traceZero_trip3]
  ext i j
  exact entry_expand_aux A B C D a0 b0 c0 x y z i j hx11 hy11 hz11

end Zpd.FZPDM2.M8
