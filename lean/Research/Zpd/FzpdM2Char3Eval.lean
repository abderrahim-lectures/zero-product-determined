import Research.Zpd.FzpdM2Char3CertAssembly
import Research.Zpd.FzpdM2LinearAlgebraCerts

/-!
# Evaluation of the characteristic-three polynomial rank certificate

The certificate in `Char3CertAssembly` is written with constant-first
coefficient lists over `ZMod 3`. This module evaluates those lists in an
arbitrary characteristic-three field and derives the exact rank and kernel
dimension of the resulting 44-by-64 matrix whenever `t³ - t` is nonzero.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char3Cert

-- Use the canonical matrix/rank certificate interface.
open Zpd.FzpdM2Certs

variable {F : Type*} [Field F] [CharP F 3]

/-- The canonical ring map from `ZMod 3` to a characteristic-three field. -/
noncomputable def z3ToF : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F

/-- Evaluate a constant-first coefficient list at `t` by Horner recursion. -/
noncomputable def evalCP (t : F) : CPoly → F
  | [] => 0
  | a :: as => z3ToF a + t * evalCP t as

/-- Evaluation sends the coefficient-list zero to the field zero. -/
lemma evalCP_zero (t : F) : evalCP t (0 : CPoly) = 0 := rfl

/-- Evaluation sends the coefficient-list one to the field one. -/
lemma evalCP_one (t : F) : evalCP t (1 : CPoly) = 1 := by
  change z3ToF (F := F) 1 + t * 0 = 1
  rw [map_one, mul_zero, add_zero]

/-- Evaluation is additive on the custom coefficient-list addition. -/
lemma evalCP_add (t : F) (as bs : CPoly) :
    evalCP t (pAdd as bs) = evalCP t as + evalCP t bs := by
  -- Induct on the first list and unfold both Horner evaluations.
  induction as generalizing bs with
  | nil => simp only [pAdd, evalCP, zero_add]
  | cons a as ih =>
      cases bs with
      | nil => simp only [pAdd, evalCP, add_zero]
      | cons b bs =>
          -- The ring homomorphism preserves addition of the leading coefficients.
          simp only [pAdd, evalCP, ih, map_add]
          ring

/-- Evaluation commutes with scaling every coefficient by a constant. -/
lemma evalCP_scale (t : F) (a : ZMod 3) (bs : CPoly) :
    evalCP t (pScale a bs) = z3ToF a * evalCP t bs := by
  -- Induct on the coefficient list; the head uses multiplicativity of `z3ToF`.
  induction bs with
  | nil => simp only [pScale, List.map_nil, evalCP, mul_zero]
  | cons b bs ih =>
      change z3ToF (a * b) + t * evalCP t (pScale a bs) =
        z3ToF a * (z3ToF b + t * evalCP t bs)
      rw [map_mul, ih]
      ring

/-- Evaluation of a zero-headed coefficient list contributes one power of `t`. -/
lemma evalCP_zero_cons (t : F) (as : CPoly) :
    evalCP t (0 :: as) = t * evalCP t as := by
  change z3ToF (F := F) 0 + t * evalCP t as = t * evalCP t as
  rw [map_zero, zero_add]

/-- Evaluation is multiplicative on the custom schoolbook product. -/
lemma evalCP_mul (t : F) (as bs : CPoly) :
    evalCP t (pMul as bs) = evalCP t as * evalCP t bs := by
  -- Expand the schoolbook recursion and apply the preceding evaluation lemmas.
  induction as with
  | nil => simp only [pMul, evalCP, zero_mul]
  | cons a as ih =>
      rw [pMul, evalCP_add, evalCP_scale, evalCP_zero_cons, ih, evalCP]
      ring

/-- Evaluation turns the custom finite sum into the usual `Finset` sum. -/
lemma evalCP_sumCP (t : F) (n : Nat) (f : Fin n → CPoly) :
    evalCP t (sumCP n f) = ∑ k, evalCP t (f k) := by
  -- Both recursions peel off the last index rather than the first.
  induction n with
  | zero => exact rfl
  | succ n ih =>
      rw [sumCP, evalCP_add, Fin.sum_univ_castSucc, ih]

/-- Entrywise evaluation commutes with the custom matrix product. -/
lemma evalCP_matMulCP {m n o : Nat} (t : F)
    (A : Matrix (Fin m) (Fin n) CPoly) (B : Matrix (Fin n) (Fin o) CPoly) :
    (matMulCP A B).map (evalCP t) =
      (A.map (evalCP t)) * (B.map (evalCP t)) := by
  ext i j
  simp only [matMulCP, Matrix.map_apply, Matrix.mul_apply,
    evalCP_sumCP, evalCP_mul]

/-- The certificate polynomial `q = [0,-1,0,1]` evaluates to `t³ - t`. -/
lemma evalCP_q (t : F) : evalCP t q = t ^ 3 - t := by
  simp only [q, evalCP, evalCP_zero, map_zero, map_one, map_neg,
    mul_zero, add_zero, zero_add]
  ring

/-- Removing trailing zero coefficients does not change evaluation. -/
lemma evalCP_canonCP (t : F) (as : CPoly) :
    evalCP t (canonCP as) = evalCP t as := by
  -- Reduce the local `let` before splitting on the trailing-zero test.
  induction as with
  | nil => exact rfl
  | cons a as ih =>
      rw [canonCP]
      dsimp only
      split_ifs with h
      · have ha : a = 0 := h.2
        have hc : canonCP as = [] := h.1
        have hz : evalCP t as = 0 := by
          rw [← ih, hc]
          exact evalCP_zero t
        simp only [evalCP_zero, evalCP, ha, map_zero, zero_add, hz, mul_zero]
      · rw [evalCP, ih]
        rfl

/-- A kernel-true `polyEq` assertion is sound after evaluation at any `t`. -/
lemma polyEq_sound (t : F) {as bs : CPoly} (h : polyEq as bs = true) :
    evalCP t as = evalCP t bs := by
  -- In the true branch the canonical coefficient lists coincide; the other is impossible.
  by_cases hc : canonCP as = canonCP bs
  · rw [← evalCP_canonCP t as, ← evalCP_canonCP t bs, hc]
  · simp only [polyEq, hc, if_false, Bool.false_eq_true] at h

/-- The 44-by-64 evaluation matrix after substitution of `t`. -/
noncomputable def matME (t : F) : Matrix (Fin 44) (Fin 64) F :=
  matM.map (evalCP t)

/-- The scaled left-inverse matrix after substitution of `t`. -/
noncomputable def matLE (t : F) : Matrix (Fin 44) (Fin 44) F :=
  matL.map (evalCP t)

/-- The selected square matrix after substitution of `t`. -/
noncomputable def matNE (t : F) : Matrix (Fin 44) (Fin 44) F :=
  matN.map (evalCP t)

/-- The column-selection matrix after substitution of `t`. -/
noncomputable def matUE (t : F) : Matrix (Fin 64) (Fin 44) F :=
  matU.map (evalCP t)

/-- Evaluating `minor_cert` gives `L * N = (t³ - t) • I`. -/
lemma minor_eval (t : F) :
    matLE t * matNE t = (t ^ 3 - t) • (1 : Matrix (Fin 44) (Fin 44) F) := by
  -- Transport the matrix product through entrywise evaluation first.
  have hmul := evalCP_matMulCP (F := F) t matL matN
  ext i j
  -- Apply the matrix equality only at the current entry, avoiding global matrix reduction.
  have hij : (matLE t * matNE t) i j = evalCP t (matMulCP matL matN i j) := by
    have he := congrArg (fun A : Matrix (Fin 44) (Fin 44) F => A i j) hmul
    simpa only [matLE, matNE, Matrix.map_apply] using he.symm
  -- The pointwise Boolean certificate now gives the diagonal polynomial or zero.
  have h := polyEq_sound (F := F) t (minor_cert i j)
  rw [hij, h]
  by_cases hEq : i = j
  · subst j
    simp only [if_pos rfl, ite_true, evalCP_q, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one]
  · simp only [if_neg hEq, evalCP_zero, Matrix.smul_apply, Matrix.one_apply,
      smul_zero]

/-- Evaluating `matN_eq_select` gives `N = M * U`. -/
lemma matNE_eq_matME_mul_matUE (t : F) :
    matNE t = matME t * matUE t := by
  ext i j
  have h := polyEq_sound (F := F) t (matN_eq_select i j)
  change evalCP t (matN i j) = _
  rw [h]
  -- Evaluation distributes through the `if` in each selection-matrix entry.
  simp only [matME, matUE, Matrix.map_apply, Matrix.mul_apply,
    matU, apply_ite, evalCP_zero, evalCP_one]
  rw [Finset.sum_eq_single (colIndex j)]
  · simp only [ite_true, mul_one]
  · intro k _ hne
    simp only [if_neg hne, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The evaluated constraint matrix has rank exactly 44 when `t³ - t ≠ 0`. -/
lemma finrank_range_matME (t : F) (hq : t ^ 3 - t ≠ 0) :
    finrank F (LinearMap.range (matMulVecLM 44 64 (matME t))) = 44 := by
  let L : Matrix (Fin 44) (Fin 44) F := (t ^ 3 - t)⁻¹ • matLE t
  have hleft : L * (matME t * matUE t) = 1 := by
    calc
      L * (matME t * matUE t) = (t ^ 3 - t)⁻¹ • (matLE t * (matME t * matUE t)) := by
        rw [Matrix.smul_mul]
      _ = (t ^ 3 - t)⁻¹ • (matLE t * matNE t) := by
        rw [matNE_eq_matME_mul_matUE]
      _ = (t ^ 3 - t)⁻¹ • ((t ^ 3 - t) • (1 : Matrix (Fin 44) (Fin 44) F)) := by
        rw [minor_eval]
      _ = 1 := by
        rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hge : 44 ≤ finrank F (LinearMap.range (matMulVecLM 44 64 (matME t))) :=
    rank_ge_of_leftInverse_comp (matME t) (matUE t) L hleft
  have hle : finrank F (LinearMap.range (matMulVecLM 44 64 (matME t))) ≤ 44 := by
    calc
      finrank F (LinearMap.range (matMulVecLM 44 64 (matME t))) ≤
          finrank F (Fin 44 → F) := Submodule.finrank_le _
      _ = 44 := Module.finrank_fin_fun F
  exact Nat.le_antisymm hle hge

/-- Rank-nullity for the evaluated matrix gives kernel dimension exactly 20. -/
lemma finrank_ker_matME (t : F) (hq : t ^ 3 - t ≠ 0) :
    finrank F (LinearMap.ker (matMulVecLM 44 64 (matME t))) = 20 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (matMulVecLM 44 64 (matME t))
  rw [finrank_range_matME t hq, Module.finrank_fin_fun] at hsum
  apply Nat.add_left_cancel (n := 44)
  calc
    44 + finrank F (LinearMap.ker (matMulVecLM 44 64 (matME t))) = 64 := hsum
    _ = 44 + 20 := by norm_num

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.z3ToF
#print axioms Zpd.FzpdM2.Char3Cert.evalCP
#print axioms Zpd.FzpdM2.Char3Cert.evalCP_add
#print axioms Zpd.FzpdM2.Char3Cert.evalCP_mul
#print axioms Zpd.FzpdM2.Char3Cert.polyEq_sound
#print axioms Zpd.FzpdM2.Char3Cert.minor_eval
#print axioms Zpd.FzpdM2.Char3Cert.matNE_eq_matME_mul_matUE
#print axioms Zpd.FzpdM2.Char3Cert.finrank_range_matME
#print axioms Zpd.FzpdM2.Char3Cert.finrank_ker_matME
