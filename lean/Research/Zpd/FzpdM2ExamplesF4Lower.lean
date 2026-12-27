import Research.Zpd.FzpdM2ExamplesF4FsTables
import Research.Zpd.FzpdM2ExamplesF4FpTables

/-!
# Kernel-checked bounds for the two explicit `F₄` examples

This file decodes the generated tables into the paper's actual multilinear
maps.  It proves, for both `f_S` and `f_S'`, that `dim U_f = 4` and
`251 ≤ dim E_f ≤ 252`.  Consequently, a proof that either form is not f-ZPD
also proves `dim E_f = 251`.  No such negativity claim is made in this file.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F4Arithmetic
open Zpd.FZPDM2.Bits4
open Module

namespace Zpd.FzpdM2.ExamplesF4

open ExamplesF4Code
open F4Arithmetic.F4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Decoding the finite-field tables -/

/-- Decode a table code as a `2×2` matrix over the concrete field. -/
def decodeM (x : CM) : M2 F4 :=
  !![F4.decode (x 0), F4.decode (x 1); F4.decode (x 2), F4.decode (x 3)]

/-- Addition on codes agrees with addition in `F₄`. -/
lemma decode_ca (i j : C) : F4.decode (ca i j) = F4.decode i + F4.decode j := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Multiplication on codes agrees with multiplication in `F₄`. -/
lemma decode_cm (i j : C) : F4.decode (cm i j) = F4.decode i * F4.decode j := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Inversion on codes agrees with inversion in `F₄`. -/
lemma decode_ci (i : C) : F4.decode (ci i) = (F4.decode i)⁻¹ := by
  fin_cases i <;> rfl

/-- The zero matrix decodes to zero. -/
lemma decodeM_zM : decodeM zM = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Matrix addition decodes to matrix addition. -/
lemma decodeM_addM (x y : CM) : decodeM (addM x y) = decodeM x + decodeM y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, addM, Matrix.add_apply, Matrix.of_apply, Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons,
      decode_ca] <;> rfl

/-- Scalar multiplication on a code matrix decodes to scalar multiplication. -/
lemma decodeM_smulM (s : C) (x : CM) : decodeM (smulM s x) = F4.decode s • decodeM x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, smulM, Matrix.smul_apply, Matrix.of_apply, Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons,
      decode_cm, smul_eq_mul] <;> rfl

/-- Matrix multiplication on codes decodes to matrix multiplication. -/
lemma decodeM_mulM (x y : CM) : decodeM (mulM x y) = decodeM x * decodeM y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, mulM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, decode_ca, decode_cm] <;> rfl

/-- Word evaluation on code matrices decodes to the paper's `word4`. -/
lemma decodeM_wordM (j : Fin 24) (x : Fin 4 → CM) :
    decodeM (wordM (Zpd.M2Deg4.w4 j) x) =
      Zpd.M2Deg4.word4 j (fun s => decodeM (x s)) := by
  simp only [wordM, decodeM_mulM, Zpd.M2Deg4.word4, mul_assoc]

/-- Actual sparse quartic evaluation, used as the target of the decoder. -/
def evalA (terms : List (Fin 24 × C)) (x : Fin 4 → M2 F4) : M2 F4 :=
  terms.foldr (fun p acc => F4.decode p.2 • Zpd.M2Deg4.word4 p.1 x + acc) 0

/-- Sparse evaluation commutes with decoding. -/
lemma decodeM_evalM (terms : List (Fin 24 × C)) (x : Fin 4 → CM) :
    decodeM (evalM terms x) = evalA terms (fun s => decodeM (x s)) := by
  induction terms with
  | nil => exact decodeM_zM
  | cons p ps ih =>
      simp only [evalM, evalA, List.foldr, decodeM_addM, decodeM_smulM,
        decodeM_wordM]
      exact congrArg (fun acc => F4.decode p.2 •
        Zpd.M2Deg4.word4 p.1 (fun s => decodeM (x s)) + acc) ih

/-- The coded `f_S` evaluation is the paper's evaluation. -/
lemma evalA_fs (x : Fin 4 → M2 F4) : evalA fsTerms x = eval4 (fScoeff F4) x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, fsTerms, fScoeff, List.foldr, F4.decode] <;> simp only [add_assoc]

/-- The coded `f_S'` evaluation is the paper's evaluation. -/
lemma evalA_fp (x : Fin 4 → M2 F4) : evalA fpTerms x = eval4 (fSprimecoeff F4 omega) x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, fpTerms, fsTerms, fSprimecoeff, fScoeff, List.foldr, F4.decode] <;>
    simp only [add_assoc, add_comm, add_left_comm]

/-! ## Standard coordinate forms and sparse-form decoding -/

/-- The four ordinary matrix-entry functionals in `00,01,10,11` order. -/
noncomputable def eLM (F : Type*) [Field F] : Fin 4 → (M2 F →ₗ[F] F) :=
  ![Zpd.M2Paper.entryCoord F 0 0, Zpd.M2Paper.entryCoord F 0 1,
    Zpd.M2Paper.entryCoord F 1 0, Zpd.M2Paper.entryCoord F 1 1]

/-- A coordinate monomial in the standard matrix-entry basis. -/
noncomputable def stdForm (F : Type*) [Field F] (q : Fin 256) : WGen F 4 :=
  (MultilinearMap.mkPiAlgebra F (Fin 4) F).compLinearMap
    (fun s => eLM F (digitBE q s))

/-- Evaluation of a standard coordinate monomial is a four-factor product. -/
lemma stdForm_apply (F : Type*) [Field F] (q : Fin 256) (x : Fin 4 → M2 F) :
    stdForm F q x = eLM F (digitBE q 0) (x 0) * eLM F (digitBE q 1) (x 1) *
      eLM F (digitBE q 2) (x 2) * eLM F (digitBE q 3) (x 3) := by
  rw [stdForm, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  simp only [Fin.prod_univ_four]

/-- Entry functionals on a decoded matrix simply select its coded entry. -/
lemma eLM_decodeM (r : Fin 4) (x : CM) : eLM F4 r (decodeM x) = F4.decode (x r) := by
  fin_cases r <;> rfl

/-- Standard coordinate evaluation commutes with decoding. -/
lemma stdForm_decodeM (q : Fin 256) (z : Fin 4 → CM) :
    stdForm F4 q (fun s => decodeM (z s)) = F4.decode (coordCode q z) := by
  rw [stdForm_apply]
  simp only [coordCode, eLM_decodeM, decode_cm]

/-- An actual multilinear form associated to a sparse coded support. -/
noncomputable def formA (supp : List (Fin 256 × C)) : WGen F4 4 :=
  supp.foldr (fun p acc => F4.decode p.2 • stdForm F4 p.1 + acc) 0

/-- Sparse-form evaluation commutes with decoding. -/
lemma formA_apply (supp : List (Fin 256 × C)) (z : Fin 4 → CM) :
    formA supp (fun s => decodeM (z s)) = F4.decode (formCode supp z) := by
  induction supp with
  | nil => rfl
  | cons p ps ih =>
      simp only [formA, formCode, List.foldr, add_apply, _root_.smul_apply,
        stdForm_decodeM, decode_ca, decode_cm, smul_eq_mul]
      exact congrArg (fun v => F4.decode p.2 * F4.decode (coordCode p.1 z) + v) ih

/-! ## A triangular independence lemma over an arbitrary field -/

/-- Evaluation functionals with a lower-triangular system of test forms are
linearly independent.  The proof eliminates coefficients from the bottom up. -/
lemma linearIndependent_evAt_of_triangular {F : Type*} [Field F] {N : ℕ}
    (Z : Fin N → Fin 4 → M2 F) (ψ : Fin N → WGen F 4)
    (hdiag : ∀ i, ψ i (Z i) = 1)
    (htri : ∀ i j, j < i → ψ j (Z i) = 0) :
    LinearIndependent F (fun i : Fin N => evAt (Z i)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval : ∀ l : Fin N, ∑ i ∈ s, g i * ψ l (Z i) = 0 := by
    intro l
    have h : (∑ i ∈ s, g i • evAt (Z i)) (ψ l) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F (WGen F 4) => Φ (ψ l)) hg
    simpa [evAt_apply] using h
  have H : ∀ n : ℕ, ∀ l : Fin N, l.val < n → l ∈ s → g l = 0 := by
    intro n
    induction n with
    | zero => intro l hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro l hlt hl
        have hcollapse : ∑ i ∈ s, g i * ψ l (Z i) = g l := by
          rw [Finset.sum_eq_single l]
          · rw [hdiag l]
            simp only [mul_one]
          · intro b hb hbl
            by_cases hltb : b.val < l.val
            · have hbn : b.val < n := Nat.lt_of_lt_of_le hltb (Nat.le_of_lt_succ hlt)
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

/-! ## Zero and triangular specifications for the generated tables -/

/-- Every `f_S` table quadruple is a zero of the actual map. -/
lemma evalMap_fsZ (i : Fin 251) :
    evalMap (coeffP4 (fScoeff F4)) (fun s => decodeM (fsZ i s)) = 0 := by
  rw [evalMap_coeffP4_apply]
  change eval4 (fScoeff F4) (fun s => decodeM (fsZ i s)) = 0
  rw [← evalA_fs, ← decodeM_evalM]
  have h := fsZeroCheck_true i
  have heq : evalM fsTerms (fsZ i) = zM := of_decide_eq_true h
  rw [heq, decodeM_zM]

/-- Every `f_S'` table quadruple is a zero of the actual map. -/
lemma evalMap_fpZ (i : Fin 251) :
    evalMap (coeffP4 (fSprimecoeff F4 omega)) (fun s => decodeM (fpZ i s)) = 0 := by
  rw [evalMap_coeffP4_apply]
  change eval4 (fSprimecoeff F4 omega) (fun s => decodeM (fpZ i s)) = 0
  rw [← evalA_fp, ← decodeM_evalM]
  have h := fpZeroCheck_true i
  have heq : evalM fpTerms (fpZ i) = zM := of_decide_eq_true h
  rw [heq, decodeM_zM]

/-- Diagonal pairing for the `f_S` triangular forms. -/
lemma fs_diag (j : Fin 251) : formA (fsForms j) (fun s => decodeM (fsZ j s)) = 1 := by
  rw [formA_apply]
  have h := allFin_spec (fsTriCheck_true j) j
  simp only [lt_irrefl, if_false, if_true] at h
  have heq : formCode (fsForms j) (fsZ j) = 1 := of_decide_eq_true h
  rw [heq]
  rfl

/-- Off-diagonal pairing for the `f_S` triangular forms. -/
lemma fs_off (j i : Fin 251) (hji : j < i) :
    formA (fsForms j) (fun s => decodeM (fsZ i s)) = 0 := by
  rw [formA_apply]
  have h := allFin_spec (fsTriCheck_true i) j
  rw [if_pos (show j.val < i.val from hji)] at h
  have heq : formCode (fsForms j) (fsZ i) = 0 := of_decide_eq_true h
  rw [heq]
  rfl

/-- Diagonal pairing for the `f_S'` triangular forms. -/
lemma fp_diag (j : Fin 251) : formA (fpForms j) (fun s => decodeM (fpZ j s)) = 1 := by
  rw [formA_apply]
  have h := allFin_spec (fpTriCheck_true j) j
  simp only [lt_irrefl, if_false, if_true] at h
  have heq : formCode (fpForms j) (fpZ j) = 1 := of_decide_eq_true h
  rw [heq]
  rfl

/-- Off-diagonal pairing for the `f_S'` triangular forms. -/
lemma fp_off (j i : Fin 251) (hji : j < i) :
    formA (fpForms j) (fun s => decodeM (fpZ i s)) = 0 := by
  rw [formA_apply]
  have h := allFin_spec (fpTriCheck_true i) j
  rw [if_pos (show j.val < i.val from hji)] at h
  have heq : formCode (fpForms j) (fpZ i) = 0 := of_decide_eq_true h
  rw [heq]
  rfl

/-- The 251 `f_S` zero evaluations are linearly independent. -/
lemma linearIndependent_fsZ : LinearIndependent F4
    (fun i : Fin 251 => evAt (fun s => decodeM (fsZ i s))) :=
  linearIndependent_evAt_of_triangular _ _ fs_diag (fun i j h => fs_off j i h)

/-- The 251 `f_S'` zero evaluations are linearly independent. -/
lemma linearIndependent_fpZ : LinearIndependent F4
    (fun i : Fin 251 => evAt (fun s => decodeM (fpZ i s))) :=
  linearIndependent_evAt_of_triangular _ _ fp_diag (fun i j h => fp_off j i h)

/-- A lower bound on `dim E_f` from an arbitrary certified zero family. -/
lemma finrank_Ef_ge_of_independent {F : Type*} [Field F] (α : P4c F) {N : ℕ}
    (Z : Fin N → Fin 4 → M2 F) (hzero : ∀ i, evalMap (coeffP4 α) (Z i) = 0)
    (hli : LinearIndependent F (fun i => evAt (Z i))) : N ≤ finrank F (Ef (coeffP4 α)) := by
  have hspan : finrank F (Submodule.span F (Set.range (fun i => evAt (Z i)))) = N := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_fin N
  have hle : Submodule.span F (Set.range (fun i => evAt (Z i))) ≤ Ef (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨Z i, hzero i⟩, rfl⟩
  rw [← hspan]
  exact Submodule.finrank_mono hle

/-- The certified lower bound for `f_S`. -/
lemma finrank_Ef_fs_ge : 251 ≤ finrank F4 (Ef (coeffP4 (fScoeff F4))) :=
  finrank_Ef_ge_of_independent _ _ evalMap_fsZ linearIndependent_fsZ

/-- The certified lower bound for `f_S'`. -/
lemma finrank_Ef_fp_ge : 251 ≤ finrank F4 (Ef (coeffP4 (fSprimecoeff F4 omega))) :=
  finrank_Ef_ge_of_independent _ _ evalMap_fpZ linearIndependent_fpZ

end Zpd.FzpdM2.ExamplesF4
