import Research.Zpd.V0F4TransversalStatus
import Research.Zpd.F4LiftPositivity

/-!
# Kernel-checkable semantic certificates for selected `V₀/F₄` points

This private module keeps the computational model `GF4c` throughout.  The
matrix and sparse-form decoders below are proved by finite case splits; no
external evaluator or sampled rank assertion is used.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.Bits4
open Module

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.V0F4.StatusCert

open Zpd.FzpdM2.ExamplesF4Code
open Zpd.FzpdM2.ExamplesF4

/-- Decode the four field codes into the kernel-computable field `GF4c`. -/
def decode : C → GF4c := ![GF4c.zero, GF4c.one, GF4c.omega, GF4c.omegaOne]

/-- Decode a coded matrix into a matrix over `GF4c`. -/
def decodeM (x : CM) : M2 GF4c :=
  !![decode (x 0), decode (x 1); decode (x 2), decode (x 3)]

/-- Addition on codes agrees with addition in `GF4c`. -/
lemma decode_ca (i j : C) : decode (ca i j) = decode i + decode j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication on codes agrees with multiplication in `GF4c`. -/
lemma decode_cm (i j : C) : decode (cm i j) = decode i * decode j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The coded zero matrix decodes to zero. -/
lemma decodeM_zM : decodeM zM = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Matrix addition decodes to matrix addition. -/
lemma decodeM_addM (x y : CM) : decodeM (addM x y) = decodeM x + decodeM y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, addM, Matrix.add_apply, Matrix.of_apply, Fin.reduceFinMk,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, decode_ca] <;> rfl

/-- Scalar multiplication on a code matrix decodes to scalar multiplication. -/
lemma decodeM_smulM (s : C) (x : CM) : decodeM (smulM s x) = decode s • decodeM x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, smulM, Matrix.smul_apply, Matrix.of_apply, Fin.reduceFinMk,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, decode_cm,
      smul_eq_mul] <;> rfl

/-- Matrix multiplication on codes decodes to matrix multiplication. -/
lemma decodeM_mulM (x y : CM) : decodeM (mulM x y) = decodeM x * decodeM y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeM, mulM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, decode_ca, decode_cm] <;> rfl

/-- Word evaluation on code matrices decodes to the paper's `word4`. -/
lemma decodeM_wordM (j : Fin 24) (x : Fin 4 → CM) :
    decodeM (wordM (Zpd.M2Deg4.w4 j) x) =
      Zpd.M2Deg4.word4 j (fun s => decodeM (x s)) := by
  simp only [wordM, decodeM_mulM, Zpd.M2Deg4.word4, mul_assoc]

/-- Actual sparse quartic evaluation over `GF4c`. -/
def evalA (terms : List (Fin 24 × C)) (x : Fin 4 → M2 GF4c) : M2 GF4c :=
  terms.foldr (fun p acc => decode p.2 • Zpd.M2Deg4.word4 p.1 x + acc) 0

/-- Sparse evaluation commutes with decoding. -/
lemma decodeM_evalM (terms : List (Fin 24 × C)) (x : Fin 4 → CM) :
    decodeM (evalM terms x) = evalA terms (fun s => decodeM (x s)) := by
  induction terms with
  | nil => exact decodeM_zM
  | cons p ps ih =>
      simp only [evalM, evalA, List.foldr, decodeM_addM, decodeM_smulM,
        decodeM_wordM]
      exact congrArg (fun acc => decode p.2 •
        Zpd.M2Deg4.word4 p.1 (fun s => decodeM (x s)) + acc) ih

/-- A sparse coordinate form over `GF4c`. -/
noncomputable def formA (supp : List (Fin 256 × C)) : WGen GF4c 4 :=
  supp.foldr (fun p acc => decode p.2 • stdForm GF4c p.1 + acc) 0

/-- Entry functionals on a decoded matrix select its coded entry. -/
lemma eLM_decodeM (r : Fin 4) (x : CM) : eLM GF4c r (decodeM x) = decode (x r) := by
  fin_cases r <;> rfl

/-- Standard coordinate evaluation commutes with decoding. -/
lemma stdForm_decodeM (q : Fin 256) (z : Fin 4 → CM) :
    stdForm GF4c q (fun s => decodeM (z s)) = decode (coordCode q z) := by
  rw [stdForm_apply]
  simp only [coordCode, eLM_decodeM, decode_cm]

/-- Sparse-form evaluation commutes with decoding. -/
lemma formA_apply (supp : List (Fin 256 × C)) (z : Fin 4 → CM) :
    formA supp (fun s => decodeM (z s)) = decode (formCode supp z) := by
  induction supp with
  | nil => rfl
  | cons p ps ih =>
      simp only [formA, formCode, List.foldr, add_apply, _root_.smul_apply,
        stdForm_decodeM, decode_ca, decode_cm, smul_eq_mul]
      exact congrArg (fun v => decode p.2 * decode (coordCode p.1 z) + v) ih

/-- All decoded quadruples in a checked zero-block are zeros of the actual map. -/
lemma evalMap_zero_of_blocks {terms : List (Fin 24 × C)} {α : P4c GF4c}
    {Z : Fin 252 → Fin 4 → CM}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hb : ∀ b, F4LiftCount.ZeroBlock terms Z b = true) (i : Fin 252) :
    evalMap (coeffP4 α) (fun s => decodeM (Z i s)) = 0 := by
  rw [evalMap_coeffP4_apply]
  change eval4 α (fun s => decodeM (Z i s)) = 0
  rw [← heval, ← decodeM_evalM]
  have h := F4LiftCount.zeroRow_of_blocks hb i
  have hz : evalM terms (Z i) = zM := of_decide_eq_true h
  rw [hz, decodeM_zM]

/-- Diagonal pairing of decoded sparse forms and zero quadruples. -/
lemma diag_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, F4LiftCount.TriBlock Z forms b = true) (j : Fin 252) :
    formA (forms j) (fun s => decodeM (Z j s)) = 1 := by
  rw [formA_apply]
  have h := allFin_spec (F4LiftCount.triRow_of_blocks hb j) j
  simp only [lt_irrefl, if_false, if_true] at h
  have heq : formCode (forms j) (Z j) = 1 := of_decide_eq_true h
  rw [heq]
  rfl

/-- Off-diagonal pairing of decoded sparse forms and zero quadruples. -/
lemma off_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, F4LiftCount.TriBlock Z forms b = true) (j i : Fin 252) (hji : j < i) :
    formA (forms j) (fun s => decodeM (Z i s)) = 0 := by
  rw [formA_apply]
  have h := allFin_spec (F4LiftCount.triRow_of_blocks hb i) j
  rw [if_pos (show j.val < i.val from hji)] at h
  have heq : formCode (forms j) (Z i) = 0 := of_decide_eq_true h
  rw [heq]
  rfl

/-- The 252 decoded zero evaluations are linearly independent. -/
lemma linearIndependent_of_blocks {Z : Fin 252 → Fin 4 → CM}
    {forms : Fin 252 → List (Fin 256 × C)}
    (hb : ∀ b, F4LiftCount.TriBlock Z forms b = true) :
    LinearIndependent GF4c (fun i => evAt (fun s => decodeM (Z i s))) :=
  linearIndependent_evAt_of_triangular _ _ (diag_of_blocks hb)
    (fun i j h => off_of_blocks hb j i h)

/-- A checked zero/triangular certificate gives the required lower rank bound. -/
lemma finrank_Ef_ge_252_of_blocks {terms : List (Fin 24 × C)} {α : P4c GF4c}
    {Z : Fin 252 → Fin 4 → CM} {forms : Fin 252 → List (Fin 256 × C)}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hz : ∀ b, F4LiftCount.ZeroBlock terms Z b = true)
    (ht : ∀ b, F4LiftCount.TriBlock Z forms b = true) :
    252 ≤ finrank GF4c (Zpd.FzpdM2.Ef (coeffP4 α)) := by
  exact Zpd.FzpdM2.ExamplesF4.finrank_Ef_ge_of_independent
    (F := GF4c) α (fun i s => decodeM (Z i s))
    (evalMap_zero_of_blocks (terms := terms) (α := α) (Z := Z) heval hz)
    (linearIndependent_of_blocks (Z := Z) (forms := forms) ht)

/-- A complete positive certificate for a `GF4c` quartic. -/
theorem isFZPD4_of_blocks {terms : List (Fin 24 × C)} {α : P4c GF4c}
    {Z : Fin 252 → Fin 4 → CM} {forms : Fin 252 → List (Fin 256 × C)}
    (heval : ∀ x, evalA terms x = eval4 α x)
    (hz : ∀ b, F4LiftCount.ZeroBlock terms Z b = true)
    (ht : ∀ b, F4LiftCount.TriBlock Z forms b = true)
    (hrf : Zpd.FzpdM2.rf (coeffP4 α) = 4) : IsFZPD4 α := by
  have hge : 252 ≤ finrank GF4c (Zpd.FzpdM2.Ef (coeffP4 α)) :=
    finrank_Ef_ge_252_of_blocks heval hz ht
  have hdim : finrank GF4c ((Zpd.FzpdM2.Uf (coeffP4 α)).dualAnnihilator) = 252 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Zpd.FzpdM2.Uf (coeffP4 α))
    have hW := finrank_WGen (F := GF4c) (m := 4)
    rw [← Zpd.FzpdM2.rf_eq_finrank_Uf (coeffP4 α), hrf, hW] at hsum
    have hpow : (4 : ℕ) ^ 4 = 256 := rfl
    rw [hpow] at hsum
    exact Nat.add_left_cancel hsum
  have hle : finrank GF4c (Zpd.FzpdM2.Ef (coeffP4 α)) ≤ 252 := by
    have hmono := Submodule.finrank_mono (Zpd.FzpdM2.Ef_le_dualAnnihilator_Uf (coeffP4 α))
    rw [hdim] at hmono
    exact hmono
  have heq : finrank GF4c (Zpd.FzpdM2.Ef (coeffP4 α)) = 252 := Nat.le_antisymm hle hge
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply (isFZPDGen_iff_finrank_Ef (coeffP4 α)).mpr
  rw [heq, hrf]
  rfl

/-- Introduce a proved conjunction over a finite index type. -/
lemma allFin_intro {n : Nat} {p : Fin n → Bool} (h : ∀ i, p i = true) :
    Zpd.FZPDM2.Bits4.allFin n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Zpd.FZPDM2.Bits4.allFin]
      have hprev : Zpd.FZPDM2.Bits4.allFin n (fun i => p i.castSucc) = true :=
        ih (fun i => h i.castSucc)
      rw [hprev, h (Fin.last n)]
      rfl

end Zpd.FZPDM2.V0F4.StatusCert

#print axioms Zpd.FZPDM2.V0F4.StatusCert.isFZPD4_of_blocks
#print axioms Zpd.FZPDM2.V0F4.StatusCert.allFin_intro
