import Research.Zpd.FzpdM2TheoremB
import Research.Zpd.FzpdM2WordSpaceData

/-!
# Coordinates for the word-space certificates

This module interprets the integer certificate data in an arbitrary field.
Casting flattened integer matrices commutes with multiplication, trace, and
pure-tensor coordinates.  All later rank arguments use these semantic lemmas
rather than expanding hundreds of matrix computations independently.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.WordSpace

open Zpd.FzpdM2
open Zpd.FzpdM2.WordSpaceData
open Zpd.FzpdM2.TheoremB

variable {F : Type*} [Field F]

/-- Reduction of a natural number to `Fin 4`. -/
def fin4OfNat (q : Nat) : Fin 4 :=
  ⟨q % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Reduction of a natural number to `Fin 6`. -/
def fin6OfNat (q : Nat) : Fin 6 :=
  ⟨q % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The flattened row-major matrix-entry index associated to `q`. -/
def entryOfNat (q : Nat) : Fin 2 × Fin 2 :=
  finProdFinEquiv.symm (fin4OfNat q)

/-- A flattened integer `2 × 2` matrix, cast entrywise into `F`. -/
def matZ (a : List Int) : M2 F :=
  !![(a.getD 0 0 : F), (a.getD 1 0 : F);
     (a.getD 2 0 : F), (a.getD 3 0 : F)]

/-- Casting flattened matrices commutes with multiplication. -/
lemma matZ_mul (a b : List Int) :
    matZ (F := F) (zMulL a b) = matZ (F := F) a * matZ (F := F) b := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [matZ, zMulL, Matrix.mul_apply, Fin.sum_univ_two]

/-- A list of three flattened matrices, cast entrywise into `F`. -/
def castTriple (Z : List (List Int)) : Fin 3 → M2 F :=
  fun s => matZ (Z.getD s.val [])

/-- Casting commutes with each of the six ternary word evaluations. -/
lemma wordEval_cast (wi : Fin 6) (Z : List (List Int)) :
    matZ (wordEvalL (perms3.getD wi.val (0, 1, 2)) Z) =
      Zpd.wordEval F (Zpd.w wi) (castTriple Z) := by
  fin_cases wi <;>
    norm_num [wordEvalL, perms3, castTriple, matZ_mul, Zpd.wordEval,
      Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
      Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
      Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
      Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2]

/-- The basis triple indexed by a base-four natural number. -/
def basisTriple (q : Nat) : Fin 3 → M2 F := castTriple (tripleUnit q)

/-- A multilinear coordinate form attached to three flattened matrix entries. -/
noncomputable def coordForm (v : Fin 3 → Nat) : WGen F 3 :=
  Basis.multilinearMap
    (fun _ : Fin 3 => Matrix.stdBasis F (Fin 2) (Fin 2))
    (Basis.singleton Unit F)
    ((fun s => entryOfNat (v s)), Unit.unit)

/-- Evaluation of a coordinate form is the product of the three selected
matrix entries. -/
lemma coordForm_apply (v : Fin 3 → Nat) (x : Fin 3 → M2 F) :
    coordForm v x = ∏ s : Fin 3,
      x s (entryOfNat (v s)).1 (entryOfNat (v s)).2 := by
  simp only [coordForm, Basis.multilinearMap_apply_apply]
  norm_num [Matrix.stdBasis]

/-- The pure-tensor coordinate attached to a base-four index. -/
noncomputable def pureCoord (q : Nat) : WGen F 3 :=
  coordForm ![q % 4, (q / 4) % 4, (q / 16) % 4]

/-- The entry contraction of a word at a flattened matrix-entry index. -/
noncomputable def entryForm (wi : Fin 6) (r : Fin 4) : WGen F 3 :=
  (Matrix.entryLinearMap F F (entryOfNat r.val).1 (entryOfNat r.val).2).compMultilinearMap
    (wordMap (F := F) (Zpd.w wi))

/-- Evaluation of an entry contraction exposes the word product. -/
lemma entryForm_apply (wi : Fin 6) (r : Fin 4) (x : Fin 3 → M2 F) :
    entryForm wi r x = Zpd.wordEval F (Zpd.w wi) x
      (entryOfNat r.val).1 (entryOfNat r.val).2 := by
  simp only [entryForm, LinearMap.compMultilinearMap_apply,
    Matrix.entryLinearMap_apply, wordMap_apply_wordEval]

/-- The selected entry of a cast matrix is the cast of its list entry. -/
lemma matZ_entry (a : List Int) (r : Fin 4) :
    (matZ a) (entryOfNat r.val).1 (entryOfNat r.val).2 = (a.getD r.val 0 : F) := by
  fin_cases r <;> rfl

/-- The selected natural-number entry of a cast matrix, with a redundant
modulo-four index removed. -/
lemma matZ_entry_ofNat (a : List Int) (q : Nat) :
    (matZ a) (entryOfNat q).1 (entryOfNat q).2 = (a.getD (q % 4) 0 : F) := by
  simpa only [entryOfNat, fin4OfNat, Nat.mod_mod] using
    (matZ_entry (F := F) a (fin4OfNat q))

/-- Entry contractions on basis triples agree with the integer word tables. -/
lemma entryForm_basisTriple (wi : Fin 6) (r : Fin 4) (q : Nat) :
    entryForm wi r (basisTriple q) =
      ((wordEvalL (perms3.getD wi.val (0, 1, 2)) (tripleUnit q)).getD r.val 0 : F) := by
  rw [entryForm_apply, basisTriple, ← wordEval_cast]
  exact matZ_entry _ r

/-- The word-index converters do not change any selected certificate index. -/
lemma wordWi_val (k : Fin 20) :
    (fin6OfNat (listNatGet wordWiNat k.val)).val = listNatGet wordWiNat k.val := by
  fin_cases k <;> rfl

/-- The entry-index converters do not change any selected certificate index. -/
lemma wordR_val (k : Fin 20) :
    (fin4OfNat (listNatGet wordRNat k.val)).val = listNatGet wordRNat k.val := by
  fin_cases k <;> rfl

/-- The selected twenty entry contractions compute `wordMVal` after casting. -/
lemma entryForm_wordMVal (k i : Fin 20) :
    entryForm (fin6OfNat (listNatGet wordWiNat k.val))
      (fin4OfNat (listNatGet wordRNat k.val))
      (basisTriple (listNatGet wordCols i.val)) = (wordMVal k.val i.val : F) := by
  rw [entryForm_basisTriple]
  simp only [wordMVal, wordWi_val, wordR_val]

/-- Trace of a cast matrix is the cast of the sum of its diagonal entries. -/
lemma matZ_trace (a : List Int) :
    traceM (matZ a) = ((a.getD 0 0 + a.getD 3 0 : Int) : F) := by
  norm_num [matZ, traceM]

/-- Trace-multiplication on cast matrices agrees with `traceMulL`. -/
lemma matZ_traceMul (S W : List Int) :
    traceM (matZ S * matZ W) = (traceMulL S W : F) := by
  norm_num [matZ, traceMulL, traceM, Matrix.mul_apply, Fin.sum_univ_two, add_assoc]

/-- Trace of a word on a cast triple agrees with its integer diagonal sum. -/
lemma trace_word_cast (wi : Fin 6) (Z : List (List Int)) :
    traceM (Zpd.wordEval F (Zpd.w wi) (castTriple Z)) =
      (((wordEvalL (perms3.getD wi.val (0, 1, 2)) Z).getD 0 0 +
        (wordEvalL (perms3.getD wi.val (0, 1, 2)) Z).getD 3 0 : Int) : F) := by
  rw [← wordEval_cast, matZ_trace]

/-- Trace-multiplication against a word agrees with integer evaluation. -/
lemma traceMul_word_cast (S : List Int) (wi : Fin 6) (Z : List (List Int)) :
    traceM (matZ S * Zpd.wordEval F (Zpd.w wi) (castTriple Z)) =
      (traceMulL S (wordEvalL (perms3.getD wi.val (0, 1, 2)) Z) : F) := by
  rw [← wordEval_cast, matZ_traceMul]

/-- One of the twenty forms in the odd-characteristic decomposition. -/
noncomputable def decForm (j : Nat) : WGen F 3 :=
  if listNatGet decType j = 0 then
    (traceLM F).compMultilinearMap
      (wordMap (F := F) (Zpd.w (fin6OfNat (listNatGet decWiNat j))))
  else
    (traceMulLM (matZ (decSrows.getD j []))).compMultilinearMap
      (wordMap (F := F) (Zpd.w (fin6OfNat (listNatGet decWiNat j))))

/-- The decomposition word-index converter is the identity on table entries. -/
lemma decWi_val (j : Fin 20) :
    (fin6OfNat (listNatGet decWiNat j.val)).val = listNatGet decWiNat j.val := by
  fin_cases j <;> rfl

/-- Evaluation of the decomposition forms on basis triples agrees with the
integer table `decMVal`. -/
lemma decForm_basisTriple (j : Fin 20) (q : Nat) :
    decForm j.val (basisTriple (listNatGet decCols q)) = (decMVal j.val q : F) := by
  by_cases h : listNatGet decType j.val = 0
  · simp only [decForm, decMVal, h, basisTriple, ite_true,
      LinearMap.compMultilinearMap_apply, traceLM_apply, wordMap_apply_wordEval]
    rw [trace_word_cast, decWi_val]
  · simp only [decForm, decMVal, h, basisTriple, ite_false,
      LinearMap.compMultilinearMap_apply, traceMulLM, wordMap_apply_wordEval]
    change traceM (matZ (decSrows.getD j.val []) *
      Zpd.wordEval F (Zpd.w (fin6OfNat (listNatGet decWiNat j.val)))
        (castTriple (tripleUnit (listNatGet decCols q)))) = _
    rw [traceMul_word_cast, decWi_val]

/-- The `i`-th integral universal-zero triple, cast into `F`. -/
def uzTriple (i : Nat) : Fin 3 → M2 F := castTriple (uzTriples.getD i [])

/-- Pure coordinates on a universal-zero triple agree with `uzT`. -/
lemma pureCoord_uzTriple (i q : Nat) :
    pureCoord q (uzTriple i) = (uzT i q : F) := by
  simp only [pureCoord, coordForm_apply, Fin.prod_univ_three, uzT, uzTriple,
    castTriple, matZ_entry_ofNat, uzMat, Int.cast_mul, Nat.mod_mod,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.val_zero, Nat.div_one]
  norm_num

end Zpd.FzpdM2.WordSpace

/- Axiom audit for every declaration introduced by this module. -/
#print axioms Zpd.FzpdM2.WordSpace.fin4OfNat
#print axioms Zpd.FzpdM2.WordSpace.fin6OfNat
#print axioms Zpd.FzpdM2.WordSpace.entryOfNat
#print axioms Zpd.FzpdM2.WordSpace.matZ
#print axioms Zpd.FzpdM2.WordSpace.matZ_mul
#print axioms Zpd.FzpdM2.WordSpace.castTriple
#print axioms Zpd.FzpdM2.WordSpace.wordEval_cast
#print axioms Zpd.FzpdM2.WordSpace.basisTriple
#print axioms Zpd.FzpdM2.WordSpace.coordForm
#print axioms Zpd.FzpdM2.WordSpace.coordForm_apply
#print axioms Zpd.FzpdM2.WordSpace.pureCoord
#print axioms Zpd.FzpdM2.WordSpace.entryForm
#print axioms Zpd.FzpdM2.WordSpace.entryForm_apply
#print axioms Zpd.FzpdM2.WordSpace.matZ_entry
#print axioms Zpd.FzpdM2.WordSpace.matZ_entry_ofNat
#print axioms Zpd.FzpdM2.WordSpace.entryForm_basisTriple
#print axioms Zpd.FzpdM2.WordSpace.wordWi_val
#print axioms Zpd.FzpdM2.WordSpace.wordR_val
#print axioms Zpd.FzpdM2.WordSpace.entryForm_wordMVal
#print axioms Zpd.FzpdM2.WordSpace.matZ_trace
#print axioms Zpd.FzpdM2.WordSpace.matZ_traceMul
#print axioms Zpd.FzpdM2.WordSpace.trace_word_cast
#print axioms Zpd.FzpdM2.WordSpace.traceMul_word_cast
#print axioms Zpd.FzpdM2.WordSpace.decForm
#print axioms Zpd.FzpdM2.WordSpace.decWi_val
#print axioms Zpd.FzpdM2.WordSpace.decForm_basisTriple
#print axioms Zpd.FzpdM2.WordSpace.uzTriple
#print axioms Zpd.FzpdM2.WordSpace.pureCoord_uzTriple
