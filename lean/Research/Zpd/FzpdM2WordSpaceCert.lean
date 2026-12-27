import Research.Zpd.FzpdM2WordSpaceCore

/-!
# Field-valued word-space certificates

The Boolean checks in `WordSpaceData` are converted into identities over an
arbitrary field.  A right-inverse extraction lemma turns the word and
decomposition tables into linear-independence proofs.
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

/-- Casting a `sumFinZ` sum gives the corresponding finite sum in `F`. -/
lemma sumFinZ_cast (n : Nat) (f : Fin n → Int) :
    ((sumFinZ n f : Int) : F) = ∑ i : Fin n, (f i : F) := by
  induction n with
  | zero => norm_num [sumFinZ]
  | succ n ih =>
      rw [sumFinZ, Fin.sum_univ_castSucc, Int.cast_add, ih]

/-- The stored word matrix agrees with actual entry contractions. -/
lemma wordMrow_cast (k i : Fin 20) :
    (rowGet wordMrows k.val i.val : F) =
      entryForm (fin6OfNat (listNatGet wordWiNat k.val))
        (fin4OfNat (listNatGet wordRNat k.val))
        (basisTriple (listNatGet wordCols i.val)) := by
  have h := (allFin_true_iff 20 (fun k => allFin 20 (fun i =>
    decide (rowGet wordMrows k.val i.val = wordMVal k.val i.val)))).mp
      wordMCheck_true k
  have hi := (allFin_true_iff 20 (fun i =>
    decide (rowGet wordMrows k.val i.val = wordMVal k.val i.val))).mp h i
  rw [of_decide_eq_true hi, entryForm_wordMVal]

/-- The stored word right inverse is a right inverse over every field. -/
lemma word_inverse (k l : Fin 20) :
    ∑ i : Fin 20, (rowGet wordMrows k.val i.val : F) *
      (rowGet wordUrows i.val l.val : F) = if k = l then 1 else 0 := by
  have h := (allFin_true_iff 20 (fun k => allFin 20 (fun l =>
    decide (sumFinZ 20 (fun i => rowGet wordMrows k.val i.val *
      rowGet wordUrows i.val l.val) = if k = l then 1 else 0)))).mp
      wordCheck_true k
  have hl := (allFin_true_iff 20 (fun l =>
    decide (sumFinZ 20 (fun i => rowGet wordMrows k.val i.val *
      rowGet wordUrows i.val l.val) = if k = l then 1 else 0))).mp h l
  have hc := congrArg (fun z : Int => (z : F)) (of_decide_eq_true hl)
  simpa only [sumFinZ_cast, Int.cast_mul, apply_ite, Int.cast_one, Int.cast_zero] using hc

/-- The stored decomposition matrix agrees with actual decomposition forms. -/
lemma decMrow_cast (j i : Fin 20) :
    (rowGet decMrows j.val i.val : F) =
      decForm j.val (basisTriple (listNatGet decCols i.val)) := by
  have h := (allFin_true_iff 20 (fun j => allFin 20 (fun i =>
    decide (rowGet decMrows j.val i.val = decMVal j.val i.val)))).mp
      decMCheck_true j
  have hi := (allFin_true_iff 20 (fun i =>
    decide (rowGet decMrows j.val i.val = decMVal j.val i.val))).mp h i
  rw [of_decide_eq_true hi, decForm_basisTriple]

/-- The decomposition right inverse has diagonal value two over every field. -/
lemma dec_inverse (j l : Fin 20) :
    ∑ i : Fin 20, (rowGet decMrows j.val i.val : F) *
      (rowGet decUrows i.val l.val : F) = if j = l then 2 else 0 := by
  have h := (allFin_true_iff 20 (fun j => allFin 20 (fun l =>
    decide (sumFinZ 20 (fun i => rowGet decMrows j.val i.val *
      rowGet decUrows i.val l.val) = if j = l then 2 else 0)))).mp
      decCheck_true j
  have hl := (allFin_true_iff 20 (fun l =>
    decide (sumFinZ 20 (fun i => rowGet decMrows j.val i.val *
      rowGet decUrows i.val l.val) = if j = l then 2 else 0))).mp h l
  have hc := congrArg (fun z : Int => (z : F)) (of_decide_eq_true hl)
  simpa only [sumFinZ_cast, Int.cast_mul, apply_ite, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat] using hc

/-- A zero row combination combined with a nonzero diagonal right inverse
forces the corresponding coefficient to vanish. -/
lemma coeff_zero_of_rightInverse_diag {n m : Nat} (g : Fin n → F)
    (M : Fin n → Fin m → F) (U : Fin m → Fin n → F) (c : Fin n → F)
    (hc : ∀ k, c k ≠ 0)
    (hInv : ∀ l k, ∑ i : Fin m, M l i * U i k = if l = k then c k else 0)
    (hzero : ∀ i, ∑ l : Fin n, g l * M l i = 0) (k : Fin n) : g k = 0 := by
  have hk : c k * g k = 0 := by
    calc
      c k * g k = ∑ l : Fin n, g l * (if l = k then c k else 0) := by
        symm
        rw [Finset.sum_eq_single k]
        · simp only [ite_true, mul_comm]
        · intro l _ hlk
          simp only [if_neg hlk, mul_zero]
        · intro hk'
          exact False.elim (hk' (Finset.mem_univ k))
      _ = ∑ l : Fin n, g l * (∑ i : Fin m, M l i * U i k) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hInv l k]
      _ = ∑ i : Fin m, (∑ l : Fin n, g l * M l i) * U i k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero i, zero_mul]
  exact (mul_eq_zero.mp hk).resolve_left (hc k)

/-- The twenty selected entry contractions are linearly independent. -/
lemma wordFamily_independent : LinearIndependent F (fun k : Fin 20 =>
    entryForm (F := F) (fin6OfNat (listNatGet wordWiNat k.val))
      (fin4OfNat (listNatGet wordRNat k.val))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  apply coeff_zero_of_rightInverse_diag g
    (fun k i => (rowGet wordMrows k.val i.val : F))
    (fun i k => (rowGet wordUrows i.val k.val : F)) (fun _ => 1)
    (fun _ => one_ne_zero) (fun l k => by rw [word_inverse]) _ k
  intro i
  have h := congrArg (fun ψ : WGen F 3 =>
    ψ (basisTriple (listNatGet wordCols i.val))) hg
  simpa only [MultilinearMap.sum_apply, MultilinearMap.smul_apply,
    MultilinearMap.zero_apply, ← wordMrow_cast, smul_eq_mul] using h

/-- The twenty decomposition forms are linearly independent when `2 ≠ 0`. -/
lemma decFamily_independent (h2 : (2 : F) ≠ 0) :
    LinearIndependent F (fun j : Fin 20 => decForm (F := F) j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  apply coeff_zero_of_rightInverse_diag g
    (fun j i => (rowGet decMrows j.val i.val : F))
    (fun i j => (rowGet decUrows i.val j.val : F)) (fun _ => 2)
    (fun _ => h2) (fun l k => by rw [dec_inverse]) _ k
  intro i
  have h := congrArg (fun ψ : WGen F 3 =>
    ψ (basisTriple (listNatGet decCols i.val))) hg
  simpa only [MultilinearMap.sum_apply, MultilinearMap.smul_apply,
    MultilinearMap.zero_apply, ← decMrow_cast, smul_eq_mul] using h

/-- The stored universal-zero tensor matrix agrees with pure coordinates. -/
lemma uzMrow_cast (i j : Fin 44) :
    (rowGet uzMrows i.val j.val : F) =
      pureCoord (listNatGet uzCols j.val) (uzTriple i.val) := by
  have h := (allFin_true_iff 44 (fun i => allFin 44 (fun j =>
    decide (rowGet uzMrows i.val j.val = uzT i.val (listNatGet uzCols j.val))))).mp
      uzMCheck_true i
  have hj := (allFin_true_iff 44 (fun j =>
    decide (rowGet uzMrows i.val j.val = uzT i.val (listNatGet uzCols j.val)))).mp h j
  rw [of_decide_eq_true hj, pureCoord_uzTriple]

/-- Casting a sparse separating row commutes with its definition. -/
lemma uzRowDot_cast (k i : Nat) :
    (uzRowDot k i : F) = (uzSupp.getD k []).foldr
      (fun p acc => (p.2 : F) * (rowGet uzMrows i p.1 : F) + acc) 0 := by
  unfold uzRowDot
  generalize uzSupp.getD k [] = l
  induction l with
  | nil => norm_num [List.foldr]
  | cons p l ih =>
      simp only [List.foldr_cons, Int.cast_add, Int.cast_mul, ih]

/-- The sparse universal-zero separation identity over an arbitrary field. -/
lemma uz_separation (k i : Fin 44) :
    (uzSupp.getD k.val []).foldr
      (fun p acc => (p.2 : F) * (rowGet uzMrows i.val p.1 : F) + acc) 0 =
        if i = k then (uzDs.getD k.val 0 : F) else 0 := by
  rw [← uzRowDot_cast]
  have h := (allFin_true_iff 44 (fun k => allFin 44 (fun i =>
    decide (uzRowDot k.val i.val = if i.val = k.val then uzDs.getD k.val 0 else 0)))).mp
      uzCheck_true k
  have hi := (allFin_true_iff 44 (fun i =>
    decide (uzRowDot k.val i.val = if i.val = k.val then uzDs.getD k.val 0 else 0))).mp h i
  rw [of_decide_eq_true hi]
  simp only [apply_ite, Int.cast_zero]
  by_cases hik : i = k
  · subst i
    simp only [ite_true]
  · have hval : i.val ≠ k.val := by
      intro h
      exact hik (Fin.ext h)
    simp only [hik, hval, ite_false]

/-- Flattening and unflattening a matrix-entry pair is the identity. -/
lemma entryOfNat_finProd (i j : Fin 2) :
    entryOfNat (finProdFinEquiv (i, j)).val = (i, j) := by
  unfold entryOfNat
  have hfin : fin4OfNat (finProdFinEquiv (i, j)).val = finProdFinEquiv (i, j) := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt (finProdFinEquiv (i, j)).isLt
  rw [hfin, Equiv.symm_apply_apply]

/-- A cast matrix with four zero flattened entries is zero. -/
lemma matZ_eq_zero_of_entries (a : List Int) (h : ∀ r : Fin 4, a.getD r.val 0 = 0) :
    matZ (F := F) a = 0 := by
  ext i j
  have he := matZ_entry (F := F) a (finProdFinEquiv (i, j))
  rw [h (finProdFinEquiv (i, j)), entryOfNat_finProd] at he
  simpa only [Int.cast_zero, Matrix.zero_apply] using he

/-- Every certified universal-zero triple really annihilates all six words. -/
lemma uz_word_zero (i : Fin 44) (wi : Fin 6) :
    Zpd.wordEval F (Zpd.w wi) (uzTriple i.val) = 0 := by
  have h := (allFin_true_iff 44 (fun i => allFin 6 (fun wi =>
    let pi := perms3.getD wi.val (0, 1, 2)
    allFin 4 (fun r => decide ((uzWordProd i.val pi).getD r.val 0 = 0))))).mp
      uzUnivZeroCheck_true i
  have hw := (allFin_true_iff 6 (fun wi =>
    let pi := perms3.getD wi.val (0, 1, 2)
    allFin 4 (fun r => decide ((uzWordProd i.val pi).getD r.val 0 = 0)))).mp h wi
  have hr := (allFin_true_iff 4 (fun r =>
    decide ((uzWordProd i.val (perms3.getD wi.val (0, 1, 2))).getD r.val 0 = 0))).mp hw
  change Zpd.wordEval F (Zpd.w wi) (castTriple (uzTriples.getD i.val [])) = 0
  rw [← wordEval_cast]
  apply matZ_eq_zero_of_entries
  intro r
  exact of_decide_eq_true (hr r)

end Zpd.FzpdM2.WordSpace

/- Axiom audit for every declaration introduced by this module. -/
#print axioms Zpd.FzpdM2.WordSpace.sumFinZ_cast
#print axioms Zpd.FzpdM2.WordSpace.wordMrow_cast
#print axioms Zpd.FzpdM2.WordSpace.word_inverse
#print axioms Zpd.FzpdM2.WordSpace.decMrow_cast
#print axioms Zpd.FzpdM2.WordSpace.dec_inverse
#print axioms Zpd.FzpdM2.WordSpace.coeff_zero_of_rightInverse_diag
#print axioms Zpd.FzpdM2.WordSpace.wordFamily_independent
#print axioms Zpd.FzpdM2.WordSpace.decFamily_independent
#print axioms Zpd.FzpdM2.WordSpace.uzMrow_cast
#print axioms Zpd.FzpdM2.WordSpace.uzRowDot_cast
#print axioms Zpd.FzpdM2.WordSpace.uz_separation
#print axioms Zpd.FzpdM2.WordSpace.entryOfNat_finProd
#print axioms Zpd.FzpdM2.WordSpace.matZ_eq_zero_of_entries
#print axioms Zpd.FzpdM2.WordSpace.uz_word_zero
