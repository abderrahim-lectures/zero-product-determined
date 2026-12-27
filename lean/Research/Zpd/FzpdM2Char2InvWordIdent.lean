import Research.Zpd.FzpdM2Char2InvField
import Research.Zpd.FzpdM2WordSpaceDecomp

/-!
# Word contractions and conjugation invariance for `cor:char2-invariant`

The first twenty rows of the semantic `V₂` basis are identified with trace
forms and entry contractions of the six ternary words.  The second half of the
module proves that simultaneous conjugation preserves the word space.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData
open Zpd.FzpdM2.TheoremB

variable {F : Type*} [Field F]

/-- The permutation order used by the external characteristic-two table. -/
def permsP37 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

/-- Convert the external permutation order to the `Zpd.w`/`perms3` order. -/
def p37ToLean : List Nat := [0,1,5,4,2,3]

/-- Integer evaluation of the twenty selected word contractions.  The first
two are traces; the remaining eighteen are entries `00,01,10` of each word. -/
def wordNewT (j q : Nat) : Int :=
  if j = 0 then
    (wordEvalL (permsP37.getD 0 (0,1,2)) (tripleUnit q)).getD 0 0 +
      (wordEvalL (permsP37.getD 0 (0,1,2)) (tripleUnit q)).getD 3 0
  else if j = 1 then
    (wordEvalL (permsP37.getD 1 (0,1,2)) (tripleUnit q)).getD 0 0 +
      (wordEvalL (permsP37.getD 1 (0,1,2)) (tripleUnit q)).getD 3 0
  else
    (wordEvalL (permsP37.getD ((j-2)/3) (0,1,2)) (tripleUnit q)).getD ((j-2)%3) 0

/-- Kernel check that the stored first twenty rows are the selected word
contractions. -/
def wordNewCheck : Bool := allFin 20 (fun j => allFin 64 (fun q =>
  decide (entry wordRows j.val q.val = wordNewT j.val q.val)))

/-- The word-row table check is true by kernel reduction. -/
theorem wordNewCheck_true : wordNewCheck = true := by rfl

/-- Kernel check that the first twenty `V₂` rows are exactly `wordRows`. -/
def prefixCheck : Bool := allFin 20 (fun j => allFin 64 (fun q =>
  decide (entryN v2Rows j.val q.val = entryN wordRows j.val q.val)))

/-- The prefix table check is true by kernel reduction. -/
theorem prefixCheck_true : prefixCheck = true := by rfl

/-- The twenty word contractions in the order of the semantic `V₂` basis. -/
noncomputable def wordNewForm (j : Fin 20) : WGen F 3 :=
  if j.val = 0 then entryForm 0 0 + entryForm 0 3
  else if j.val = 1 then entryForm 1 0 + entryForm 1 3
  else entryForm (fin6OfNat (listNatGet p37ToLean ((j.val-2)/3)))
    (fin4OfNat ((j.val-2)%3))

/-- Coordinates of `wordNewForm` agree with the stored `wordRows` table. -/
lemma coordVec_wordNewForm (j : Fin 20) (q : Fin 64) :
    coordVec (wordNewForm (F := F) j) q = (entryN wordRows j.val q.val : F) := by
  have h := (allFin_true_iff 20 (fun j => allFin 64 (fun q =>
    decide (entry wordRows j.val q.val = wordNewT j.val q.val)))).mp
      wordNewCheck_true j
  have hq := (allFin_true_iff 64 (fun q =>
    decide (entry wordRows j.val q.val = wordNewT j.val q.val))).mp h q
  have hc : entry wordRows j.val q.val = wordNewT j.val q.val :=
    of_decide_eq_true hq
  have hcF := congrArg (fun z : Int => (z : F)) hc
  norm_num only [entry, Int.cast_natCast] at hcF
  rw [hcF]
  fin_cases j <;>
    norm_num [coordVec, wordNewForm, wordNewT, permsP37, p37ToLean,
      listNatGet, fin6OfNat, fin4OfNat, entryForm_unitTriple, perms3]

/-- The first twenty semantic basis coordinates are the stored word rows. -/
lemma v2Row_castAdd (j : Fin 20) (q : Fin 64) :
    v2Row (Fin.castAdd 5 j) q = entryN wordRows j.val q.val := by
  have h := (allFin_true_iff 20 (fun j => allFin 64 (fun q =>
    decide (entryN v2Rows j.val q.val = entryN wordRows j.val q.val)))).mp
      prefixCheck_true j
  have hq := (allFin_true_iff 64 (fun q =>
    decide (entryN v2Rows j.val q.val = entryN wordRows j.val q.val))).mp h q
  exact of_decide_eq_true hq

/-- The first twenty semantic basis forms are the selected word contractions. -/
lemma v2BasisForm_castAdd_eq [CharP F 2] (j : Fin 20) :
    v2BasisForm (F := F) (Fin.castAdd 5 j) = wordNewForm j := by
  apply coordVec_injective
  funext q
  rw [coordVec_v2BasisForm, coordVec_wordNewForm, v2Row_castAdd]

/-- Every entry contraction belongs to the word space. -/
lemma entryForm_mem_wordSpace (wi : Fin 6) (r : Fin 4) :
    entryForm (F := F) wi r ∈ WordSpace3 F := by
  rw [wordSpace_eq_span_wordFamily]
  exact entryForm_mem_wordFamilySpan wi r

/-- Each of the twenty selected word contractions belongs to `WordSpace3`. -/
lemma wordNewForm_mem (j : Fin 20) : wordNewForm (F := F) j ∈ WordSpace3 F := by
  by_cases h0 : j.val = 0
  · rw [wordNewForm, if_pos h0]
    exact add_mem (entryForm_mem_wordSpace 0 0) (entryForm_mem_wordSpace 0 3)
  by_cases h1 : j.val = 1
  · rw [wordNewForm, if_neg h0, if_pos h1]
    exact add_mem (entryForm_mem_wordSpace 1 0) (entryForm_mem_wordSpace 1 3)
  · rw [wordNewForm, if_neg h0, if_neg h1]
    exact entryForm_mem_wordSpace _ _

section CharTwo

variable [CharP F 2]

/-- In characteristic two, `gMat t` is its own inverse. -/
lemma gMat_mul_self (t : F) : gMat t * gMat t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gMat, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      CharTwo.add_self_eq_zero]

/-- Conjugating a word contraction changes only its output linear functional. -/
lemma conjForm3_wordGenerator (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (σ : Equiv.Perm (Fin 3)) (τ : M2 F →ₗ[F] F) :
    conjForm3 P Q (τ.compMultilinearMap (wordMap (F := F) σ)) =
      (τ.comp (conjLM P Q)).compMultilinearMap (wordMap (F := F) σ) := by
  apply MultilinearMap.ext
  intro x
  rw [conjForm3_apply]
  change τ (wordMap (F := F) σ (fun i => P * x i * Q)) = _
  rw [wordMap_apply_wordEval, Zpd.FzpdM2.TheoremB.wordEval_conj P Q hPQ hQP]
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    wordMap_apply_wordEval]
  rfl

/-- The word space is stable under simultaneous conjugation by `gMat t`. -/
lemma wordSpace_conj (t : F) (v : WGen F 3) (hv : v ∈ WordSpace3 F) :
    conjForm3 (gMat t) (gMat t) v ∈ WordSpace3 F := by
  have hg : gMat t * gMat t = 1 := gMat_mul_self t
  have hadd (a b : WGen F 3) :
      conjForm3 (gMat t) (gMat t) (a + b) =
        conjForm3 (gMat t) (gMat t) a + conjForm3 (gMat t) (gMat t) b := by
    ext x
    rfl
  have hsmul (c : F) (a : WGen F 3) :
      conjForm3 (gMat t) (gMat t) (c • a) =
        c • conjForm3 (gMat t) (gMat t) a := by
    ext x
    rfl
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨p, rfl⟩
    rw [conjForm3_wordGenerator _ _ hg hg]
    exact Submodule.subset_span
      ⟨⟨p.1, p.2.comp (conjLM (gMat t) (gMat t))⟩, rfl⟩
  · rw [show conjForm3 (gMat t) (gMat t) (0 : WGen F 3) = 0 by ext x; rfl]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [hadd]
    exact add_mem ha hb
  · intro c a _ ha
    rw [hsmul]
    exact Submodule.smul_mem _ c ha

/-- The word space is contained in the binary universal-zero base-change space. -/
lemma wordSpace_le_V2base : WordSpace3 F ≤ V2base F := by
  intro v hv
  have h := wordSpace_le_V2sub hv
  rw [mem_V2sub] at h
  rw [mem_V2base]
  intro x _hxBinary hxUniversal
  exact h x hxUniversal

end CharTwo

end Zpd.FzpdM2.Char2Invariant
