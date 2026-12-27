import Research.Zpd.FzpdM2Char3Eval
import Research.Zpd.FzpdM2Char3Coordinates
import Research.Zpd.FzpdM2TheoremB

/-!
# Semantic universal-zero triples for the characteristic-three certificate

This module converts the stored integer triples to ordinary matrices, proves
that all 42 base triples and the two shear-conjugated triples are universal
zeros, and evaluates the pure-tensor rows of `matM` in an arbitrary
characteristic-three field.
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

open Zpd.FzpdM2

variable {F : Type*} [Field F] [CharP F 3]

/-- A kernel check that every stored integer entry is nonnegative. -/
def uzNonnegCheck : Bool :=
  allFin 42 fun r => allFin 3 fun s => allFin 4 fun e =>
    decide (0 ≤ uzEntry r.val s.val e.val)

/-- The nonnegativity check reduces to true in the Lean kernel. -/
lemma uzNonnegCheck_true : uzNonnegCheck = true := by rfl

/-- Every stored integer entry is nonnegative. -/
lemma uzEntry_nonneg (r : Fin 42) (s : Fin 3) (e : Fin 4) :
    0 ≤ uzEntry r.val s.val e.val := by
  have hr := allFin_spec uzNonnegCheck_true r
  have hs := allFin_spec hr s
  have he := allFin_spec hs e
  exact of_decide_eq_true he

/-- Convert one stored triple to natural-number matrix entries modulo three. -/
def newNatTriple (r : Fin 42) : Fin 3 → Fin 4 → Nat :=
  fun s e => (uzEntry r.val s.val e.val).toNat

/-- The ordinary matrix triple associated with a stored base triple. -/
noncomputable def newTripleF (r : Fin 42) : Fin 3 → M2 F :=
  tripleF (F := F) (newNatTriple r)

/-- A kernel check that all six words vanish on every stored base triple. -/
def newUzCheck42 : Bool :=
  allFin 42 fun r => allFin 6 fun j =>
    isZeroVec (wordVec (wpat j) (newNatTriple r))

/-- The universal-zero check reduces to true in the Lean kernel. -/
lemma newUzCheck42_true : newUzCheck42 = true := by rfl

/-- Every encoded word product on a base triple is zero. -/
lemma newNatTriple_wordVec_zero (r : Fin 42) (j : Fin 6) (k : Fin 4) :
    wordVec (wpat j) (newNatTriple r) k = 0 := by
  have hr := allFin_spec newUzCheck42_true r
  have hj := allFin_spec hr j
  exact isZeroVec_true hj k

/-- Every base triple is a universal zero over every characteristic-three field. -/
lemma newTripleF_universalZero (r : Fin 42) :
    UniversalZero3 (F := F) (newTripleF r) := by
  intro j
  rw [wordEval_eq_wordMap]
  have hσ : (fun k => Zpd.w j k) = wpat j := by
    funext k
    exact (wpat_spec j k).symm
  change wordMap (F := F) (Zpd.w j) (tripleF (newNatTriple r)) = 0
  rw [wordMap_tripleF, hσ]
  apply matOfVec_eq_zero_of_forall
  exact newNatTriple_wordVec_zero r j

/-- The upper unipotent shear with parameter `t`. -/
def g3shear (t : F) : M2 F := !![1, t; 0, 1]

/-- The inverse upper unipotent shear with parameter `-t`. -/
def g3shearInv (t : F) : M2 F := !![1, -t; 0, 1]

/-- The two shear matrices are two-sided inverses. -/
lemma g3shear_inverse (t : F) :
    g3shearInv t * g3shear t = 1 ∧ g3shear t * g3shearInv t = 1 := by
  constructor <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [g3shear, g3shearInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- One of the two shear-conjugated base triples used in rows 42 and 43. -/
noncomputable def extraTriple (t : F) (k : Fin 2) : Fin 3 → M2 F :=
  let r : Fin 42 := if k = 0 then 2 else 15
  fun s => g3shearInv t * newTripleF r s * g3shear t

/-- Shear conjugation preserves universal zeros. -/
lemma extraTriple_universalZero (t : F) (k : Fin 2) :
    UniversalZero3 (F := F) (extraTriple t k) := by
  intro j
  let r : Fin 42 := if k = 0 then 2 else 15
  have hinv := g3shear_inverse (F := F) t
  change Zpd.wordEval F (Zpd.w j)
    (fun s => g3shearInv t * newTripleF r s * g3shear t) = 0
  rw [Zpd.FzpdM2.TheoremB.wordEval_conj (g3shearInv t) (g3shear t)
    hinv.1 hinv.2]
  rw [newTripleF_universalZero r j]
  simp only [Matrix.mul_zero, Matrix.zero_mul]

/-- All 44 certificate triples, split into 42 base rows and two shear rows. -/
noncomputable def certTriple (t : F) (r : Fin 44) : Fin 3 → M2 F :=
  Fin.addCases (fun b : Fin 42 => newTripleF b)
    (fun k : Fin 2 => extraTriple t k) r

/-- Every certificate triple is a universal zero over the extension field. -/
lemma certTriple_universalZero (t : F) (r : Fin 44) :
    UniversalZero3 (F := F) (certTriple t r) := by
  -- Split the row index explicitly, retaining the dependent motive.
  refine @Fin.addCases 42 2 (fun r => UniversalZero3 (F := F) (certTriple t r))
    (fun b => ?_) (fun k => ?_) r
  · simpa only [certTriple, Fin.addCases_left] using
      newTripleF_universalZero (F := F) b
  · fin_cases k
    · have hk : (⟨0, by norm_num⟩ : Fin 2) = 0 := by apply Fin.ext; rfl
      simpa only [certTriple, Fin.addCases_right, hk] using extraTriple_universalZero t 0
    · have hk : (⟨1, by norm_num⟩ : Fin 2) = 1 := by apply Fin.ext; rfl
      simpa only [certTriple, Fin.addCases_right, hk] using extraTriple_universalZero t 1

/-- Evaluate one entry of a stored base matrix. -/
lemma uzTriple_eval_entry (t : F) (r : Fin 42) (s : Fin 3) (i j : Fin 2) :
    evalCP t (uzTriple r s i j) = newTripleF r s i j := by
  change z3ToF (uzEntry r.val s.val (2 * i.val + j.val) : ZMod 3) + t * 0 = _
  rw [map_intCast, mul_zero, add_zero]
  have hidx : (idx4 i j).val = 2 * i.val + j.val := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hidx]
  simp only [newTripleF, tripleF_apply, matOfVec, newNatTriple]
  have hn := uzEntry_nonneg r s (idx4 i j)
  -- Cast the integer equality into `F`, then identify the nested integer/natural cast.
  have hz : uzEntry r.val s.val (idx4 i j).val =
      ((uzEntry r.val s.val (idx4 i j).val).toNat : Int) :=
    (Int.natCast_toNat_eq_self.mpr hn).symm
  have hf := congrArg (fun x : Int => (x : F)) hz
  simpa only [Int.cast_natCast] using hf

/-- Entrywise evaluation identifies a stored base matrix with `newTripleF`. -/
lemma uzTriple_eval (t : F) (r : Fin 42) (s : Fin 3) :
    (uzTriple r s).map (evalCP t) = newTripleF r s := by
  ext i j
  exact uzTriple_eval_entry t r s i j

/-- Evaluation sends the polynomial indeterminate to `t`. -/
lemma evalCP_xPoly (t : F) : evalCP t xPoly = t := by
  change z3ToF (F := F) 0 + t * (z3ToF 1 + t * 0) = t
  rw [map_zero, map_one, mul_zero, add_zero, zero_add, mul_one]

/-- Evaluation sends the negated polynomial indeterminate to `-t`. -/
lemma evalCP_negXPoly (t : F) : evalCP t negXPoly = -t := by
  change z3ToF (F := F) 0 + t * (z3ToF (-1) + t * 0) = -t
  rw [map_zero, map_neg, map_one, mul_zero, add_zero, zero_add, mul_neg, mul_one]

/-- Entrywise evaluation identifies the polynomial shear with `g3shear`. -/
lemma shear_eval (t : F) : shear.map (evalCP t) = g3shear t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shear, g3shear, Matrix.map_apply, evalCP_zero, evalCP_one,
      evalCP_xPoly]

/-- Entrywise evaluation identifies the inverse polynomial shear. -/
lemma shearInv_eval (t : F) : shearInv.map (evalCP t) = g3shearInv t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shearInv, g3shearInv, Matrix.map_apply, evalCP_zero, evalCP_one,
      evalCP_negXPoly]

/-- Entrywise evaluation identifies a shear-conjugated stored triple. -/
lemma uzExtra_eval (t : F) (k : Fin 2) (s : Fin 3) :
    (uzExtra k s).map (evalCP t) = extraTriple t k s := by
  simp only [uzExtra, extraTriple, evalCP_matMulCP, uzTriple_eval,
    shearInv_eval, shear_eval]

/-- Read a flattened matrix entry in an arbitrary field. -/
def entryF (z : M2 F) (e : Fin 4) : F :=
  match e.val with
  | 0 => z 0 0
  | 1 => z 0 1
  | 2 => z 1 0
  | _ => z 1 1

/-- Evaluation commutes with flattened matrix-entry selection. -/
lemma evalCP_matEntry (t : F) (z : Matrix (Fin 2) (Fin 2) CPoly) (e : Fin 4) :
    evalCP t (matEntry z e) = entryF (z.map (evalCP t)) e := by
  fin_cases e <;> rfl

/-- A pure-tensor coordinate after entrywise evaluation. -/
def tensorEntryF (z : Fin 3 → M2 F) (q : Fin 64) : F :=
  entryF (z 0) (entryIndex q 0) * entryF (z 1) (entryIndex q 1) *
    entryF (z 2) (entryIndex q 2)

/-- Evaluation commutes with formation of a pure-tensor coordinate. -/
lemma evalCP_tensorEntry (t : F) (z : Fin 3 → Matrix (Fin 2) (Fin 2) CPoly)
    (q : Fin 64) :
    evalCP t (tensorEntry (fun s e => matEntry (z s) (entryIndex q s)) q) =
      tensorEntryF (fun s => (z s).map (evalCP t)) q := by
  simp only [tensorEntry, tensorEntryF, evalCP_mul, evalCP_matEntry,
    Matrix.map_apply]

/-- A base row of `matME` is the pure-tensor row of its ordinary triple. -/
lemma matME_entry_base (t : F) (r : Fin 42) (q : Fin 64) :
    matME t (Fin.castLE (by norm_num) r) q =
      tensorEntryF (fun s => newTripleF r s) q := by
  -- Expose the mapped matrix entry before using its polynomial certificate.
  change evalCP t (matM (Fin.castLE (by norm_num) r) q) = _
  have h := polyEq_sound (F := F) t (matM_eq_semantic_base r q)
  rw [h, evalCP_tensorEntry]
  simp only [uzTriple_eval]

/-- Row 42 of `matME` is the first shear-conjugated pure-tensor row. -/
lemma matME_entry_extra0 (t : F) (q : Fin 64) :
    matME t 42 q = tensorEntryF (fun s => extraTriple t 0 s) q := by
  change evalCP t (matM 42 q) = _
  have h := polyEq_sound (F := F) t (matM_eq_semantic_extra0 q)
  rw [h, evalCP_tensorEntry]
  simp only [uzExtra_eval]

/-- Row 43 of `matME` is the second shear-conjugated pure-tensor row. -/
lemma matME_entry_extra1 (t : F) (q : Fin 64) :
    matME t 43 q = tensorEntryF (fun s => extraTriple t 1 s) q := by
  change evalCP t (matM 43 q) = _
  have h := polyEq_sound (F := F) t (matM_eq_semantic_extra1 q)
  rw [h, evalCP_tensorEntry]
  simp only [uzExtra_eval]

/-- Every row of `matME` is the pure-tensor row of `certTriple`. -/
lemma matME_entry_cert (t : F) (r : Fin 44) (q : Fin 64) :
    matME t r q = tensorEntryF (certTriple t r) q := by
  -- Use the same dependent base/shear split as for universal-zero semantics.
  refine @Fin.addCases 42 2
    (fun r => matME t r q = tensorEntryF (certTriple t r) q)
    (fun b => ?_) (fun k => ?_) r
  · have hb : (Fin.castAdd 2 b : Fin 44) = Fin.castLE (by norm_num) b := by
      apply Fin.ext
      rfl
    simp only [certTriple, Fin.addCases_left]
    rw [hb]
    exact matME_entry_base t b q
  · fin_cases k
    · have hk : (⟨0, by norm_num⟩ : Fin 2) = 0 := by apply Fin.ext; rfl
      have h42 : Fin.natAdd 42 (0 : Fin 2) = 42 := by apply Fin.ext; rfl
      simp only [certTriple, Fin.addCases_right]
      rw [hk, h42]
      exact matME_entry_extra0 t q
    · have hk : (⟨1, by norm_num⟩ : Fin 2) = 1 := by apply Fin.ext; rfl
      have h43 : Fin.natAdd 42 (1 : Fin 2) = 43 := by apply Fin.ext; rfl
      simp only [certTriple, Fin.addCases_right]
      rw [hk, h43]
      exact matME_entry_extra1 t q

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.newTripleF_universalZero
#print axioms Zpd.FzpdM2.Char3Cert.extraTriple_universalZero
#print axioms Zpd.FzpdM2.Char3Cert.certTriple_universalZero
#print axioms Zpd.FzpdM2.Char3Cert.uzExtra_eval
#print axioms Zpd.FzpdM2.Char3Cert.matME_entry_cert
