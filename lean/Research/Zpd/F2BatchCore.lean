import Research.Zpd.F2NegStack

/-!
# Bitsliced binary row-factor certificates

A natural number stores one Boolean coordinate for every representative.
This module evaluates all word slices and checks all proposed row factors in
parallel.  The Gaussian solver is only a proposer: the soundness theorem uses
only the independently checked row equations and the canonical unit table.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- Parallel XOR of finitely many natural-number bitvectors. -/
def xorNatFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, v => xorNatFin n (fun i => v i.castSucc) ^^^ v (Fin.last n)

/-- Bit extraction commutes with the parallel finite XOR. -/
lemma testBit_xorNatFin : ∀ (n : Nat) (v : Fin n → Nat) (i : Nat),
    Nat.testBit (xorNatFin n v) i = xorFin n (fun j => Nat.testBit (v j) i) := by
  intro n
  induction n with
  | zero =>
      intro v i
      rw [xorNatFin, xorFin, Nat.zero_testBit]
  | succ n ih =>
      intro v i
      rw [xorNatFin, Nat.testBit_xor, ih, xorFin]

/-- One word slice for every coefficient lane.  Bit `i` of `c j` says whether
lane `i` contains word `j`; the output bit `i` is that lane's slice bit `k`. -/
def packWordsB : (n : Nat) → (Fin n → Nat) → (Fin n → Fin 24) →
    Fin 16 → Fin 16 → Fin 16 → Nat → Nat
  | 0, _, _, _, _, _, _ => 0
  | n + 1, c, w, a, b, d, k =>
      packWordsB n (fun i => c i.castSucc) (fun i => w i.castSucc) a b d k ^^^
        (if (packFromTable unitPackTable (w (Fin.last n)) a b d).testBit k then
          c (Fin.last n) else 0)

/-- Bitwise specification of the packed word fold, before identifying the
unit-table entries with word evaluations. -/
lemma testBit_packWordsB : ∀ (n : Nat) (c : Fin n → Nat) (w : Fin n → Fin 24)
    (a b d : Fin 16) (k i : Nat),
    Nat.testBit (packWordsB n c w a b d k) i =
      xorFin n (fun j => Nat.testBit (c j) i &&
        Nat.testBit (packFromTable unitPackTable (w j) a b d) k) := by
  intro n
  induction n with
  | zero =>
      intro c w a b d k i
      rw [packWordsB, xorFin, Nat.zero_testBit]
  | succ n ih =>
      intro c w a b d k i
      rw [packWordsB, Nat.testBit_xor, ih, xorFin]
      cases h : (packFromTable unitPackTable (w (Fin.last n)) a b d).testBit k <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, ite_true, Nat.testBit_and,
          Nat.zero_testBit, Bool.xor_false, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false] <;> rfl

/-- All 24 reconstructed word slices, in structure-of-arrays form. -/
def codedPackB (c : Fin 24 → Nat) (a b d : Fin 16) (k : Nat) : Nat :=
  packWordsB 24 c id a b d k

/-- Extracting one lane gives the canonical `codedM4` matrix entry. -/
lemma codedPackB_spec (c : Fin 24 → Nat) (a b d : Fin 16) (r s : Fin 4) (i : Nat) :
    Nat.testBit (codedPackB c a b d (4 * r.val + s.val)) i =
      codedM4 (fun j => Nat.testBit (c j) i) a.val b.val d.val s r := by
  calc
    Nat.testBit (codedPackB c a b d (4 * r.val + s.val)) i =
        Nat.testBit (codedPackT (fun j => Nat.testBit (c j) i) a b d)
          (4 * r.val + s.val) := by
      rw [codedPackB, codedPackT, testBit_packWordsB, packWordsT_spec]
      simp only [id_eq, packFromTable_unitPackTable]
    _ = codedM4 (fun j => Nat.testBit (c j) i) a.val b.val d.val s r :=
      codedPackT_spec _ _ _ _ _ _

/-- The support selected by a Boolean function on tensor coordinates. -/
def suppOfMask (phi : Fin 256 → Bool) : List (Fin 256) :=
  (List.finRange 256).filter phi

/-- Folded support evaluation is the finite XOR of all selected coordinates. -/
lemma rawFormBit_filter_finRange : ∀ (n : Nat) (phi mon : Fin n → Bool),
    (((List.finRange n).filter phi).map mon).foldr Bool.xor false =
      xorFin n (fun q => phi q && mon q) := by
  intro n
  induction n with
  | zero =>
      intro phi mon
      rw [List.finRange_zero, List.filter_nil, List.map_nil, List.foldr_nil, xorFin]
  | succ n ih =>
      intro phi mon
      rw [List.finRange_succ_last, List.filter_append, List.map_append,
        List.foldr_append]
      have hhead := ih (fun q => phi q.castSucc) (fun q => mon q.castSucc)
      rw [List.filter_map, List.map_map]
      simp only [Function.comp_def]
      have hhead' :
          List.foldr Bool.xor false
            (List.map (fun x => mon x.castSucc)
              (List.filter (fun x => phi x.castSucc) (List.finRange n))) =
            xorFin n (fun q => phi q.castSucc && mon q.castSucc) := hhead
      have hfold : ∀ (l : List Bool) (t : Bool),
          l.foldr Bool.xor t = Bool.xor (l.foldr Bool.xor false) t := by
        intro l
        induction l with
        | nil =>
            intro t
            cases t <;> rfl
        | cons a l ih =>
            intro t
            rw [List.foldr_cons, ih t, List.foldr_cons]
            cases a <;> cases h : l.foldr Bool.xor false <;> cases t <;> rfl
      rw [hfold, hhead', xorFin]
      cases hp : phi (Fin.last n) <;>
        simp only [hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
          List.filter_nil, List.map_nil, List.foldr_nil, List.map_cons,
          List.foldr_cons, Bool.false_and, Bool.true_and, Bool.xor_false] <;> rfl

/-- Bitwise evaluation of the sparse support selected in every lane. -/
lemma rawFormBit_suppOfMask (phi : Fin 256 → Bool) (z : Fin 4 → Nat) :
    rawFormBit (suppOfMask phi) z = xorFin 256 (fun q => phi q && rawMonBit q z) := by
  exact rawFormBit_filter_finRange 256 phi (fun q => rawMonBit q z)

/-- One tensor-coordinate selector per lane, evaluated at one matrix tuple. -/
def rawFormBatch (phi : Fin 256 → Nat) (z : Fin 4 → Nat) : Nat :=
  xorNatFin 256 (fun q => if rawMonBit q z then phi q else 0)

/-- Extracting a lane of `rawFormBatch` gives the ordinary support evaluator. -/
lemma rawFormBatch_spec (phi : Fin 256 → Nat) (z : Fin 4 → Nat) (i : Nat) :
    Nat.testBit (rawFormBatch phi z) i =
      rawFormBit (suppOfMask (fun q => Nat.testBit (phi q) i)) z := by
  rw [rawFormBatch, testBit_xorNatFin, rawFormBit_suppOfMask]
  apply congrArg (xorFin 256)
  funext q
  cases h : rawMonBit q z <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, ite_true, Nat.testBit_and,
      Nat.zero_testBit, Bool.false_and, Bool.true_and,
      Bool.and_true, Bool.and_false] <;> rfl

/-- Bitwise complement on the supplied full-lane mask. -/
def laneNot (full x : Nat) : Nat := full ^^^ x

/-- Bitwise Boolean selection; the solver uses this instead of lane branches. -/
def laneIte (full c x y : Nat) : Nat := (c &&& x) ||| (laneNot full c &&& y)

/-- First-set selectors for four lane-valued bits. -/
def firstFour (full b0 b1 b2 b3 : Nat) : Fin 4 → Nat :=
  ![b0, laneNot full b0 &&& b1,
    laneNot full (b0 ||| b1) &&& b2,
    laneNot full (b0 ||| b1 ||| b2) &&& b3]

/-- Pivot candidates at or below the current column. -/
def pivotInputs (A : Fin 4 → Fin 5 → Nat) (col r : Fin 4) : Nat :=
  if col.val ≤ r.val then A r (col5 col) else 0

/-- One proposed pivot swap, performed independently in every lane. -/
def swapOne (full : Nat) (A : Fin 4 → Fin 5 → Nat) (col p : Fin 4)
    (conds : Fin 4 → Nat) (B : Fin 4 → Fin 5 → Nat) : Fin 4 → Fin 5 → Nat :=
  fun i j =>
    if i = col then laneIte full (conds p) (A p j) (B i j)
    else if i = p then laneIte full (conds p) (A col j) (B i j)
    else B i j

/-- Branchless pivot search, swap, normalization and elimination. -/
def pivotStepBatched (full : Nat) (A : Fin 4 → Fin 5 → Nat) (col : Fin 4) :
    Fin 4 → Fin 5 → Nat :=
  let bs : Fin 4 → Nat := ![pivotInputs A col 0, pivotInputs A col 1,
    pivotInputs A col 2, pivotInputs A col 3]
  let conds := firstFour full (bs 0) (bs 1) (bs 2) (bs 3)
  let A1 := swapOne full A col 3 conds (swapOne full A col 2 conds
    (swapOne full A col 1 conds (swapOne full A col 0 conds A)))
  let has := conds 0 ||| conds 1 ||| conds 2 ||| conds 3
  let A2 : Fin 4 → Fin 5 → Nat := fun i j =>
    if i = col then laneIte full has (A1 col (col5 col) &&& A1 i j) (A1 i j) else A1 i j
  let elim (target : Fin 4) (B : Fin 4 → Fin 5 → Nat) : Fin 4 → Fin 5 → Nat :=
    if target = col then B else fun i j =>
      if i = target then B i j ^^^ (B target (col5 col) &&& B col j) else B i j
  elim 3 (elim 2 (elim 1 (elim 0 A2)))

/-- Augment the four slice columns by the four functional columns. -/
def augmentBatched (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat) :
    Fin 4 → Fin 5 → Nat :=
  fun i j => if h : j.val < 4 then M ⟨j.val, h⟩ i else ell i

/-- Row combination for one of the sixteen four-bit candidates. -/
def rowCombNibble (u : Fin 16) (M : Fin 4 → Fin 4 → Nat) (r : Fin 4) : Nat :=
  xorNatFin 4 (fun s => if u.val.testBit s.val then M s r else 0)

/-- Lanes in which a candidate satisfies all four row equations. -/
def nibbleValid (full : Nat) (u : Fin 16) (M : Fin 4 → Fin 4 → Nat)
    (ell : Fin 4 → Nat) : Nat :=
  (laneNot full (rowCombNibble u M 0 ^^^ ell 0)) &&&
    (laneNot full (rowCombNibble u M 1 ^^^ ell 1)) &&&
    (laneNot full (rowCombNibble u M 2 ^^^ ell 2)) &&&
    (laneNot full (rowCombNibble u M 3 ^^^ ell 3))

/-- Take a candidate precisely in lanes that have not already succeeded. -/
def chooseNibbleStep (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat)
    (u : Fin 16) (state : Nat × (Fin 4 → Nat)) : Nat × (Fin 4 → Nat) :=
  let valid := nibbleValid full u M ell
  let take := laneNot full state.1 &&& valid
  (state.1 ||| valid, fun s => state.2 s ^^^ (if u.val.testBit s.val then take else 0))

/-- Propose the first valid four-bit row factor independently in every lane.
Only the subsequent equation check gives this search any logical role. -/
def solveBatched (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat) :
    Fin 4 → Nat :=
  ((List.finRange 16).foldl (fun state u => chooseNibbleStep full M ell u state)
    (0, fun _ => 0)).2

/-- Parallel row combination, with one output bitvector per matrix row. -/
def rowCombBatched (u : Fin 4 → Nat) (M : Fin 4 → Fin 4 → Nat) (r : Fin 4) : Nat :=
  xorNatFin 4 (fun s => u s &&& M s r)

/-- Bit extraction for a parallel row combination. -/
lemma testBit_rowCombBatched (u : Fin 4 → Nat) (M : Fin 4 → Fin 4 → Nat)
    (r : Fin 4) (i : Nat) :
    Nat.testBit (rowCombBatched u M r) i =
      xorFin 4 (fun s => Nat.testBit (u s) i && Nat.testBit (M s r) i) := by
  rw [rowCombBatched, testBit_xorNatFin]
  apply congrArg (xorFin 4)
  funext s
  exact Nat.testBit_and _ _ _

/-- The full parallel row-factor check at all `16^3` first-three slots. -/
def batchFactorCheck (full : Nat) (c : Fin 24 → Nat) (phi : Fin 256 → Nat) : Bool :=
  allFin 16 fun a => allFin 16 fun b => allFin 16 fun d =>
    let M : Fin 4 → Fin 4 → Nat := fun s r => codedPackB c a b d (4 * r.val + s.val)
    let ell : Fin 4 → Nat := fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]
    let u := solveBatched full M ell
    allFin 4 fun r => decide (rowCombBatched u M r = ell r)

/-- A successful parallel check yields an ordinary row relation in every lane. -/
lemma batchFactorCheck_spec {full : Nat} {c : Fin 24 → Nat} {phi : Fin 256 → Nat}
    (h : batchFactorCheck full c phi = true) (a b d : Fin 16) (r : Fin 4) (i : Nat) :
    rowCombB
      (fun s => Nat.testBit (solveBatched full
        (fun s r => codedPackB c a b d (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]) s) i)
      (codedM4 (fun j => Nat.testBit (c j) i) a.val b.val d.val) r =
    ellBits (suppOfMask (fun q => Nat.testBit (phi q) i)) a.val b.val d.val r := by
  have heq : rowCombBatched
      (solveBatched full (fun s r => codedPackB c a b d (4 * r.val + s.val))
        (fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]))
      (fun s r => codedPackB c a b d (4 * r.val + s.val)) r =
      rawFormBatch phi ![a.val, b.val, d.val, codeUnit r] :=
    of_decide_eq_true (allFin_spec (allFin_spec (allFin_spec (allFin_spec h a) b) d) r)
  have hi := congrArg (fun x : Nat => Nat.testBit x i) heq
  rw [testBit_rowCombBatched, rawFormBatch_spec] at hi
  rw [rowCombB, ellBits]
  rw [← hi]
  apply congrArg (xorFin 4)
  funext s
  rw [codedPackB_spec]

end Zpd.FZPDM2.F2NegCert
