/-!
# Exact certificate data for the word-space lemma

This module defines integer tables and kernel-checkable Boolean certificate tests.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.WordSpaceData

-- Pure integer certificate data and optimized checks for the word-space lemma.
/-- Sum a finite family of integers by recursion on its `Fin` index. -/
def sumFinZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => sumFinZ n (fun i => f i.castSucc) + f (Fin.last n)
/-- Boolean universal quantifier over `Fin n`, used for kernel certificate checks. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => allFin n (fun i => p i.castSucc) && p (Fin.last n)
/-- Total list lookup for the natural-number indices in the certificate. -/
def listNatGet (l : List Nat) (i : Nat) : Nat := l.getD i 0
/-- Total two-dimensional lookup in an integer row table. -/
def rowGet (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0
/-- The six word orders, in exactly the order of `Zpd.w`. -/
def perms3 : List (Nat × Nat × Nat) := [(0,1,2),(0,2,1),(2,0,1),(2,1,0),(1,2,0),(1,0,2)]
/-- Multiplication of flattened integer `2 × 2` matrices. -/
def zMulL (a b : List Int) : List Int :=
  [a.getD 0 0 * b.getD 0 0 + a.getD 1 0 * b.getD 2 0,
   a.getD 0 0 * b.getD 1 0 + a.getD 1 0 * b.getD 3 0,
   a.getD 2 0 * b.getD 0 0 + a.getD 3 0 * b.getD 2 0,
   a.getD 2 0 * b.getD 1 0 + a.getD 3 0 * b.getD 3 0]
/-- The four flattened integer matrix units. -/
def unitMat (q : Nat) : List Int := [if q = 0 then 1 else 0, if q = 1 then 1 else 0, if q = 2 then 1 else 0, if q = 3 then 1 else 0]
/-- Decode a base-four coordinate into a triple of matrix units. -/
def tripleUnit (q : Nat) : List (List Int) := [unitMat ((q / 1) % 4), unitMat ((q / 4) % 4), unitMat ((q / 16) % 4)]
/-- Evaluate one flattened word on an integer matrix triple. -/
def wordEvalL (pi : Nat × Nat × Nat) (Z : List (List Int)) : List Int :=
  zMulL (zMulL (Z.getD pi.1 []) (Z.getD pi.2.1 [])) (Z.getD pi.2.2 [])

/-- Word indices of the selected twenty independent entry contractions. -/
def wordWiNat : List Nat := [0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5]
/-- Output-entry indices of the selected twenty entry contractions. -/
def wordRNat : List Nat := [0,1,2,3,0,1,2,3,0,1,2,0,1,2,0,1,2,0,1,2]
/-- Basis-triple columns for the unimodular word-space minor. -/
def wordCols : List Nat := [0,1,2,4,6,7,8,9,11,13,14,16,18,22,24,27,32,33,36,38]
/-- Stored integer matrix of selected entry contractions on basis triples. -/
def wordMrows : List (List Int) := [[1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0]]
/-- A right inverse of `wordMrows`, with product exactly the identity. -/
def wordUrows : List (List Int) := [[0,0,0,0,-1,0,0,-2,0,0,0,1,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,-1,1,0,0,2,1,0,0,-1,0,0,0,0,0,-1,0,0],[0,0,1,0,0,0,-1,0,0,0,1,0,0,-1,0,0,0,0,0,0],[0,1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,-1,1,0,0,2,1,0,0,-1,0,0,1,0,0,-1,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0],[1,0,0,2,-1,0,0,-2,-1,0,0,1,0,0,-1,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0],[1,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0]]
/-- Recompute an entry of `wordMrows` from the word certificate. -/
def wordMVal (k i : Nat) : Int :=
  let pi := (perms3.getD (listNatGet wordWiNat k) (0,1,2))
  let Z := tripleUnit (listNatGet wordCols i)
  (wordEvalL pi Z).getD (listNatGet wordRNat k) 0
/-- Check that the stored word matrix agrees with direct word evaluation. -/
def wordMCheck : Bool := allFin 20 (fun k => allFin 20 (fun i =>
  decide (rowGet wordMrows k.val i.val = wordMVal k.val i.val)))
/-- Kernel-checked truth of `wordMCheck`, by reduction of its closed Boolean computation. -/
theorem wordMCheck_true : wordMCheck = true := by rfl
/-- Check the unimodular identity `wordMrows * wordUrows = 1`. -/
def wordCheck : Bool := allFin 20 (fun k => allFin 20 (fun l =>
  decide (sumFinZ 20 (fun i => rowGet wordMrows k.val i.val * rowGet wordUrows i.val l.val) =
    if k = l then 1 else 0)))
/-- Kernel-checked truth of `wordCheck`, by reduction of its closed Boolean computation. -/
theorem wordCheck_true : wordCheck = true := by rfl

/-- Word indices in the twenty-form odd-characteristic decomposition. -/
def decWiNat : List Nat := [0,1,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5]
/-- Tag the two trace forms (`0`) and eighteen traceless contractions (`1`). -/
def decType : List Nat := [0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
/-- Traceless matrices for the eighteen contractions in the decomposition. -/
def decSrows : List (List Int) := [[0,0,0,0],[0,0,0,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0],[1,0,0,-1],[0,1,0,0],[0,0,1,0]]
/-- Basis-triple columns for the decomposition minor. -/
def decCols : List Nat := [0,1,2,4,6,7,8,9,11,13,14,16,18,22,24,27,32,33,36,38]
/-- Stored evaluations of the twenty decomposition forms. -/
def decMrows : List (List Int) := [[1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0],[1,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,-1,0,0,1,0],[0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[1,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,-1,0,0,1,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0],[0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0]]
/-- Right inverse of `decMrows` up to the scalar two. -/
def decUrows : List (List Int) := [[0,-1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0],[0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,-2,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0],[0,1,1,0,0,-1,0,0,1,0,0,-1,0,0,0,0,0,-1,0,0],[0,0,0,2,0,0,-2,0,0,2,0,0,-2,0,0,0,0,0,0,0],[0,0,0,0,2,0,0,-2,0,0,2,0,0,0,0,0,0,0,0,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,2,0],[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,-1,0,0,1,0,0,-1,0,0,1,0,0,-1,0,0],[0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[1,-1,-1,0,0,1,0,0,-1,0,0,1,0,0,-1,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-2,0,0,2,0,0,0,0,0,0,0]]
/-- Flattened integer bilinear evaluation `(S,W) ↦ tr(SW)`. -/
def traceMulL (S W : List Int) : Int :=
  S.getD 0 0 * W.getD 0 0 + S.getD 1 0 * W.getD 2 0 +
  S.getD 2 0 * W.getD 1 0 + S.getD 3 0 * W.getD 3 0
/-- Recompute an entry of `decMrows` from its defining form. -/
def decMVal (j i : Nat) : Int :=
  let pi := (perms3.getD (listNatGet decWiNat j) (0,1,2))
  let W := wordEvalL pi (tripleUnit (listNatGet decCols i))
  if listNatGet decType j = 0 then W.getD 0 0 + W.getD 3 0
  else traceMulL (decSrows.getD j []) W
/-- Check that stored decomposition entries agree with direct evaluation. -/
def decMCheck : Bool := allFin 20 (fun j => allFin 20 (fun i =>
  decide (rowGet decMrows j.val i.val = decMVal j.val i.val)))
/-- Kernel-checked truth of `decMCheck`, by reduction of its closed Boolean computation. -/
theorem decMCheck_true : decMCheck = true := by rfl
/-- Check `decMrows * decUrows = 2`. -/
def decCheck : Bool := allFin 20 (fun j => allFin 20 (fun l =>
  decide (sumFinZ 20 (fun i => rowGet decMrows j.val i.val * rowGet decUrows i.val l.val) =
    if j = l then 2 else 0)))
/-- Kernel-checked truth of `decCheck`, by reduction of its closed Boolean computation. -/
theorem decCheck_true : decCheck = true := by rfl

/-- The forty-four integral universal-zero matrix triples. -/
def uzTriples : List (List (List Int)) := [[[2,0,1,0],[2,0,1,0],[0,0,-1,2]],[[2,0,-1,0],[2,0,-1,0],[0,0,1,2]],[[0,-1,0,-2],[0,-1,0,-2],[-2,1,0,0]],[[2,-1,0,0],[2,-1,0,0],[0,1,0,2]],[[-1,-1,-1,-1],[-1,-1,-1,-1],[-1,1,1,-1]],[[1,-1,-1,1],[1,-1,-1,1],[1,1,1,1]],[[-2,-1,0,0],[-2,-1,0,0],[0,1,0,-2]],[[0,-1,0,2],[0,-1,0,2],[2,1,0,0]],[[0,0,1,-2],[0,0,1,-2],[-2,0,-1,0]],[[0,0,-1,-2],[0,0,-1,-2],[-2,0,1,0]],[[2,0,1,0],[0,0,1,0],[0,0,1,0]],[[2,0,-1,0],[0,0,1,0],[0,0,1,0]],[[0,-1,0,-2],[0,-1,0,0],[0,-1,0,0]],[[2,-1,0,0],[2,-1,4,-2],[2,-1,4,-2]],[[-1,-1,-1,-1],[-1,-1,1,1],[-1,-1,1,1]],[[1,-1,-1,1],[1,-1,1,-1],[1,-1,1,-1]],[[-2,-1,0,0],[-2,-1,4,2],[-2,-1,4,2]],[[0,-1,0,2],[0,-1,0,0],[0,-1,0,0]],[[2,0,1,0],[1,0,0,1],[0,0,-1,2]],[[2,0,-1,0],[1,0,0,1],[0,0,1,2]],[[0,-1,0,-2],[-1,0,0,-1],[-2,1,0,0]],[[2,-1,0,0],[1,0,0,1],[0,1,0,2]],[[-1,-1,-1,-1],[-1,0,0,-1],[-1,1,1,-1]],[[1,-1,-1,1],[1,0,0,1],[1,1,1,1]],[[-2,-1,0,0],[-1,0,0,-1],[0,1,0,-2]],[[0,-1,0,2],[1,0,0,1],[2,1,0,0]],[[2,0,1,0],[-2,4,-1,2],[-2,4,-1,2]],[[2,0,-1,0],[2,4,-1,-2],[2,4,-1,-2]],[[2,-1,0,0],[0,1,0,0],[0,1,0,0]],[[-1,-1,-1,-1],[-1,1,-1,1],[-1,1,-1,1]],[[1,-1,-1,1],[1,1,-1,-1],[1,1,-1,-1]],[[2,0,1,0],[0,0,-1,2],[2,0,1,0]],[[2,0,-1,0],[0,0,1,2],[2,0,-1,0]],[[0,-1,0,-2],[-2,1,0,0],[0,-1,0,-2]],[[2,-1,0,0],[0,1,0,2],[2,-1,0,0]],[[2,-1,1,0],[1,-1,1,-1],[1,-1,1,-1]],[[-2,-1,1,0],[-1,-1,1,1],[-1,-1,1,1]],[[1,0,1,0],[1,0,1,0],[0,0,1,-1]],[[1,0,1,0],[1,0,0,1],[0,0,1,-1]],[[0,0,1,0],[2,0,1,0],[0,0,1,0]],[[0,-1,0,0],[0,-1,0,-2],[0,-1,0,0]],[[2,-1,4,-2],[2,-1,0,0],[2,-1,4,-2]],[[-1,-1,1,1],[-1,-1,-1,-1],[-1,-1,1,1]],[[1,-1,1,-1],[1,-1,-1,1],[1,-1,1,-1]]]
/-- Coordinate columns for the universal-zero independence minor. -/
def uzCols : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,28,29,32,33,34,35,37,38,40,42,43,44,46,48,51,53,58,60]
/-- Evaluations of the forty-four universal-zero tensors at selected coordinates. -/
def uzMrows : List (List Int) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,0,-2,0,0,0,-2,-1,0,0,0,8,0,0,2,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,-2,0,0,0,-2,1,0,0,0,8,0,0,2,0],[0,0,0,0,0,-2,0,-4,0,0,0,0,0,-4,0,-8,0,0,0,0,0,1,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,-2,0,0,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,2,0,0],[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8,0,-2,0,0],[0,0,0,0,0,2,0,-4,0,0,0,0,0,-4,0,8,0,0,0,0,0,1,0,-2,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-2,4,0,0,4,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,2,0,2,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-2,-4,0,0,-4,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,2,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8,-4,0,0,-4,2,0,0,16,-8,0,0,-8,4,0,0,-4,2,0,0,2,-1,0,0,-8,0,4,-2,16,-8,0,0,4,0,32,0,0,-16,0,-8,0,-2,0,8],[-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,1,1,1,-1,-1],[1,-1,-1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1,1,1],[-8,-4,0,0,-4,-2,0,0,16,8,0,0,8,4,0,0,-4,-2,0,0,-2,-1,0,0,8,0,4,2,16,8,0,0,4,0,-32,0,0,-16,0,8,0,2,0,-8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-1,0,0,0,0,0,0,-2,-1,4,0,0,0,4],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,-1,0,0,0,0,0,0,2,-1,4,0,0,0,4],[0,-2,0,-4,0,0,0,0,0,0,0,0,0,-2,0,-4,0,1,0,2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4],[-1,-1,-1,-1,0,0,0,0,0,0,0,0,-1,-1,-1,-1,1,1,1,1,0,0,0,0,0,0,1,1,1,1,1,1,0,0,0,0,0,1,1,-1,-1,0,0,-1],[1,-1,-1,1,0,0,0,0,0,0,0,0,1,-1,-1,1,1,-1,-1,1,0,0,0,0,0,0,1,-1,1,-1,-1,1,0,0,0,0,0,1,-1,1,1,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,-4,0,0,0,-4],[0,-2,0,4,0,0,0,0,0,0,0,0,0,-2,0,4,0,-1,0,2,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8,0,4,0,-16,0,-8,0,4,0,2,0,-8,0,-4,0,-16,0,-8,0,32,0,16,0,-8,-4,16,0,4,0,2,0,0,-4,2,1,0,-4,-2,-8,0,0,-2,8],[8,0,-4,0,16,0,-8,0,-4,0,2,0,-8,0,4,0,16,0,-8,0,32,0,-16,0,-8,4,-16,0,-4,0,2,0,0,4,2,-1,0,4,-2,-8,0,0,-2,8],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,1,1,1,1,-1,1,-1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,1,1,-1,1,1,-1,-1,-1,1,-1,1],[0,0,0,0,0,0,0,0,-4,0,-2,0,8,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,0,4,2,0,0,0,0,0],[0,0,0,0,0,0,0,0,4,0,-2,0,8,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,1,0,-4,2,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,-4,0,1,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8,2,0,0],[0,0,0,0,4,-2,0,0,0,0,0,0,8,-4,0,0,0,0,0,0,-2,1,0,0,0,0,-4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[2,-1,1,0,-2,1,-1,0,2,-1,1,0,-2,1,-1,0,-2,1,-1,0,2,-1,1,0,-2,-1,2,-1,2,-1,1,0,1,-1,2,1,0,-2,-1,-2,0,-1,-1,2],[-2,-1,1,0,-2,-1,1,0,2,1,-1,0,2,1,-1,0,-2,-1,1,0,-2,-1,1,0,2,-1,2,1,2,1,-1,0,1,-1,-2,1,0,-2,1,2,0,1,1,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,1,0,0,0,-1,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,1,-1,0,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[8,-4,16,-8,-4,2,-8,4,0,0,0,0,0,0,0,0,-4,2,-8,4,2,-1,4,-2,0,0,0,0,16,-8,32,-16,4,-16,0,0,0,0,0,-8,8,-2,0,0],[-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,-1,1,1,1,-1,1,-1,1,-1]]
/-- Sparse rows of a left separation matrix for the universal-zero tensors. -/
def uzSupp : List (List (Nat × Int)) := [[(0,-16),(1,2),(2,2),(3,-2),(5,-8),(6,1),(7,-2),(8,4),(9,12),(10,-4),(11,-2),(12,-1),(13,2),(14,2),(15,2),(18,-5),(19,4),(24,-15),(25,4),(28,-2),(29,-16),(31,4),(33,-4),(36,4),(37,2),(39,2),(40,-4),(41,-8),(42,-4),(43,-2)],[(0,-22),(1,6),(2,-6),(3,-2),(4,-12),(5,-8),(6,-1),(7,6),(8,-12),(9,4),(10,4),(11,6),(12,1),(13,-6),(14,-6),(15,2),(18,-9),(22,-12),(24,-17),(25,-12),(28,6),(29,-14),(31,-12),(33,12),(36,12),(37,-6),(39,2),(40,-2),(41,-8),(42,4),(43,-2)],[(0,5),(1,2),(2,-2),(3,1),(4,-2),(6,-1),(13,-2),(15,-1),(18,3),(22,-2),(24,3),(25,-2),(29,2),(31,-2),(32,2),(36,-4)],[(0,13),(1,-6),(2,-2),(3,1),(5,4),(6,-1),(9,-4),(15,-1),(16,2),(18,7),(19,-6),(22,4),(24,7),(25,-2),(26,-2),(29,10),(31,-2),(32,-2),(36,-4),(40,4),(41,4)],[(0,1),(2,2),(4,2),(7,-2),(9,-2),(13,2),(18,-1),(19,2),(22,2),(24,2),(25,2),(29,1),(31,2),(40,-1)],[(0,-3),(2,2),(4,2),(7,-2),(9,2),(13,2),(18,-1),(19,2),(22,2),(24,-2),(25,2),(29,-3),(31,2),(40,-1)],[(0,-9),(1,-2),(2,-2),(3,-1),(4,-4),(5,-4),(6,1),(9,4),(15,1),(16,2),(18,-3),(19,-2),(24,-7),(25,-2),(26,-2),(29,-6),(31,-2),(32,-2),(36,4),(41,-4)],[(0,-5),(1,2),(2,-2),(3,-1),(4,-2),(6,1),(13,-2),(15,1),(18,-3),(22,-2),(24,-3),(25,-2),(29,-2),(31,-2),(32,2),(36,4)],[(0,-9),(4,2),(7,-2),(11,2),(13,2),(18,-5),(19,2),(22,2),(24,-4),(29,-5),(36,4),(40,-1)],[(0,-7),(4,-2),(7,2),(11,-2),(13,-2),(18,-3),(19,-2),(22,-2),(24,-4),(29,-3),(36,4),(40,1)],[(0,48),(1,-24),(2,-8),(3,6),(4,18),(5,24),(6,5),(7,-12),(8,4),(9,-28),(10,12),(11,-2),(12,3),(13,12),(14,4),(15,-6),(18,3),(19,-12),(22,20),(24,41),(25,20),(28,-2),(29,56),(30,-4),(31,-4),(32,-18),(33,-22),(34,4),(35,8),(36,-16),(37,2),(38,4),(39,-2),(40,8),(41,8),(42,8),(43,2)],[(0,22),(1,-4),(2,8),(3,2),(4,10),(5,8),(6,17),(7,-4),(8,-4),(9,-4),(10,-12),(11,2),(12,-1),(13,4),(14,-4),(15,-2),(18,-11),(22,8),(24,13),(25,-4),(28,2),(29,30),(30,4),(31,4),(32,2),(33,6),(34,4),(35,-8),(36,-16),(37,-2),(38,-4),(39,2),(40,-2),(41,-8),(43,-2)],[(0,31),(1,-14),(2,4),(3,1),(4,18),(5,4),(6,11),(7,-14),(8,2),(9,-8),(10,-16),(11,-2),(12,-4),(13,12),(14,2),(15,-1),(16,2),(17,-4),(18,-7),(19,-2),(20,-4),(21,-8),(22,22),(23,-4),(24,11),(25,12),(26,-2),(27,4),(29,32),(31,6),(32,-14),(33,-8),(36,-20),(40,-2),(41,-8)],[(0,-11),(1,6),(3,-1),(4,-4),(5,-4),(6,-3),(7,2),(8,2),(9,4),(11,-2),(13,-2),(14,2),(15,1),(18,-1),(19,4),(22,-4),(24,-7),(29,-12),(31,2),(32,2),(36,4),(40,-2)],[(0,-20),(1,-1),(2,-1),(3,-1),(4,-7),(5,-4),(6,-7),(7,3),(8,-1),(9,4),(10,4),(11,1),(12,1),(13,-3),(14,-1),(15,1),(18,-2),(19,-4),(22,-6),(24,-11),(25,-1),(29,-15),(31,-2),(32,-1),(33,4),(36,8),(40,2)],[(0,28),(1,-17),(2,-1),(3,1),(4,9),(5,4),(6,7),(7,-5),(8,-1),(9,-4),(10,-4),(11,1),(12,-1),(13,5),(14,-1),(15,-1),(18,10),(19,-12),(22,10),(24,11),(25,7),(29,23),(31,-2),(32,-9),(33,-4),(36,-8),(40,6)],[(0,9),(1,-2),(3,1),(4,4),(5,4),(6,3),(7,-2),(8,2),(9,-4),(11,-2),(13,2),(14,2),(15,-1),(18,-1),(22,4),(24,7),(25,4),(29,10),(31,2),(32,-2),(33,-4),(36,-4)],[(0,7),(1,-10),(2,4),(3,-1),(4,14),(5,4),(6,5),(7,-10),(8,2),(10,-16),(11,-2),(12,-4),(13,8),(14,2),(15,1),(16,2),(17,-4),(18,-11),(19,-2),(20,-4),(21,-8),(22,18),(23,4),(24,-3),(25,8),(26,-2),(27,4),(29,14),(31,6),(32,-10),(33,-4),(36,-12),(41,-8)],[(0,3),(2,-1),(3,1),(6,3),(8,-1),(9,-4),(10,2),(17,4),(18,-4),(24,5),(29,3),(33,-1),(37,-1),(38,2),(41,4),(43,1)],[(0,-1),(2,3),(3,1),(6,-1),(8,3),(10,-2),(17,4),(24,1),(29,-1),(33,3),(37,3),(38,-2),(41,4),(43,1)],[(0,2),(1,-2),(2,2),(3,-1),(6,2),(9,-1),(18,-1),(24,1),(29,2),(32,-2),(33,2)],[(0,-2),(1,2),(2,2),(3,-1),(6,-2),(7,2),(9,3),(13,-2),(17,-4),(18,3),(22,-2),(24,-3),(26,2),(29,-2),(32,2),(33,2),(41,-4)],[(0,-1),(2,-1),(6,-1),(9,1),(18,1),(24,-1),(29,-1),(33,-1)],[(0,1),(2,-1),(6,1),(9,-1),(18,-1),(24,1),(29,1),(33,-1)],[(0,2),(1,2),(2,2),(3,1),(6,2),(7,2),(9,-3),(13,-2),(17,4),(18,-3),(22,-2),(24,3),(26,2),(29,2),(32,2),(33,2),(41,4)],[(0,-2),(1,-2),(2,2),(3,1),(6,-2),(9,1),(18,1),(24,-1),(29,-2),(32,-2),(33,2)],[(0,6),(1,-4),(2,-2),(4,2),(6,1),(10,-4),(12,-1),(18,1),(19,-4),(22,4),(24,1),(29,6),(31,-2),(32,-2),(36,-4),(40,2)],[(0,4),(2,2),(4,2),(6,1),(10,-4),(12,-1),(18,-1),(24,1),(29,4),(31,2),(32,2),(36,-4)],[(0,-11),(1,3),(4,-3),(6,-2),(10,8),(12,2),(18,1),(19,3),(20,2),(22,-3),(24,-2),(29,-11),(36,8),(40,-1),(41,2)],[(0,7),(1,-5),(2,-7),(3,1),(4,3),(5,4),(6,1),(7,1),(8,-1),(9,-4),(10,-4),(11,1),(12,-1),(13,-1),(14,-1),(15,-1),(18,1),(19,-6),(22,4),(24,5),(25,-5),(29,8),(31,-8),(32,3),(33,2),(36,-8),(40,3)],[(0,-5),(1,3),(2,-7),(3,-1),(4,-5),(5,-4),(6,-1),(7,1),(8,-1),(9,4),(10,4),(11,1),(12,1),(13,-1),(14,-1),(15,1),(18,1),(19,2),(22,-4),(24,-5),(25,-5),(29,-6),(31,-8),(32,3),(33,2),(36,8),(40,-1)],[(0,-1),(1,2),(4,-2),(6,-1),(11,-2),(12,1),(14,2),(19,2),(22,-2),(24,-1),(29,-1),(31,2),(33,-2),(40,-1)],[(0,-1),(1,2),(4,-2),(6,-1),(11,2),(12,1),(14,-2),(19,2),(22,-2),(24,-1),(29,-1),(31,-2),(33,2),(40,-1)],[(0,-1),(18,-1),(29,-1),(40,-1)],[(0,1),(1,-2),(4,2),(18,1),(19,-2),(22,2),(29,1),(40,1)],[(0,2),(1,1),(2,1),(3,1),(4,-1),(5,4),(6,-1),(7,1),(8,-1),(9,-4),(10,4),(11,1),(12,1),(13,-1),(14,-1),(15,-1),(22,-2),(24,3),(25,-5),(29,3),(32,5),(33,2)],[(0,-2),(1,1),(2,1),(3,-1),(4,-1),(5,-4),(6,1),(7,1),(8,-1),(9,4),(10,-4),(11,1),(12,-1),(13,-1),(14,-1),(15,1),(22,-2),(24,-3),(25,-5),(29,-3),(32,5),(33,2)],[(0,-5),(3,-1),(5,-4),(6,1),(9,8),(10,-4),(12,-1),(15,1),(24,-7),(29,-7),(39,1),(40,-1),(41,-4),(42,-4),(43,-1)],[(0,5),(3,1),(6,5),(9,-6),(10,4),(17,4),(18,-6),(24,7),(29,5),(38,4),(41,4),(43,1)],[(1,2),(4,-2),(6,1),(7,2),(9,-1),(10,-1),(13,-2),(18,-1),(22,-2),(25,-2),(29,1),(30,1),(32,2),(33,2),(38,-1),(42,1)],[(1,1),(4,-1),(5,-2),(6,-2),(7,1),(9,2),(13,-1),(17,2),(18,2),(22,-1),(25,-1),(27,-2),(29,-2),(32,1),(33,1),(41,2)],[(1,-1),(4,1),(7,-1),(13,1),(22,1),(25,1),(32,-1),(33,-1)],[(1,2),(4,-2),(6,3),(7,2),(9,-3),(13,-2),(18,-3),(22,-2),(25,1),(29,3),(32,2),(33,-1)],[(1,2),(4,-2),(6,-1),(7,2),(9,1),(13,-2),(18,1),(22,-2),(25,-1),(29,-1),(32,2),(33,1)]]
/-- Nonzero diagonal scalars in the universal-zero separation identity. -/
def uzDs : List Int := [16,48,16,16,8,8,16,16,16,16,16,16,16,48,24,24,48,16,4,12,8,8,2,2,8,8,48,48,4,24,24,16,16,8,8,12,12,3,3,2,4,12,12,4]
/-- Select one flattened matrix from a universal-zero triple. -/
def uzMat (i s : Nat) : List Int := ((uzTriples.getD i []).getD s [])
/-- Evaluate a word on one of the integral universal-zero triples. -/
def uzWordProd (i : Nat) (pi : Nat × Nat × Nat) : List Int :=
  zMulL (zMulL (uzMat i pi.1) (uzMat i pi.2.1)) (uzMat i pi.2.2)
/-- Check that all six words vanish on all forty-four triples. -/
def uzUnivZeroCheck : Bool := allFin 44 (fun i => allFin 6 (fun wi =>
  let pi := perms3.getD wi.val (0,1,2)
  allFin 4 (fun r => decide ((uzWordProd i.val pi).getD r.val 0 = 0))))
/-- Kernel-checked truth of `uzUnivZeroCheck`, by reduction of its closed Boolean computation. -/
theorem uzUnivZeroCheck_true : uzUnivZeroCheck = true := by rfl
/-- One coordinate of a pure tensor attached to a universal-zero triple. -/
def uzT (i q : Nat) : Int :=
  let i0 := (q / 1) % 4; let i1 := (q / 4) % 4; let i2 := (q / 16) % 4
  (uzMat i 0).getD i0 0 * (uzMat i 1).getD i1 0 * (uzMat i 2).getD i2 0
/-- Check that `uzMrows` agrees with pure-tensor coordinate evaluation. -/
def uzMCheck : Bool := allFin 44 (fun i => allFin 44 (fun j =>
  decide (rowGet uzMrows i.val j.val = uzT i.val (listNatGet uzCols j.val))))
/-- Kernel-checked truth of `uzMCheck`, by reduction of its closed Boolean computation. -/
theorem uzMCheck_true : uzMCheck = true := by rfl
/-- Sparse integer pairing between a separating row and a tensor row. -/
def uzRowDot (k i : Nat) : Int :=
  (uzSupp.getD k []).foldr (fun p acc => p.2 * rowGet uzMrows i p.1 + acc) 0
/-- Check the diagonal universal-zero separation identity. -/
def uzCheck : Bool := allFin 44 (fun k => allFin 44 (fun i =>
  decide (uzRowDot k.val i.val = if i.val = k.val then uzDs.getD k.val 0 else 0)))
/-- Kernel-checked truth of `uzCheck`, by reduction of its closed Boolean computation. -/
theorem uzCheck_true : uzCheck = true := by rfl

end Zpd.FzpdM2.WordSpaceData

namespace Zpd.FzpdM2.WordSpaceData

/-- Boolean conjunction is true exactly when both inputs are true. -/
theorem bool_and_eq_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · constructor
    · intro h; cases h
    · intro h; exact h.1
  · constructor
    · intro h; cases h
    · intro h; exact h.1
  · constructor
    · intro h; cases h
    · intro h; exact h.2
  · constructor
    · intro h; exact ⟨h, h⟩
    · intro h; exact h.1

/-- Soundness of the Boolean universal quantifier: a successful `allFin`
check proves the predicate at every finite index. -/
theorem allFin_true_iff (n : Nat) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero =>
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        rfl
  | succ n ih =>
      constructor
      · intro h i
        have h' : allFin n (fun j => p j.castSucc) = true ∧ p (Fin.last n) = true := by
          change (allFin n (fun j => p j.castSucc) && p (Fin.last n)) = true at h
          exact (bool_and_eq_true _ _).mp h
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact h'.2
        · exact (ih (fun j => p j.castSucc)).mp h'.1 j
      · intro h
        change (allFin n (fun j => p j.castSucc) && p (Fin.last n)) = true
        apply (bool_and_eq_true _ _).mpr
        constructor
        · exact (ih (fun j => p j.castSucc)).mpr (fun j => h j.castSucc)
        · exact h (Fin.last n)

end Zpd.FzpdM2.WordSpaceData

/- Axiom audit for every declaration introduced by this module. -/
#print axioms Zpd.FzpdM2.WordSpaceData.sumFinZ
#print axioms Zpd.FzpdM2.WordSpaceData.allFin
#print axioms Zpd.FzpdM2.WordSpaceData.listNatGet
#print axioms Zpd.FzpdM2.WordSpaceData.rowGet
#print axioms Zpd.FzpdM2.WordSpaceData.perms3
#print axioms Zpd.FzpdM2.WordSpaceData.zMulL
#print axioms Zpd.FzpdM2.WordSpaceData.unitMat
#print axioms Zpd.FzpdM2.WordSpaceData.tripleUnit
#print axioms Zpd.FzpdM2.WordSpaceData.wordEvalL
#print axioms Zpd.FzpdM2.WordSpaceData.wordWiNat
#print axioms Zpd.FzpdM2.WordSpaceData.wordRNat
#print axioms Zpd.FzpdM2.WordSpaceData.wordCols
#print axioms Zpd.FzpdM2.WordSpaceData.wordMrows
#print axioms Zpd.FzpdM2.WordSpaceData.wordUrows
#print axioms Zpd.FzpdM2.WordSpaceData.wordMVal
#print axioms Zpd.FzpdM2.WordSpaceData.wordMCheck
#print axioms Zpd.FzpdM2.WordSpaceData.wordMCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.wordCheck
#print axioms Zpd.FzpdM2.WordSpaceData.wordCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.decWiNat
#print axioms Zpd.FzpdM2.WordSpaceData.decType
#print axioms Zpd.FzpdM2.WordSpaceData.decSrows
#print axioms Zpd.FzpdM2.WordSpaceData.decCols
#print axioms Zpd.FzpdM2.WordSpaceData.decMrows
#print axioms Zpd.FzpdM2.WordSpaceData.decUrows
#print axioms Zpd.FzpdM2.WordSpaceData.traceMulL
#print axioms Zpd.FzpdM2.WordSpaceData.decMVal
#print axioms Zpd.FzpdM2.WordSpaceData.decMCheck
#print axioms Zpd.FzpdM2.WordSpaceData.decMCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.decCheck
#print axioms Zpd.FzpdM2.WordSpaceData.decCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.uzTriples
#print axioms Zpd.FzpdM2.WordSpaceData.uzCols
#print axioms Zpd.FzpdM2.WordSpaceData.uzMrows
#print axioms Zpd.FzpdM2.WordSpaceData.uzSupp
#print axioms Zpd.FzpdM2.WordSpaceData.uzDs
#print axioms Zpd.FzpdM2.WordSpaceData.uzMat
#print axioms Zpd.FzpdM2.WordSpaceData.uzWordProd
#print axioms Zpd.FzpdM2.WordSpaceData.uzUnivZeroCheck
#print axioms Zpd.FzpdM2.WordSpaceData.uzUnivZeroCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.uzT
#print axioms Zpd.FzpdM2.WordSpaceData.uzMCheck
#print axioms Zpd.FzpdM2.WordSpaceData.uzMCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.uzRowDot
#print axioms Zpd.FzpdM2.WordSpaceData.uzCheck
#print axioms Zpd.FzpdM2.WordSpaceData.uzCheck_true
#print axioms Zpd.FzpdM2.WordSpaceData.bool_and_eq_true
#print axioms Zpd.FzpdM2.WordSpaceData.allFin_true_iff
