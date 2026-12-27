import Research.Zpd.FzpdF4Arithmetic
import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2Cert4

/-!
# Computable code for the two explicit `F₄` examples

Matrices are represented by their four entries in the order `00,01,10,11`.
Field operations on `Fin 4` are table lookups, with code `2` playing the role
of `ω` and code `3` playing the role of `ω+1`.  The actual proofs of the
arithmetic specifications are in the companion file; this file isolates the
large kernel computation.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F4Arithmetic
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.ExamplesF4Code

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- A four-element field code. -/
abbrev C := Fin 4
/-- A `2×2` matrix in entry order `00,01,10,11`. -/
abbrev CM := Fin 4 → C
/-- A four-entry vector. -/
abbrev V4 := Fin 4 → C
/-- A `4×4` matrix of codes. -/
abbrev M44 := Fin 4 → Fin 4 → C
/-- A `4×5` augmented matrix of codes. -/
abbrev M45 := Fin 4 → Fin 5 → C

/-- Addition table for `F₄`. -/
def ca : C → C → C :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]
/-- Multiplication table for `F₄`, with `2²=3`. -/
def cm : C → C → C :=
  ![![0,0,0,0], ![0,1,2,3], ![0,2,3,1], ![0,3,1,2]]
/-- Multiplicative inverse table, with `0⁻¹=0`. -/
def ci : C → C := ![0,1,3,2]

/-- The zero code matrix. -/
def zM : CM := ![0,0,0,0]
/-- The four matrix units, indexed in the same entry order. -/
def eM : C → CM :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]
/-- Addition of code matrices. -/
def addM (x y : CM) : CM := fun i => ca (x i) (y i)
/-- Scalar multiplication of a code matrix. -/
def smulM (s : C) (x : CM) : CM := fun i => cm s (x i)
/-- Product of code matrices. -/
def mulM (x y : CM) : CM :=
  ![ca (cm (x 0) (y 0)) (cm (x 1) (y 2)),
    ca (cm (x 0) (y 1)) (cm (x 1) (y 3)),
    ca (cm (x 2) (y 0)) (cm (x 3) (y 2)),
    ca (cm (x 2) (y 1)) (cm (x 3) (y 3))]

/-- Evaluate one matrix word on four code matrices. -/
def wordM (p : Fin 4 → Fin 4) (x : Fin 4 → CM) : CM :=
  mulM (mulM (x (p 0)) (x (p 1))) (mulM (x (p 2)) (x (p 3)))

/-- Evaluate a sparse quartic with coded coefficients. -/
def evalM (terms : List (Fin 24 × C)) (x : Fin 4 → CM) : CM :=
  terms.foldr (fun p acc => addM (smulM p.2 (wordM (Zpd.M2Deg4.w4 p.1) x)) acc) zM

/-- The ten coded terms of `f_S`. -/
def fsTerms : List (Fin 24 × C) :=
  [(3,1),(4,1),(6,1),(7,1),(11,1),(15,1),(16,1),(19,1),(20,1),(21,1)]
/-- The twelve coded terms of `f_S'`; code `2` is `ω`. -/
def fpTerms : List (Fin 24 × C) := (0,2) :: (8,2) :: fsTerms

/-- The twelve-term trilinear form `Ψ` from the paper. -/
def psiM (a b c : CM) : C :=
  ca (cm (a 0) (cm (b 1) (c 2))) <|
  ca (cm (a 0) (cm (b 2) (c 1))) <|
  ca (cm (a 1) (cm (b 0) (c 2))) <|
  ca (cm (a 1) (cm (b 2) (c 0))) <|
  ca (cm (a 1) (cm (b 2) (c 3))) <|
  ca (cm (a 1) (cm (b 3) (c 2))) <|
  ca (cm (a 2) (cm (b 0) (c 1))) <|
  ca (cm (a 2) (cm (b 1) (c 0))) <|
  ca (cm (a 2) (cm (b 1) (c 3))) <|
  ca (cm (a 2) (cm (b 3) (c 1))) <|
  ca (cm (a 3) (cm (b 1) (c 2))) (cm (a 3) (cm (b 2) (c 1)))

/-- The coefficients of `d ↦ tr(d)Ψ(a,b,c)`. -/
def ellM (a b c : CM) : V4 := ![psiM a b c, 0, 0, psiM a b c]

/-- Big-endian base-four tensor digits: slot zero is the most significant digit. -/
def digitBE (q : Fin 256) (s : Fin 4) : C :=
  ⟨(q.val / 4 ^ (3 - s.val)) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Evaluate one big-endian coordinate monomial on a coded quadruple. -/
def coordCode (q : Fin 256) (z : Fin 4 → CM) : C :=
  cm (cm (cm (z 0 (digitBE q 0)) (z 1 (digitBE q 1))) (z 2 (digitBE q 2)))
    (z 3 (digitBE q 3))

/-- Evaluate a sparse coordinate form with coded coefficients. -/
def formCode (supp : List (Fin 256 × C)) (z : Fin 4 → CM) : C :=
  supp.foldr (fun p acc => ca (cm p.2 (coordCode p.1 z)) acc) 0

/-- The four slice rows, with input matrix units as columns. -/
def sliceM (terms : List (Fin 24 × C)) (a b c : CM) : M44 :=
  fun r col => evalM terms ![a,b,c,eM col] r

/-- Add a four-vector as the last column of the transposed slice matrix. -/
def augment (M : M44) (ell : V4) : M45 :=
  fun i j => if h : j.val < 4 then M ⟨j.val,h⟩ i else ell i

/-- Scale every entry of an augmented row. -/
def scaleRow (s : C) (A : M45) (r : Fin 4) : M45 :=
  fun i j => if i = r then cm s (A i j) else A i j
/-- Add a multiple of one augmented row to another. -/
def addRow (s : C) (A : M45) (r target : Fin 4) : M45 :=
  fun i j => if i = target then ca (A i j) (cm s (A r j)) else A i j

/-- Embed a column index of the unaugmented matrix into the augmented one. -/
def col5 (col : Fin 4) : Fin 5 := ⟨col.val, Nat.lt_succ_of_lt col.isLt⟩

/-- One Gauss–Jordan pivot step.  Failure to find a pivot is harmless: the
subsequent independent row-equation check rejects an incorrect answer. -/
def pivotStep (A : M45) (col : Fin 4) : M45 :=
  let rows := (List.finRange 4).filter (fun r => col.val ≤ r.val && A r (col5 col) != 0)
  match rows.head? with
  | none => A
  | some p =>
      let A1 := if p = col then A else fun i j => A (if i = col then p else if i = p then col else i) j
      let A2 := scaleRow (ci (A1 col (col5 col))) A1 col
      (List.finRange 4).foldl (fun B r => if r = col then B else addRow (B r (col5 col)) B col r) A2

/-- Four Gauss–Jordan steps on the transposed augmented slice. -/
def reduce4 (A : M45) : M45 :=
  pivotStep (pivotStep (pivotStep (pivotStep A 0) 1) 2) 3

/-- A candidate solution of `uM=ell`; no correctness is assumed. -/
def solveM (M : M44) (ell : V4) : V4 :=
  let A := reduce4 (augment M ell)
  fun r => A r 4

/-- Boolean sum over four entries. -/
def sum4 (f : Fin 4 → C) : C :=
  ca (ca (ca (f 0) (f 1)) (f 2)) (f 3)

/-- Independently check the four equations `Σr uᵣMᵣc=ell_c`. -/
def checkU (M : M44) (ell : V4) (u : V4) : Bool :=
  (List.finRange 4).all (fun col => sum4 (fun r => cm (u r) (M r col)) == ell col)

/-- Check the candidate returned for one projective triple. -/
def tripleCheck (terms : List (Fin 24 × C)) (a b c : CM) : Bool :=
  let M := sliceM terms a b c
  let ell := ellM a b c
  checkU M ell (solveM M ell)

/-- Decode a natural number as four base-four matrix entries. -/
def matOfNat (n : Nat) : CM :=
  ![⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨n / 4 % 4, Nat.mod_lt _ (by norm_num)⟩,
    ⟨n / 16 % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨n / 64 % 4, Nat.mod_lt _ (by norm_num)⟩]

/-- All 256 code matrices. -/
def allMatrices : List CM := (List.range 256).map matOfNat
/-- The first nonzero entry of a matrix, or zero if none exists. -/
def firstNZ (x : CM) : C :=
  if x 0 != 0 then x 0 else if x 1 != 0 then x 1 else if x 2 != 0 then x 2 else x 3
/-- Normalize the first nonzero entry to one. -/
def normalize (x : CM) : CM := smulM (ci (firstNZ x)) x
/-- Scalar restoring a matrix from its normalization. -/
def factor (x : CM) : C := if x = zM then 1 else firstNZ x
/-- The normalized projective representative test. -/
def isProjective (x : CM) : Bool := x != zM && firstNZ x == 1
/-- The 85 normalized nonzero code matrices. -/
def projective : List CM := allMatrices.filter isProjective

/-- Check every normalized projective triple. -/
def allCheck (terms : List (Fin 24 × C)) : Bool :=
  projective.all (fun a => projective.all (fun b => projective.all (fun c => tripleCheck terms a b c)))

/- The two projective scans are intentionally not asserted here.  They are
kept as definitions for a possible later upper-bound proof; the compiled
results in this direction are the independent zero-tensor certificates. -/

end Zpd.FzpdM2.ExamplesF4Code
