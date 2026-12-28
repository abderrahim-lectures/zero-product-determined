import Research.Zpd.V0F3Tensor81

/-!
# Sparse evaluation of an 81-coordinate tensor

The sparse evaluator inspects the tensor coefficient before computing a
coordinate product. Zero terms therefore cost no `tupleCode` evaluation.
The two evaluators are proved literally equal, not merely equal modulo three.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Declaration `zero_lt_three` for the sparse V0/F3 representative-68 certificate. -/
lemma zero_lt_three : 0 < 3 := Nat.zero_lt_succ 2

/-- One sparse tensor-dot step: skip a zero tensor coefficient. -/
def sparseDotStep (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (acc : Nat) (q : Fin 81) : Nat :=
  if T q out = 0 then acc else
    add3 acc (mul3 (tupleCode (restrictedDigit q) x) (T q out))

/-- Sparse tensor evaluation over a supplied list of coordinates. -/
def sparseDotFold (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 81)) (acc : Nat) : Nat :=
  xs.foldl (sparseDotStep T x out) acc

/-- Sparse tensor evaluation over all 81 restricted coordinates. -/
def tensorDot81Sparse (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) : Nat :=
  sparseDotFold T x out (List.finRange 81) 0

/-- Declaration `sparseDotStep_eq_original` for the sparse V0/F3 representative-68 certificate. -/
lemma sparseDotStep_eq_original (T : Fin 81 → Vec3) (x : Fin 4 → Vec3)
    (out : Fin 4) (acc : Nat) (hacc : acc < 3) (q : Fin 81) :
    sparseDotStep T x out acc q =
      add3 acc (mul3 (tupleCode (restrictedDigit q) x) (T q out)) := by
  by_cases hq : T q out = 0
  · have hm : mul3 (tupleCode (restrictedDigit q) x) (T q out) = 0 := by
      rw [hq]
      exact Nat.zero_mod _
    have ha : add3 acc 0 = acc := by
      rw [add3, Nat.add_zero]
      exact Nat.mod_eq_of_lt hacc
    rw [sparseDotStep, if_pos hq, hm]
    exact ha.symm
  · rw [sparseDotStep, if_neg hq]

/-- Declaration `sparseDotFold_lt3` for the sparse V0/F3 representative-68 certificate. -/
lemma sparseDotFold_lt3 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 81)) (acc : Nat) (hacc : acc < 3) :
    sparseDotFold T x out xs acc < 3 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons q xs ih =>
      rw [sparseDotFold, List.foldl_cons]
      apply ih
      rw [sparseDotStep_eq_original T x out acc hacc q]
      exact Nat.mod_lt _ zero_lt_three

/-- Declaration `sparseDotFold_eq_original` for the sparse V0/F3 representative-68 certificate. -/
lemma sparseDotFold_eq_original (T : Fin 81 → Vec3) (x : Fin 4 → Vec3)
    (out : Fin 4) (xs : List (Fin 81)) (acc : Nat) (hacc : acc < 3) :
    sparseDotFold T x out xs acc =
      xs.foldl (fun a q => add3 a (mul3 (tupleCode (restrictedDigit q) x) (T q out))) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons q xs ih =>
      rw [sparseDotFold, List.foldl_cons, List.foldl_cons,
        sparseDotStep_eq_original T x out acc hacc q]
      apply ih
      exact Nat.mod_lt _ zero_lt_three

/-- The sparse and original 81-point evaluators are literally equal. -/
lemma tensorDot81Sparse_eq (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot81Sparse T x out = tensorDot81 T x out := by
  rw [tensorDot81Sparse, tensorDot81]
  exact sparseDotFold_eq_original T x out (List.finRange 81) 0 (Nat.zero_lt_succ 2)

/-- Declaration `tensorDot81Sparse_lt3` for the sparse V0/F3 representative-68 certificate. -/
lemma tensorDot81Sparse_lt3 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot81Sparse T x out < 3 := by
  rw [tensorDot81Sparse]
  exact sparseDotFold_lt3 T x out (List.finRange 81) 0 (Nat.zero_lt_succ 2)

/-- Fourth-slot slices computed by the sparse evaluator. -/
def sliceWTensor81Sparse (ac : Fin 24 → Nat) (T : Fin 81 → Vec3)
    (a b c : WVecZ) : Matrix (Fin 4) (Fin 3) Nat :=
  fun out s => tensorDot81Sparse T
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] out

/-- Declaration `sliceWTensor81Sparse_eq` for the sparse V0/F3 representative-68 certificate. -/
lemma sliceWTensor81Sparse_eq (ac : Fin 24 → Nat) (T : Fin 81 → Vec3)
    (a b c : WVecZ) :
    sliceWTensor81Sparse ac T a b c = sliceWTensor81 ac T a b c := by
  ext out s
  exact tensorDot81Sparse_eq T _ out

/-- Row-factor checker using sparse tensor evaluation. -/
def factorTensor81SparseBool (ac : Fin 24 → Nat) (T : Fin 81 → Vec3) (ts : WTerms)
    (u : Vec3) (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => tensorDot81Sparse T
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Declaration `factorTensor81SparseBool_eq` for the sparse V0/F3 representative-68 certificate. -/
lemma factorTensor81SparseBool_eq (ac : Fin 24 → Nat) (T : Fin 81 → Vec3)
    (ts : WTerms) (u : Vec3) (a b c : WVecZ) :
    factorTensor81SparseBool ac T ts u a b c = factorTensor81Bool ac T ts u a b c := by
  have hM : (fun s => tensorDot81Sparse T
      ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) =
      (fun s => tensorDot81 T ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) := by
    funext s out
    exact tensorDot81Sparse_eq T _ out
  simp only [factorTensor81SparseBool, factorTensor81Bool, hM]

/-- Soundness of the sparse row-factor checker. -/
lemma factorTensor81SparseBool_spec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 81 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    {ts : WTerms} {u : Vec3} {a b c : WVecZ}
    (h : factorTensor81SparseBool ac T ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  apply factorTensor81Bool_spec hac T hT _ r
  rw [← factorTensor81SparseBool_eq]
  exact h

/-- Canonical nonzero entries of one output row of a tensor. -/
def canonicalSparseEntries (T : Fin 81 → Vec3) (out : Fin 4) : List (Fin 81 × Nat) :=
  ((List.finRange 81).filter (fun q => !decide (T q out = 0))).map
    (fun q => (q, T q out))

/-- Evaluate only a supplied list of nonzero entries. -/
def tensorDotEntries (entries : List (Fin 81 × Nat)) (x : Fin 4 → Vec3) (out : Fin 4)
    (acc : Nat) : Nat :=
  entries.foldl (fun a e => add3 a (mul3 (tupleCode (restrictedDigit e.1) x) e.2)) acc

/-- Declaration `tensorDotEntries_canonical` for the sparse V0/F3 representative-68 certificate. -/
lemma tensorDotEntries_canonical (T : Fin 81 → Vec3) (x : Fin 4 → Vec3)
    (out : Fin 4) (xs : List (Fin 81)) (acc : Nat) (hacc : acc < 3) :
    tensorDotEntries (((xs.filter (fun q => !decide (T q out = 0))).map
      (fun q => (q, T q out)))) x out acc = sparseDotFold T x out xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons q xs ih =>
      by_cases hq : T q out = 0
      · simp [hq, tensorDotEntries, sparseDotFold, sparseDotStep]
        change tensorDotEntries (((xs.filter (fun q => !decide (T q out = 0))).map
          (fun q => (q, T q out)))) x out acc = sparseDotFold T x out xs acc
        exact ih acc hacc
      · simp [hq, tensorDotEntries, sparseDotFold, sparseDotStep]
        change tensorDotEntries (((xs.filter (fun q => !decide (T q out = 0))).map
          (fun q => (q, T q out)))) x out
            (add3 acc (mul3 (tupleCode (restrictedDigit q) x) (T q out))) =
          sparseDotFold T x out xs (add3 acc (mul3 (tupleCode (restrictedDigit q) x) (T q out)))
        apply ih
        exact Nat.mod_lt _ zero_lt_three

/-- A tensor evaluated from four explicit nonzero-entry lists. -/
def tensorDot81Listed (S : Fin 4 → List (Fin 81 × Nat))
    (x : Fin 4 → Vec3) (out : Fin 4) : Nat :=
  tensorDotEntries (S out) x out 0

/-- Declaration `tensorDot81Listed_eq` for the sparse V0/F3 representative-68 certificate. -/
lemma tensorDot81Listed_eq (S : Fin 4 → List (Fin 81 × Nat))
    (T : Fin 81 → Vec3)
    (hS : ∀ out, S out = canonicalSparseEntries T out)
    (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot81Listed S x out = tensorDot81 T x out := by
  rw [← tensorDot81Sparse_eq, tensorDot81Listed, tensorDot81Sparse, hS out,
    canonicalSparseEntries]
  exact tensorDotEntries_canonical T x out (List.finRange 81) 0 (Nat.zero_lt_succ 2)

/-- Fourth-slot slices computed from explicit nonzero-entry lists. -/
def sliceWTensor81Listed (S : Fin 4 → List (Fin 81 × Nat))
    (a b c : WVecZ) : Matrix (Fin 4) (Fin 3) Nat :=
  fun out s => tensorDot81Listed S
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] out

/-- Row-factor checker using explicit nonzero-entry lists. -/
def factorTensor81ListedBool (S : Fin 4 → List (Fin 81 × Nat)) (ts : WTerms)
    (u : Vec3) (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => tensorDot81Listed S
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Declaration `factorTensor81ListedBool_spec` for the sparse V0/F3 representative-68 certificate. -/
lemma factorTensor81ListedBool_spec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (S : Fin 4 → List (Fin 81 × Nat))
    (T : Fin 81 → Vec3) (hS : ∀ out, S out = canonicalSparseEntries T out)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    {ts : WTerms} {u : Vec3} {a b c : WVecZ}
    (h : factorTensor81ListedBool S ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  apply factorTensor81Bool_spec hac T hT _ r
  have hM : (fun s => tensorDot81Listed S
      ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) =
      (fun s => tensorDot81 T ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) := by
    funext s out
    exact tensorDot81Listed_eq S T hS _ out
  simpa only [factorTensor81ListedBool, factorTensor81Bool, hM] using h

/-- Canonical nonzero entries with their four coordinates already decoded. -/
def canonicalCoordEntries (T : Fin 81 → Vec3) (out : Fin 4) :
    List ((Fin 4 → Fin 4) × Nat) :=
  (canonicalSparseEntries T out).map (fun e => (restrictedDigit e.1, e.2))

/-- Evaluate entries whose restricted coordinates have already been decoded. -/
def tensorDotCoordEntries (entries : List ((Fin 4 → Fin 4) × Nat))
    (x : Fin 4 → Vec3) (out : Fin 4) (acc : Nat) : Nat :=
  entries.foldl (fun a e => add3 a (mul3 (tupleCode e.1 x) e.2)) acc

/-- Declaration `tensorDotCoordEntries_map` for the sparse V0/F3 representative-68 certificate. -/
lemma tensorDotCoordEntries_map (entries : List (Fin 81 × Nat))
    (x : Fin 4 → Vec3) (out : Fin 4) (acc : Nat) :
    tensorDotCoordEntries (entries.map (fun e => (restrictedDigit e.1, e.2))) x out acc =
      tensorDotEntries entries x out acc := by
  induction entries generalizing acc with
  | nil => rfl
  | cons e entries ih =>
      rw [List.map_cons, tensorDotCoordEntries, List.foldl_cons, tensorDotEntries,
        List.foldl_cons]
      exact ih _

/-- Tensor evaluation using explicitly decoded coordinate entries. -/
def tensorDot81Coord (S : Fin 4 → List ((Fin 4 → Fin 4) × Nat))
    (x : Fin 4 → Vec3) (out : Fin 4) : Nat :=
  tensorDotCoordEntries (S out) x out 0

/-- Declaration `tensorDot81Coord_eq` for the sparse V0/F3 representative-68 certificate. -/
lemma tensorDot81Coord_eq (S : Fin 4 → List ((Fin 4 → Fin 4) × Nat))
    (T : Fin 81 → Vec3) (hS : ∀ out, S out = canonicalCoordEntries T out)
    (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot81Coord S x out = tensorDot81 T x out := by
  calc
    tensorDot81Coord S x out = tensorDotCoordEntries (canonicalCoordEntries T out) x out 0 := by
      rw [tensorDot81Coord, hS out]
    _ = tensorDotEntries (canonicalSparseEntries T out) x out 0 := by
      rw [canonicalCoordEntries, tensorDotCoordEntries_map]
    _ = sparseDotFold T x out (List.finRange 81) 0 := by
      rw [canonicalSparseEntries]
      exact tensorDotEntries_canonical T x out (List.finRange 81) 0 (Nat.zero_lt_succ 2)
    _ = tensorDot81 T x out := by
      rw [← tensorDot81Sparse_eq]
      rfl

/-- Row-factor checker using explicitly decoded coordinate entries. -/
def factorTensor81CoordBool (S : Fin 4 → List ((Fin 4 → Fin 4) × Nat)) (ts : WTerms)
    (u : Vec3) (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => tensorDot81Coord S
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Declaration `factorTensor81CoordBool_spec` for the sparse V0/F3 representative-68 certificate. -/
lemma factorTensor81CoordBool_spec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (S : Fin 4 → List ((Fin 4 → Fin 4) × Nat))
    (T : Fin 81 → Vec3) (hS : ∀ out, S out = canonicalCoordEntries T out)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    {ts : WTerms} {u : Vec3} {a b c : WVecZ}
    (h : factorTensor81CoordBool S ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  apply factorTensor81Bool_spec hac T hT _ r
  have hM : (fun s => tensorDot81Coord S
      ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) =
      (fun s => tensorDot81 T ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]) := by
    funext s out
    exact tensorDot81Coord_eq S T hS _ out
  simpa only [factorTensor81CoordBool, factorTensor81Bool, hM] using h

end Zpd.FzpdM2.ExamplesF3.V0Negative
