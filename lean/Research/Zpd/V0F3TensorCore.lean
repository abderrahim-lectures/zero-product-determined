import Research.Zpd.V0F3NegativeCore

/-! # Tensor-evaluation certificates for scalar-blind quartics

A certificate tensor tabulates the quartic only on the 256 full coordinate
points.  All remaining evaluations are modular dot products.  The semantic
bridge is the already proved `eval4_expand`, so the new checker assumes no
rank or sampled-evaluation claim. -/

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

/-- Evaluate a tabulated quartic tensor on one packed input tuple. -/
def tensorDot (T : Fin 256 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) : Nat :=
  (List.finRange 256).foldl
    (fun a q => add3 a (mul3 (uCoordCode q x) (T q out))) 0

/-- Casting the recursive tensor dot product gives the corresponding list sum. -/
lemma cast_tensorDot_aux (T : Fin 256 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 256)) (acc : Nat) :
    ((xs.foldl (fun a q => add3 a (mul3 (uCoordCode q x) (T q out))) acc : Nat) : F3) =
      (acc : F3) + (xs.map (fun q => (uCoordCode q x : F3) * (T q out : F3))).sum := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons q xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, cast_add3, cast_mul3]
      exact add_assoc _ _ _

/-- The tensor dot product casts to the finite sum over all coordinate points. -/
lemma cast_tensorDot (T : Fin 256 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    (tensorDot T x out : F3) = ∑ q, (uCoordCode q x : F3) * (T q out : F3) := by
  rw [tensorDot, cast_tensorDot_aux, Nat.cast_zero, zero_add, Fin.sum_univ_def]

/-- A packed coordinate monomial is the product of the four coordinate values. -/
lemma uCoordCode_prod (q : Fin 256) (x : Fin 4 → Vec3) :
    (uCoordCode q x : F3) = ∏ s, bcoordLM (digit4 q s) (bmat (x s)) := by
  rw [← uCoordForm_bmat, uCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

/-- Semantic soundness of tensor evaluation, using the canonical expansion of
`eval4` over full coordinate points. -/
lemma cast_tensorDot_semantic {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 256 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullCode q)) (x : Fin 4 → Vec3) (out : Fin 4) :
    (tensorDot T x out : F3) = coord4 (eval4 α (fun s => bmat (x s))) out := by
  rw [cast_tensorDot]
  calc
    (∑ q, (uCoordCode q x : F3) * (T q out : F3)) =
        ∑ q, (∏ s, bcoordLM (digit4 q s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint (digit4 q))) out := by
      apply Finset.sum_congr rfl
      intro q _
      rw [uCoordCode_prod, hT q]
      have h := congrArg (fun X : M2 F3 => coord4 X out)
        (matOfVec_evalVec ac hac (fullCode q))
      have hfull : (fun s => matOfVec (fullCode q s)) = fullPoint (digit4 q) := by
        funext s
        rfl
      rw [coord4_matOfVec, hfull] at h
      rw [h]
    _ = ∑ r : Fin 4 → Fin 4, (∏ s, bcoordLM (r s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r)) out := by
      have hsum := Equiv.sum_comp (Equiv.ofBijective digit4 digit4_bijective)
        (fun r : Fin 4 → Fin 4 => (∏ s, bcoordLM (r s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r)) out)
      exact hsum
    _ = coord4 (eval4 α (fun s => bmat (x s))) out := by
      rw [eval4_expand]
      simp only [coord4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The restricted fourth-slot slice computed from a certificate tensor. -/
def sliceWTensor (ac : Fin 24 → Nat) (T : Fin 256 → Vec3)
    (a b c : WVecZ) : Matrix (Fin 4) (Fin 3) Nat :=
  fun out s => tensorDot T ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] out

/-- Casting the tensor slice agrees with the semantic restricted slice. -/
lemma cast_sliceWTensor {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 256 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullCode q)) (a b c : WVecZ) (out : Fin 4) (s : Fin 3) :
    (sliceWTensor ac T a b c out s : F3) =
      coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)]) out := by
  have h := cast_tensorDot_semantic hac T hT
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] out
  have hvec : (fun t => bmat ((![wcode a, wcode b, wcode c, wcode (wbasisVec s)] :
      Fin 4 → Vec3) t)) = ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)] := by
    funext t
    fin_cases t <;> rfl
  rw [hvec] at h
  exact h

/-- Every entry of a coded matrix sum is below three. -/
lemma addVec_lt3 (a b : Vec3) (r : Fin 4) : addVec a b r < 3 := by
  fin_cases r <;> exact Nat.mod_lt _ (by norm_num)

/-- Every entry of the original evaluator is below three. -/
lemma evalVec_lt3 (ac : Fin 24 → Nat) (x : Fin 4 → Vec3) (r : Fin 4) :
    evalVec ac x r < 3 := by
  unfold evalVec
  exact addVec_lt3 _ _ r

/-- Every entry of the original restricted slice is below three. -/
lemma sliceW_lt3 (ac : Fin 24 → Nat) (a b c : WVecZ) (out : Fin 4) (s : Fin 3) :
    sliceW ac a b c out s < 3 := by
  unfold sliceW
  exact evalVec_lt3 _ _ _

/-- Modular tensor accumulation stays below three. -/
lemma tensorDot_fold_lt3 (T : Fin 256 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 256)) (acc : Nat) (hacc : acc < 3) :
    (xs.foldl (fun a q => add3 a (mul3 (uCoordCode q x) (T q out))) acc) < 3 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons q xs ih =>
      rw [List.foldl_cons]
      apply ih
      exact Nat.mod_lt _ (by norm_num)

/-- Every tensor dot product is below three. -/
lemma tensorDot_lt3 (T : Fin 256 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot T x out < 3 := by
  apply tensorDot_fold_lt3
  exact Nat.zero_lt_succ 2

/-- Natural representatives below three are determined by their casts. -/
lemma val_inj3 {a b : Nat} (ha : a < 3) (hb : b < 3) (h : (a : F3) = (b : F3)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- The tensor slice is literally the original restricted slice, not merely
an isomorphic arithmetic approximation. -/
lemma sliceW_eq_tensor {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 256 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullCode q)) (a b c : WVecZ) :
    sliceW ac a b c = sliceWTensor ac T a b c := by
  ext out s
  apply val_inj3 (sliceW_lt3 ac a b c out s) (tensorDot_lt3 T _ out)
  change (sliceW ac a b c out s : F3) = (sliceWTensor ac T a b c out s : F3)
  exact (cast_sliceW hac a b c out s).trans (cast_sliceWTensor hac T hT a b c out s).symm

/-- Check three row-factor equations using only tensor dot products. -/
def factorTensorBool (ac : Fin 24 → Nat) (T : Fin 256 → Vec3) (ts : WTerms)
    (u : Vec3) (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => tensorDot T
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Soundness of the tensor row-factor checker for the original slice. -/
lemma factorTensorBool_spec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 256 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullCode q)) {ts : WTerms} {u : Vec3}
    {a b c : WVecZ} (h : factorTensorBool ac T ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  have hr := (List.all_eq_true.mp h) r (List.mem_finRange r)
  change (if rowCombW u (sliceWTensor ac T a b c) r = ellW ts a b c r
    then true else false) = true at hr
  by_cases heq : rowCombW u (sliceWTensor ac T a b c) r = ellW ts a b c r
  · rw [sliceW_eq_tensor hac T hT]
    exact heq
  · rw [if_neg heq] at hr
    cases hr

end Zpd.FzpdM2.ExamplesF3.V0Negative
