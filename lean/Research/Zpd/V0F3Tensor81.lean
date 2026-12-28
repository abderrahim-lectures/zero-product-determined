import Research.Zpd.V0F3TensorCore

/-! # The 81 nonidentity tensor coordinates

The full-coordinate expansion has 256 terms.  On a nonscalar complement, every
term containing the identity coordinate has a zero factor.  This file removes
those 175 terms by an explicit finite equivalence and a sum-subtype argument. -/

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

/-- Coordinate tuples containing no identity-basis index. -/
abbrev RestrictedIdx := {r : Fin 4 → Fin 4 // ∀ s, r s ≠ 0}

/-- The base-three digits, converted to the three nonidentity coordinates. -/
def restrictedDigit (q : Fin 81) : Fin 4 → Fin 4 := fun s => (digit3 q s).succ

/-- A restricted base-three index as a nonidentity coordinate tuple. -/
def restrictedMap (q : Fin 81) : RestrictedIdx :=
  ⟨restrictedDigit q, fun s => Fin.succ_ne_zero _⟩

/-- The 81 nonidentity tuples are enumerated by base-three digits. -/
lemma restrictedMap_bijective : Function.Bijective restrictedMap :=
  of_decide_eq_true rfl

/-- Equivalence between the 81 tensor indices and nonidentity coordinates. -/
noncomputable def restrictedEquiv : Fin 81 ≃ RestrictedIdx :=
  Equiv.ofBijective restrictedMap restrictedMap_bijective

/-- Decode an arbitrary coordinate tuple as four coded matrices. -/
def fullPointCode (r : Fin 4 → Fin 4) : Fin 4 → Vec3 :=
  fun s => stdOfB (basisVec (r s))

/-- Product of the four selected coordinates of a packed input. -/
def tupleCode (r : Fin 4 → Fin 4) (x : Fin 4 → Vec3) : Nat :=
  mul3 (mul3 (mul3 (x 0 (r 0)) (x 1 (r 1))) (x 2 (r 2))) (x 3 (r 3))

/-- A coordinate product casts to the product of coordinate functionals. -/
lemma tupleCode_prod (r : Fin 4 → Fin 4) (x : Fin 4 → Vec3) :
    (tupleCode r x : F3) = ∏ s, bcoordLM (r s) (bmat (x s)) := by
  simp only [tupleCode, Fin.prod_univ_four, cast_mul3, bcoordLM_bmat]

/-- Dot product with the 81 nonidentity tensor coordinates. -/
def tensorDot81 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) : Nat :=
  (List.finRange 81).foldl
    (fun a q => add3 a (mul3 (tupleCode (restrictedDigit q) x) (T q out))) 0

/-- Casting the recursive 81-point dot product gives its list sum. -/
lemma cast_tensorDot81_aux (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 81)) (acc : Nat) :
    ((xs.foldl (fun a q => add3 a (mul3 (tupleCode (restrictedDigit q) x) (T q out)))
      acc : Nat) : F3) =
      (acc : F3) + (xs.map (fun q =>
        (tupleCode (restrictedDigit q) x : F3) * (T q out : F3))).sum := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons q xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, cast_add3, cast_mul3]
      exact add_assoc _ _ _

/-- The 81-point dot product casts to a finite sum. -/
lemma cast_tensorDot81 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    (tensorDot81 T x out : F3) =
      ∑ q, (tupleCode (restrictedDigit q) x : F3) * (T q out : F3) := by
  rw [tensorDot81, cast_tensorDot81_aux, Nat.cast_zero, zero_add, Fin.sum_univ_def]

/-- Tensor evaluation on a nonscalar input agrees with `eval4`. -/
lemma cast_tensorDot81_semantic {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 81 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    (x : Fin 4 → Vec3) (hx : ∀ s, x s 0 = 0) (out : Fin 4) :
    (tensorDot81 T x out : F3) = coord4 (eval4 α (fun s => bmat (x s))) out := by
  classical
  rw [cast_tensorDot81]
  calc
    (∑ q, (tupleCode (restrictedDigit q) x : F3) * (T q out : F3)) =
        ∑ q, (∏ s, bcoordLM (restrictedDigit q s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint (restrictedDigit q))) out := by
      apply Finset.sum_congr rfl
      intro q _
      rw [tupleCode_prod, hT q]
      have h := congrArg (fun X : M2 F3 => coord4 X out)
        (matOfVec_evalVec ac hac (fullPointCode (restrictedDigit q)))
      have hfull : (fun s => matOfVec (fullPointCode (restrictedDigit q) s)) =
          fullPoint (restrictedDigit q) := by
        funext s
        rfl
      rw [coord4_matOfVec, hfull] at h
      rw [h]
    _ = ∑ r : RestrictedIdx, (∏ s, bcoordLM (r.1 s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r.1)) out := by
      have hsum := Equiv.sum_comp restrictedEquiv
        (fun r : RestrictedIdx => (∏ s, bcoordLM (r.1 s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r.1)) out)
      exact hsum
    _ = ∑ r : Fin 4 → Fin 4, (∏ s, bcoordLM (r s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r)) out := by
      let p : (Fin 4 → Fin 4) → Prop := fun r => ∀ s, r s ≠ 0
      let S : Finset (Fin 4 → Fin 4) := Finset.univ.filter p
      let f : (Fin 4 → Fin 4) → F3 := fun r =>
        (∏ s, bcoordLM (r s) (bmat (x s))) * coord4 (eval4 α (fullPoint r)) out
      have hmem (r : Fin 4 → Fin 4) : r ∈ S ↔ p r := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfull : (∑ r ∈ S, f r) = ∑ r, f r := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r _ hr
        have hnr : ¬ ∀ s, r s ≠ 0 := by
          intro hp
          apply hr
          exact hmem r |>.mpr hp
        obtain ⟨s, hs⟩ := not_forall.mp hnr
        have hs0 : r s = 0 := not_not.mp hs
        have hz : (∏ s, bcoordLM (r s) (bmat (x s))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ s)
          rw [hs0, bcoordLM_bmat, hx s]
          exact Nat.cast_zero
        change (∏ s, bcoordLM (r s) (bmat (x s))) *
          coord4 (eval4 α (fullPoint r)) out = 0
        rw [hz, zero_mul]
      calc
        (∑ r : RestrictedIdx, (∏ s, bcoordLM (r.1 s) (bmat (x s))) *
            coord4 (eval4 α (fullPoint r.1)) out) = ∑ r ∈ S, f r := by
          refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
          · intro r _
            exact (hmem r.1).mpr r.2
          · intro r₁ _ r₂ _ h
            exact Subtype.ext h
          · intro b hb
            refine ⟨⟨b, (hmem b).mp hb⟩, Finset.mem_univ _, rfl⟩
          · intro r _
            rfl
        _ = ∑ r, f r := hfull
    _ = coord4 (eval4 α (fun s => bmat (x s))) out := by
      rw [eval4_expand]
      simp only [coord4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The restricted fourth-slot slice using only 81 tensor coordinates. -/
def sliceWTensor81 (ac : Fin 24 → Nat) (T : Fin 81 → Vec3)
    (a b c : WVecZ) : Matrix (Fin 4) (Fin 3) Nat :=
  fun out s => tensorDot81 T ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] out

/-- Casting the 81-point tensor slice agrees with the semantic slice. -/
lemma cast_sliceWTensor81 {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 81 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    (a b c : WVecZ) (out : Fin 4) (s : Fin 3) :
    (sliceWTensor81 ac T a b c out s : F3) =
      coord4 (eval4 α ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)]) out := by
  have h := cast_tensorDot81_semantic hac T hT
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)] (by
      intro t
      fin_cases t <;> rfl) out
  have hvec : (fun t => bmat ((![wcode a, wcode b, wcode c, wcode (wbasisVec s)] :
      Fin 4 → Vec3) t)) = ![bmatW a, bmatW b, bmatW c, bmatW (wbasisVec s)] := by
    funext t
    fin_cases t <;> rfl
  rw [hvec] at h
  exact h

/-- Modular accumulation over 81 points stays below three. -/
lemma tensorDot81_fold_lt3 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4)
    (xs : List (Fin 81)) (acc : Nat) (hacc : acc < 3) :
    (xs.foldl (fun a q => add3 a (mul3 (tupleCode (restrictedDigit q) x) (T q out)))
      acc) < 3 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons q xs ih =>
      rw [List.foldl_cons]
      apply ih
      exact Nat.mod_lt _ (by norm_num)

/-- Every 81-point tensor dot product is below three. -/
lemma tensorDot81_lt3 (T : Fin 81 → Vec3) (x : Fin 4 → Vec3) (out : Fin 4) :
    tensorDot81 T x out < 3 := by
  apply tensorDot81_fold_lt3
  exact Nat.zero_lt_succ 2

/-- The 81-point tensor slice is literally the original restricted slice. -/
lemma sliceW_eq_tensor81 {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 81 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q))) (a b c : WVecZ) :
    sliceW ac a b c = sliceWTensor81 ac T a b c := by
  ext out s
  apply val_inj3 (sliceW_lt3 ac a b c out s) (tensorDot81_lt3 T _ out)
  change (sliceW ac a b c out s : F3) = (sliceWTensor81 ac T a b c out s : F3)
  exact (cast_sliceW hac a b c out s).trans (cast_sliceWTensor81 hac T hT a b c out s).symm

/-- Check three row-factor equations using the 81-point tensor. -/
def factorTensor81Bool (ac : Fin 24 → Nat) (T : Fin 81 → Vec3) (ts : WTerms)
    (u : Vec3) (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => tensorDot81 T
    ![wcode a, wcode b, wcode c, wcode (wbasisVec s)]
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Soundness of the 81-point row-factor checker for the original slice. -/
lemma factorTensor81Bool_spec {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (T : Fin 81 → Vec3)
    (hT : ∀ q, T q = evalVec ac (fullPointCode (restrictedDigit q)))
    {ts : WTerms} {u : Vec3} {a b c : WVecZ}
    (h : factorTensor81Bool ac T ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  have hr := (List.all_eq_true.mp h) r (List.mem_finRange r)
  change (if rowCombW u (sliceWTensor81 ac T a b c) r = ellW ts a b c r
    then true else false) = true at hr
  by_cases heq : rowCombW u (sliceWTensor81 ac T a b c) r = ellW ts a b c r
  · rw [sliceW_eq_tensor81 hac T hT]
    exact heq
  · rw [if_neg heq] at hr
    cases hr

end Zpd.FzpdM2.ExamplesF3.V0Negative
