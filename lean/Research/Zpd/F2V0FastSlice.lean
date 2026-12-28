import Research.Zpd.F2V0FastCore

/-! # First-coordinate slices of the projected fast zero check

The sparse $8^4$ projected-tuple check is partitioned by its first nonscalar
coordinate.  Eight pointwise successful slices are definitionally the full
check.  This changes only kernel-reduction cost, not the certificate semantics.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Module

namespace Zpd.FzpdM2.F2V0Negative

local notation "F2" => ZMod 2

/-- The projected fast check with the first nonscalar coordinate fixed. -/
def restrictedFastCheckSlice (ac : Fin 24 → Nat) (ts : WTerms) (i : Fin 8) : Bool :=
  let out : Fin 4 → WTerms := fun r => outputTerms ac r
  (List.finRange 8).all fun j =>
    (List.finRange 8).all fun k =>
      (List.finRange 8).all fun l =>
        zeroPreservingFastCode out ts (wcode (decodeW i)) (wcode (decodeW j))
          (wcode (decodeW k)) (wcode (decodeW l))

/-- Eight first-coordinate slices recombine into the full fast check. -/
theorem restrictedFastCheck_of_slices (ac : Fin 24 → Nat) (ts : WTerms)
    (h : ∀ i, restrictedFastCheckSlice ac ts i = true) : restrictedFastCheck ac ts = true := by
  apply List.all_eq_true.mpr
  intro i _hi
  exact h i

#print axioms Zpd.FzpdM2.F2V0Negative.restrictedFastCheckSlice
#print axioms Zpd.FzpdM2.F2V0Negative.restrictedFastCheck_of_slices

end Zpd.FzpdM2.F2V0Negative
