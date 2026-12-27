import Research.Zpd.PaperNullstellensatzM2MatrixUnitCore

/-!
# Exact audit of the printed four-cycle gadget in Theorem 4.5

For one four-cycle, the printed Case 1 tuple has entries
`E11, E12, E22 + E23, E23 + γ E11`.  Its identity evaluation is `E13`, but its
rotated four-cycle evaluation is `γ(E12 + E13)`, not the claimed `γ E13`.
The last theorem evaluates the `(0,1)` entry and works over every field.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.SourceGadgetAudit

noncomputable section

variable {F : Type*} [Field F]

/-- First entry `E11` of the printed tuple. -/
def printedZero : Matrix (Fin 3) (Fin 3) F := mu F 3 0 0

/-- Second entry `E12` of the printed tuple. -/
def printedOne : Matrix (Fin 3) (Fin 3) F := mu F 3 0 1

/-- Third entry `E22 + E23` of the printed tuple. -/
def printedTwo : Matrix (Fin 3) (Fin 3) F := mu F 3 1 1 + mu F 3 1 2

/-- Last entry `E23 + γ E11` of the printed tuple. -/
def printedThree (γ : F) : Matrix (Fin 3) (Fin 3) F := mu F 3 1 2 + γ • mu F 3 0 0

/-- The identity word evaluates to `E13`. -/
theorem printed_four_cycle_identity (γ : F) :
    printedZero * printedOne * printedTwo * printedThree γ = mu F 3 0 2 := by
  exact by
    simp [printedZero, printedOne, printedTwo, printedThree, mu_mul,
      mul_add, add_mul]

/-- The rotated four-cycle word `(3,0,1,2)` has an extra `E12` summand. -/
theorem printed_four_cycle_cycle (γ : F) :
    printedThree γ * printedZero * printedOne * printedTwo =
      γ • (mu F 3 0 1 + mu F 3 0 2) := by
  exact by
    simp [printedZero, printedOne, printedTwo, printedThree, mu_mul,
      mul_add, add_mul, smul_add]

/-- Consequently the printed terminal target `γ E13` fails for every nonzero
`γ`: the actual evaluation has `(0,1)` entry `γ`, whereas the target has zero
there. -/
theorem printed_four_cycle_not_claimed_target {γ : F} (hγ : γ ≠ 0) :
    printedThree γ * printedZero * printedOne * printedTwo ≠ γ • mu F 3 0 2 := by
  rw [printed_four_cycle_cycle]
  intro h
  have h01 := congrFun (congrFun h (0 : Fin 3)) (1 : Fin 3)
  have hz : γ = 0 := by
    simpa [mu] using h01
  exact hγ hz

end

end Zpd.PaperM2.SourceGadgetAudit
