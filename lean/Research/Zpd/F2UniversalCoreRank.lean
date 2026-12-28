import Research.Zpd.F2UniversalCoreSemantic

open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 50000
set_option maxRecDepth 40000
namespace Zpd.FzpdM2.F2UniversalCore
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
local notation "F2" => ZMod 2


/-- A left inverse for a coordinate minor proves independence of the rows.
The row function and minor are abstract so elaboration never unfolds concrete
certificate data during the linear-algebra argument. -/
theorem linearIndependent_of_leftInverse {N : Nat}
    (row : Fin N → (Fin 4 → Fin 3) → F2) (piv : Fin N → Fin 81)
    (L B : Matrix (Fin N) (Fin N) F2)
    (hB : ∀ i j, B i j = row i (triTuple (piv j))) (hL : L * B = 1) :
    LinearIndependent F2 row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hminor : g ᵥ* B = 0 := by
    ext j
    have hj0 := congrFun hg (triTuple (piv j))
    have hj1 : (∑ i, (g i • row i) (triTuple (piv j))) = 0 := by
      rw [← Finset.sum_apply]
      exact hj0
    have hj : (∑ i, g i * row i (triTuple (piv j))) = 0 := by
      rw [← hj1]
      apply Finset.sum_congr rfl
      intro i _hi
      rfl
    calc
      (g ᵥ* B) j = ∑ i, g i * B i j := Matrix.vecMul_apply_eq_sum g B j
      _ = ∑ i, g i * row i (triTuple (piv j)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hB]
      _ = 0 := hj
  have hBL : B * L = 1 := mul_eq_one_comm.mp hL
  have hzero : g = 0 := by
    calc
      g = g ᵥ* 1 := (Matrix.vecMul_one g).symm
      _ = g ᵥ* (B * L) := by rw [hBL]
      _ = (g ᵥ* B) ᵥ* L := (Matrix.vecMul_vecMul g B L).symm
      _ = 0 ᵥ* L := by rw [hminor]
      _ = 0 := Matrix.zero_vecMul L
  exact congrFun hzero

/-- The 47 universal coordinate rows are linearly independent. -/
theorem linearIndependent_universalRow : LinearIndependent F2 universalRow := by
  apply linearIndependent_of_leftInverse universalRow universalPiv
    universalLeftF universalMinor
  · intro i j
    rfl
  · exact universalLeft_mul_minor

end Zpd.FzpdM2.F2UniversalCore
