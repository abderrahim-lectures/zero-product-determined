import Research.Zpd.FzpdM2OrbitDeg4MatrixM9
import Research.Zpd.FzpdM2LinearAlgebraCerts

/-!
# Fixed projective points as certified matrix kernels
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg4M9

noncomputable section

variable {F : Type*} [Field F]

/-- Nonzero kernel vectors of the fixed matrix. -/
abbrev NonzeroKernel (F : Type*) [Field F] (h : Fˣ × G4Paper) :=
  {v : Fin 23 → F // v ≠ 0 ∧
    Zpd.FzpdM2Certs.matMulVecLM 23 23 (fixedMatrix F h) v = 0}

/-- Fixed normalized projective points are exactly nonzero kernel vectors. -/
noncomputable def fixedCompEquivKernel (h : Fˣ × G4Paper) :
    FixedComp F h ≃ NonzeroKernel F h where
  toFun x := ⟨n4ToVec x.1.1, (n4ToVec_eq_zero_iff x.1.1).not.mpr x.1.2, by
    change fixedMatrix F h *ᵥ n4ToVec x.1.1 = 0
    rw [fixedMatrix_mulVec]
    have hx := x.2
    change (h.1 : F) • actN4 h.2 x.1.1 = x.1.1 at hx
    have hx' := congrArg (fun z : N4 F => n4ToVec z) hx
    change (h.1 : F) • n4ToVec (actN4 h.2 x.1.1) = n4ToVec x.1.1 at hx'
    rw [hx']
    exact sub_self _⟩
  invFun y := ⟨⟨vecToN4 y.1, by
      intro hz
      apply y.2.1
      have hz' := congrArg (fun z : N4 F => n4ToVec z) hz
      exact hz'⟩, by
    apply n4ToVec_injective
    have hy := y.2.2
    change fixedMatrix F h *ᵥ y.1 = 0 at hy
    have hm := fixedMatrix_mulVec h (vecToN4 y.1)
    change fixedMatrix F h *ᵥ y.1 =
      (h.1 : F) • n4ToVec (actN4 h.2 (vecToN4 y.1)) - y.1 at hm
    rw [hy] at hm
    change (h.1 : F) • n4ToVec (actN4 h.2 (vecToN4 y.1)) = y.1
    exact sub_eq_zero.mp hm.symm⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact vecToN4_n4ToVec x.1.1
  right_inv y := by
    apply Subtype.ext
    exact n4ToVec_vecToN4 y.1

lemma fixedCardComp_eq_card_nonzeroKernel (h : Fˣ × G4Paper)
    [Fintype F] [DecidableEq F] :
    fixedCardComp F h = Nat.card (NonzeroKernel F h) := by
  rw [fixedCardComp, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (fixedCompEquivKernel h)

/-- A checked kernel certificate computes the number of fixed projective
points. -/
theorem fixedCardComp_of_check {d : ℕ} {h : Fˣ × G4Paper}
    [Fintype F] [DecidableEq F]
    {cert : Zpd.FzpdM2Certs.KernelCert (F := F) 23 23 d}
    (hc : cert.Check 23 23 d (fixedMatrix F h)) :
    fixedCardComp F h = Fintype.card F ^ d - 1 := by
  rw [fixedCardComp_eq_card_nonzeroKernel]
  exact Zpd.FzpdM2Certs.card_nonzero_fixed_of_check hc

end

end Zpd.FZPDM2.OrbitDeg4M9

#print axioms Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp_of_check
