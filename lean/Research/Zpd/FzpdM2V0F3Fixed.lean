import Research.Zpd.FzpdM2V0F3Enum

/-!
# Fixed spaces in the V0 Burnside computation

This module identifies each fixed space with the kernel of its certificate matrix.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

namespace Zpd.FZPDM2.V0F3

noncomputable section

/-- Nonzero fixed vectors in the eight scalar-blind coordinates. -/
abbrev NonzeroFixedV0 (h : (ZMod 3)ˣ × G4Paper) :=
  {w : Fin 8 → ZMod 3 // w ≠ 0 ∧
    Zpd.FzpdM2Certs.matMulVecLM 23 8 (fixedMatrix (ZMod 3) h * v0BasisN) w = 0}

/-- Fixed normalized scalar-blind projective points are the nonzero kernel of
the fixed matrix restricted to the eight-coordinate basis. -/
def fixedV0EquivKernel (h : (ZMod 3)ˣ × G4Paper) :
    MulAction.fixedBy XV0 h ≃ NonzeroFixedV0 h where
  toFun x := ⟨v0CoordEquiv x.1.1, by
    intro hw
    apply x.1.2
    apply v0CoordEquiv.injective
    rw [hw, v0CoordEquiv_zero], by
    have hx : h • x.1 = x.1 := x.2
    have hxV := congrArg (fun z : XV0 => z.1) hx
    change (h.1 : ZMod 3) • actV0N4 h.2 x.1.1 = x.1.1 at hxV
    let nv : N4 (ZMod 3) := ⟨(x.1.1 : P4c (ZMod 3)), x.1.1.2⟩
    have hxN : (h.1 : ZMod 3) • actN4 h.2 nv = nv := by
      apply Subtype.ext
      exact congrArg (fun z : V0N4 => (z.1 : P4c (ZMod 3))) hxV
    have hxNV := congrArg n4ToVec hxN
    change (h.1 : ZMod 3) • n4ToVec (actN4 h.2 nv) = n4ToVec nv at hxNV
    have hf : fixedMatrix (ZMod 3) h *ᵥ n4ToVec nv = 0 := by
      rw [fixedMatrix_mulVec, hxNV]
      exact sub_self _
    change (fixedMatrix (ZMod 3) h * v0BasisN) *ᵥ v0CoordEquiv x.1.1 = 0
    rw [← Matrix.mulVec_mulVec]
    rw [← n4ToVec_eq_basisN x.1.1]
    exact hf⟩
  invFun y := ⟨⟨v0CoordEquiv.symm y.1, by
    intro hv
    apply y.2.1
    have hw := congrArg v0CoordEquiv hv
    rw [v0CoordEquiv_zero, Equiv.apply_symm_apply] at hw
    exact hw⟩, by
    apply Subtype.ext
    let v : V0N4 := v0CoordEquiv.symm y.1
    let nv : N4 (ZMod 3) := ⟨(v.1 : P4c (ZMod 3)), v.2⟩
    have hn : n4ToVec nv = v0BasisN *ᵥ y.1 := by
      rw [n4ToVec_eq_basisN]
      change v0BasisN *ᵥ v0CoordEquiv (v0CoordEquiv.symm y.1) = v0BasisN *ᵥ y.1
      rw [Equiv.apply_symm_apply]
    have hf : fixedMatrix (ZMod 3) h *ᵥ n4ToVec nv = 0 := by
      rw [hn, Matrix.mulVec_mulVec]
      exact y.2.2
    have hm := fixedMatrix_mulVec h nv
    rw [hf] at hm
    have hxN : (h.1 : ZMod 3) • actN4 h.2 nv = nv := by
      apply n4ToVec_injective
      exact sub_eq_zero.mp hm.symm
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : N4 (ZMod 3) => (z : P4c (ZMod 3))) hxN⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact v0CoordEquiv.symm_apply_apply x.1.1
  right_inv y := by
    apply Subtype.ext
    exact v0CoordEquiv.apply_symm_apply y.1

/-- A checked restricted-kernel certificate computes the fixed-point cardinality. -/
lemma fixedV0Card_of_check {d : ℕ} {h : (ZMod 3)ˣ × G4Paper}
    {cert : Zpd.FzpdM2Certs.KernelCert (F := ZMod 3) 23 8 d}
    (hc : cert.Check 23 8 d (fixedMatrix (ZMod 3) h * v0BasisN)) :
    Fintype.card (MulAction.fixedBy XV0 h) = 3 ^ d - 1 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedV0EquivKernel h)]
  simpa only [ZMod.card] using
    (Zpd.FzpdM2Certs.card_nonzero_fixed_of_check hc)

end

end Zpd.FZPDM2.V0F3
