import Research.Zpd.V0F4FastData

/-!
# A small exact evaluator for the normalized `V₀/F₄` action

The canonical coordinate matrix is retained as the semantic interface.  The
alternative evaluator below uses `actG4Comp_apply` directly, avoiding the two
23-coordinate matrix multiplications in `coordActionEval`.  The eight output
coordinates are the word coordinates `13,15,18,19,20,21,22,23` selected by
`v0Cert.C`.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Zpd.FZPDM2.V0F4

/-- Word coordinates read by the eight-row matrix `v0Cert.C`. -/
def v0WordCoord : Fin 8 → Fin 24 := ![13, 15, 18, 19, 20, 21, 22, 23]

/-- The checked coordinate matrix literally reads the eight selected words. -/
lemma v0Cert_read (v : N4 GF4c) (r : Fin 8) :
    (v0Cert.C *ᵥ v.1) r = v.1 (v0WordCoord r) := by
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, v0Cert, v0WordCoord,
    Fin.sum_univ_succ]
  all_goals ring

/-- Every coefficient of the standard quartic is one in characteristic two. -/
lemma s4Coeff_GF4 (i : Fin 24) : s4Coeff GF4c i = 1 := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- A direct action evaluator: relabel the expanded kernel-basis vector and
subtract its zeroth word, then scale. -/
def fastNormalizedAction (h : GF4cˣ × G4Paper) (z : Fin 8 → GF4c) :
    Fin 8 → GF4c := fun r =>
  (h.1 : GF4c) *
    (((v0Cert.B *ᵥ z) ((g4IdxComp h.2).symm (v0WordCoord r))) -
      ((v0Cert.B *ᵥ z) ((g4IdxComp h.2).symm 0)))

/-- The direct evaluator equals the canonical coordinate-matrix action. -/
theorem coordActionMatrix_mulVec_eq_fast (h : GF4cˣ × G4Paper)
    (z : Fin 8 → GF4c) :
    coordActionMatrix h *ᵥ z = fastNormalizedAction h z := by
  let v : V0N4 := v0CoordEquiv.symm z
  let nv : N4 GF4c := ⟨(v.1 : P4c GF4c), v.2⟩
  have hv : v0CoordEquiv v = z := v0CoordEquiv.apply_symm_apply z
  have hb : (v.1 : P4c GF4c) = v0Cert.B *ᵥ z := by
    rw [v0Coord_expand, hv]
  rw [← hv, coordActionMatrix_mulVec_eq_eval]
  unfold coordActionEval
  change (h.1 : GF4c) •
    (v0ReadN *ᵥ (actMatrix4 GF4c h.2 *ᵥ (v0BasisN *ᵥ v0CoordEquiv v))) = _
  have hn : n4ToVec nv = v0BasisN *ᵥ v0CoordEquiv v := n4ToVec_eq_basisN v
  rw [← hn, actMatrix4_mulVec, v0ReadN_mulVec_n4ToVec]
  funext r
  change (h.1 : GF4c) * (v0Cert.C *ᵥ (actN4 h.2 nv).1) r = _
  rw [v0Cert_read]
  simp only [actN4, toN4, norm4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    actG4Comp_apply, s4Coeff_GF4, mul_one, fastNormalizedAction, nv, hb, hv]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0WordCoord
#print axioms Zpd.FZPDM2.V0F4.v0Cert_read
#print axioms Zpd.FZPDM2.V0F4.s4Coeff_GF4
#print axioms Zpd.FZPDM2.V0F4.fastNormalizedAction
#print axioms Zpd.FZPDM2.V0F4.coordActionMatrix_mulVec_eq_fast
