import Research.Zpd.V0F4TransversalStatus
import Research.Zpd.F4LiftC3Transport
import Research.Zpd.FzpdM2ExactCountCertificates
import Research.Zpd.FzpdM2OrbitDeg4M2Action

/-!
# Positivity of the eighth `V₀/F₄` transversal representative

Representative 8 is word-reversal of the Boolean embedding of mask `0xc3`.
The canonical `0xc3` positivity certificate, ring-isomorphism transport, and
word-reversal invariance therefore decide its status without a second large
zero/dual certificate.
-/

open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FzpdM2.F4Arithmetic
open Zpd.FzpdM2.F4Arithmetic.F4

namespace Zpd.FZPDM2.V0F4.StatusCert

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

/-- The four nonzero coefficients of transversal representative 8. -/
def pos8Alpha : P4c GF4c :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1]

/-- The canonical transversal decoder gives the displayed coefficient vector. -/
lemma pos8Alpha_eq :
    (v0OfX (v0f4Reps.get ⟨8, by exact of_decide_eq_true rfl⟩)) = pos8Alpha := by
  funext j
  fin_cases j <;> rfl

/-- Representative 8 is word-reversal of the embedded mask `0xc3`. -/
lemma pos8Alpha_eq_rev4_embed : pos8Alpha =
    rev4 (embedF2 (F := GF4c) (F2TraceZero.maskCoeff 0xc3)) := by
  rw [Zpd.FzpdM2.OrbitDeg4.rev4_eq_actG4]
  funext j
  fin_cases j <;> rfl

/-- The embedded mask `0xc3` is positive in the computational `GF4c` model. -/
theorem isFZPD4_embed_maskC3_GF4c :
    IsFZPD4 (embedF2 (F := GF4c) (F2TraceZero.maskCoeff 0xc3)) := by
  let e := GF4c.ringEquivGaloisField.symm
  have hpos : IsFZPD4 (mapP4c e
      (embedF2 (F := GaloisField 2 2) (F2TraceZero.maskCoeff 0xc3))) :=
    (isFZPD4_mapP4c_iff e _).mpr
      Zpd.FzpdM2.F4LiftCount.isFZPD4_embed_maskC3_galois
  rw [mapP4c_embedF2] at hpos
  exact hpos

/-- The concrete coefficient vector of transversal representative 8 is positive. -/
theorem isFZPD4_pos8 : IsFZPD4 pos8Alpha := by
  rw [pos8Alpha_eq_rev4_embed]
  exact (Zpd.FzpdM2.ExactCountCertificate.isFZPD4_rev4_iff _).mpr
    isFZPD4_embed_maskC3_GF4c

/-- The eighth point of the proved 691-point transversal is positive. -/
theorem isFZPD4_v0f4Rep8 :
    IsFZPD4 (v0OfX (v0f4Reps.get ⟨8, by exact of_decide_eq_true rfl⟩) : P4c GF4c) := by
  rw [pos8Alpha_eq]
  exact isFZPD4_pos8

end Zpd.FZPDM2.V0F4.StatusCert

#print axioms Zpd.FZPDM2.V0F4.StatusCert.pos8Alpha
#print axioms Zpd.FZPDM2.V0F4.StatusCert.pos8Alpha_eq
#print axioms Zpd.FZPDM2.V0F4.StatusCert.pos8Alpha_eq_rev4_embed
#print axioms Zpd.FZPDM2.V0F4.StatusCert.isFZPD4_embed_maskC3_GF4c
#print axioms Zpd.FZPDM2.V0F4.StatusCert.isFZPD4_pos8
#print axioms Zpd.FZPDM2.V0F4.StatusCert.isFZPD4_v0f4Rep8
