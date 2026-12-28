import Research.Zpd.V0F4OrbitKey

/-!
# The normalized `V₀/F₄` action in eight coordinates

`v0ReadN` reads the eight free coordinates from the 23 nonzero word
coordinates.  Together with `actMatrix4` and `v0BasisN`, this gives a direct
8-by-8 formula for the normalized scaled-symmetry action.  Concrete matrices
can therefore be checked once and then applied to representatives without
reevaluating quartic words or constructing subtype membership proofs.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

/-- Read the eight free coordinates from the 23 coordinates with word index
zero removed. -/
def v0ReadN : Matrix (Fin 8) (Fin 23) GF4c := fun r j => v0Cert.C r j.succ

/-- Reading after dropping word coordinate zero agrees with applying `v0Cert.C`. -/
lemma v0ReadN_mulVec_n4ToVec (v : N4 GF4c) :
    v0ReadN *ᵥ n4ToVec v = v0Cert.C *ᵥ v.1 := by
  funext r
  have hzero : v0Cert.C r 0 = 0 := by
    fin_cases r <;> rfl
  change (∑ j : Fin 23, v0Cert.C r j.succ * v.1 j.succ) =
    ∑ j : Fin 24, v0Cert.C r j * v.1 j
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [hzero, zero_mul, zero_add]

/-- The direct 8-by-8 matrix of a scaled normalized symmetry. -/
def coordActionMatrix (h : GF4cˣ × G4Paper) : Matrix (Fin 8) (Fin 8) GF4c :=
  (h.1 : GF4c) • (v0ReadN * actMatrix4 GF4c h.2 * v0BasisN)

/-- Expanded computational form of the coordinate action on one vector. -/
def coordActionEval (h : GF4cˣ × G4Paper) (z : Fin 8 → GF4c) : Fin 8 → GF4c :=
  (h.1 : GF4c) • (v0ReadN *ᵥ (actMatrix4 GF4c h.2 *ᵥ (v0BasisN *ᵥ z)))

/-- The matrix action and its expanded two-`mulVec` evaluator agree. -/
lemma coordActionMatrix_mulVec_eq_eval (h : GF4cˣ × G4Paper)
    (z : Fin 8 → GF4c) :
    coordActionMatrix h *ᵥ z = coordActionEval h z := by
  rw [coordActionMatrix, coordActionEval, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The coordinate matrix computes exactly the raw normalized action code. -/
theorem coordActionMatrix_mulVec (h : GF4cˣ × G4Paper) (x : XV0) :
    coordActionMatrix h *ᵥ v0CoordEquiv x.1 = normalizedActionCode h x := by
  let nv : N4 GF4c := ⟨(v0OfX x : P4c GF4c), x.1.2⟩
  have hn : n4ToVec nv = v0BasisN *ᵥ v0CoordEquiv x.1 :=
    n4ToVec_eq_basisN x.1
  calc
    coordActionMatrix h *ᵥ v0CoordEquiv x.1 =
        (h.1 : GF4c) • (v0ReadN *ᵥ
          (actMatrix4 GF4c h.2 *ᵥ (v0BasisN *ᵥ v0CoordEquiv x.1))) := by
      rw [coordActionMatrix, Matrix.smul_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (h.1 : GF4c) • (v0ReadN *ᵥ
          (actMatrix4 GF4c h.2 *ᵥ n4ToVec nv)) := by rw [hn]
    _ = (h.1 : GF4c) • (v0ReadN *ᵥ n4ToVec (actN4 h.2 nv)) := by
      rw [actMatrix4_mulVec]
    _ = (h.1 : GF4c) • (v0Cert.C *ᵥ (actN4 h.2 nv).1) := by
      rw [v0ReadN_mulVec_n4ToVec]
    _ = normalizedActionCode h x := by
      rw [normalizedActionCode, Matrix.mulVec_smul]
      rfl

/-- A single coordinate vector is nonzero. -/
lemma pi_single_one_ne_zero (j : Fin 8) :
    (Pi.single j (1 : GF4c) : Fin 8 → GF4c) ≠ 0 := by
  intro h
  have hj := congrFun h j
  rw [Pi.single_eq_same] at hj
  exact one_ne_zero hj

/-- Reconstruct a nonzero normalized point from its eight coordinates. -/
noncomputable def xOfCoord (z : Fin 8 → GF4c) (hz : z ≠ 0) : XV0 :=
  ⟨v0CoordEquiv.symm z, by
    intro hv
    apply hz
    have hw := congrArg v0CoordEquiv hv
    rw [v0CoordEquiv_zero, Equiv.apply_symm_apply] at hw
    exact hw⟩

/-- Reconstruction reads back exactly the supplied coordinates. -/
lemma coord_xOfCoord (z : Fin 8 → GF4c) (hz : z ≠ 0) :
    v0CoordEquiv (xOfCoord z hz).1 = z := by
  exact v0CoordEquiv.apply_symm_apply z

/-- The 144-image orbit key computed entirely in eight coordinates. -/
def coordOrbitKey (z : Fin 8 → GF4c) : Finset (Fin 8 → GF4c) :=
  Finset.univ.image (fun i : Fin 144 => coordActionMatrix (hOf144 i) *ᵥ z)

/-- The coordinate key agrees with the previously bridged raw-coefficient key. -/
theorem coordOrbitKey_eq_normalizedOrbitCodeKey (x : XV0) :
    coordOrbitKey (v0CoordEquiv x.1) = normalizedOrbitCodeKey x := by
  unfold coordOrbitKey normalizedOrbitCodeKey
  apply congrArg (fun f : Fin 144 → (Fin 8 → GF4c) => Finset.univ.image f)
  funext i
  exact coordActionMatrix_mulVec (hOf144 i) x

/-- Corrected quotient equality is equality of the direct coordinate keys. -/
theorem paperQuotient_eq_iff_coordOrbitKey_eq (x y : XV0) :
    Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y) ↔
    coordOrbitKey (v0CoordEquiv x.1) = coordOrbitKey (v0CoordEquiv y.1) := by
  calc
    Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y) ↔
      normalizedOrbitKey x = normalizedOrbitKey y := paperQuotient_eq_iff_key_eq x y
    _ ↔ normalizedOrbitCodeKey x = normalizedOrbitCodeKey y := by
      rw [normalizedOrbitCodeKey_eq, normalizedOrbitCodeKey_eq]
    _ ↔ coordOrbitKey (v0CoordEquiv x.1) = coordOrbitKey (v0CoordEquiv y.1) := by
      rw [coordOrbitKey_eq_normalizedOrbitCodeKey, coordOrbitKey_eq_normalizedOrbitCodeKey]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0ReadN
#print axioms Zpd.FZPDM2.V0F4.v0ReadN_mulVec_n4ToVec
#print axioms Zpd.FZPDM2.V0F4.coordActionMatrix
#print axioms Zpd.FZPDM2.V0F4.coordActionEval
#print axioms Zpd.FZPDM2.V0F4.coordActionMatrix_mulVec_eq_eval
#print axioms Zpd.FZPDM2.V0F4.coordActionMatrix_mulVec
#print axioms Zpd.FZPDM2.V0F4.pi_single_one_ne_zero
#print axioms Zpd.FZPDM2.V0F4.xOfCoord
#print axioms Zpd.FZPDM2.V0F4.coord_xOfCoord
#print axioms Zpd.FZPDM2.V0F4.coordOrbitKey
#print axioms Zpd.FZPDM2.V0F4.coordOrbitKey_eq_normalizedOrbitCodeKey
#print axioms Zpd.FZPDM2.V0F4.paperQuotient_eq_iff_coordOrbitKey_eq
