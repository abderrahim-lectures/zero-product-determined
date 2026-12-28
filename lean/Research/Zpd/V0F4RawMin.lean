import Research.Zpd.V0F4Signature

/-!
# Raw-list minimum codes for the `V₀/F₄` orbit certificate

No finite-set computation is used here.  The 144 coded action images form a
list.  Right multiplication of the symmetry indices permutes that list, and
`List.minimum` is invariant under such permutations.  Therefore distinct raw
minima already imply distinct corrected orbits.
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

/-- The raw list of all 144 coded symmetry images. -/
def dataOrbitCodeList (z : Fin 8 → GF4c) : List Nat :=
  (List.finRange 144).map (fun i => vecCode (v0f4ActionData i *ᵥ z))

/-- The minimum raw code, computed by one linear scan. -/
def dataOrbitRawMin (z : Fin 8 → GF4c) : WithTop Nat :=
  (dataOrbitCodeList z).minimum

/-- The 8-by-8 matrices implement composition of the normalized group action. -/
theorem coordActionMatrix_mul_action (a b : GF4cˣ × G4Paper) (x : XV0) :
    coordActionMatrix (a * b) *ᵥ v0CoordEquiv x.1 =
      coordActionMatrix a *ᵥ (coordActionMatrix b *ᵥ v0CoordEquiv x.1) := by
  calc
    coordActionMatrix (a * b) *ᵥ v0CoordEquiv x.1 =
        normalizedActionCode (a * b) x := coordActionMatrix_mulVec (a * b) x
    _ = v0CoordEquiv (((a * b) • x).1) := normalizedActionCode_eq (a * b) x
    _ = v0CoordEquiv ((a • (b • x)).1) := by rw [mul_smul]
    _ = normalizedActionCode a (b • x) := (normalizedActionCode_eq a (b • x)).symm
    _ = coordActionMatrix a *ᵥ v0CoordEquiv (b • x).1 :=
      (coordActionMatrix_mulVec a (b • x)).symm
    _ = coordActionMatrix a *ᵥ normalizedActionCode b x := by
      rw [← normalizedActionCode_eq]
    _ = coordActionMatrix a *ᵥ (coordActionMatrix b *ᵥ v0CoordEquiv x.1) := by
      rw [coordActionMatrix_mulVec]

/-- Right multiplication of symmetry indices gives a permutation of the raw
code list. -/
theorem dataOrbitCodeList_perm_smul_of_check
    (hcheck : ∀ i : Fin 144,
      v0f4ActionData i = coordActionMatrix (hOf144 i))
    (k : GF4cˣ × G4Paper) (x : XV0) :
    List.Perm (dataOrbitCodeList (v0CoordEquiv (k • x).1))
      (dataOrbitCodeList (v0CoordEquiv x.1)) := by
  let e : Equiv.Perm (Fin 144) :=
    h144Equiv.trans ((Equiv.mulRight k).trans h144Equiv.symm)
  let f : Fin 144 → Nat := fun i => vecCode (v0f4ActionData i *ᵥ v0CoordEquiv x.1)
  have hp := e.map_finRange_perm.map f
  have hei (i : Fin 144) : hOf144 (e i) = hOf144 i * k := by
    exact h144Equiv.apply_symm_apply (hOf144 i * k)
  have hleft : (List.finRange 144 |>.map e |>.map f) =
      dataOrbitCodeList (v0CoordEquiv (k • x).1) := by
    rw [List.map_map]
    apply congrArg (fun g : Fin 144 → Nat => (List.finRange 144).map g)
    funext i
    calc
      vecCode (v0f4ActionData (e i) *ᵥ v0CoordEquiv x.1) =
          vecCode (coordActionMatrix (hOf144 (e i)) *ᵥ v0CoordEquiv x.1) := by
        rw [hcheck]
      _ = vecCode (coordActionMatrix (hOf144 i * k) *ᵥ v0CoordEquiv x.1) := by
        rw [hei]
      _ = vecCode (coordActionMatrix (hOf144 i) *ᵥ
          (coordActionMatrix k *ᵥ v0CoordEquiv x.1)) := by
        rw [coordActionMatrix_mul_action]
      _ = vecCode (coordActionMatrix (hOf144 i) *ᵥ normalizedActionCode k x) := by
        rw [coordActionMatrix_mulVec]
      _ = vecCode (coordActionMatrix (hOf144 i) *ᵥ
          v0CoordEquiv (k • x).1) := by
        rw [normalizedActionCode_eq]
      _ = vecCode (v0f4ActionData i *ᵥ v0CoordEquiv (k • x).1) := by
        rw [hcheck]
  rw [hleft] at hp
  exact hp

/-- Corrected quotient equality forces equality of the raw minimum codes. -/
theorem dataOrbitRawMin_eq_of_paperQuotient_eq_of_check
    (hcheck : ∀ i : Fin 144,
      v0f4ActionData i = coordActionMatrix (hOf144 i))
    {x y : XV0}
    (hq : Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y)) :
    dataOrbitRawMin (v0CoordEquiv x.1) = dataOrbitRawMin (v0CoordEquiv y.1) := by
  have hn : Quotient.mk (MulAction.orbitRel (GF4cˣ × G4Paper) XV0) x =
      Quotient.mk (MulAction.orbitRel (GF4cˣ × G4Paper) XV0) y := by
    apply paperOrbitEquiv.injective
    apply Subtype.ext
    exact hq
  have hab : x ∈ MulAction.orbit (GF4cˣ × G4Paper) y := Quotient.exact hn
  obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hab
  have hp := dataOrbitCodeList_perm_smul_of_check hcheck k y
  rw [hk] at hp
  exact hp.minimum_eq

/-- Raw-minimum duplicate-freeness proves corrected quotient
duplicate-freeness for the underlying representatives. -/
theorem paperNodup_underlying_of_rawMin_nodup_of_check
    (hcheck : ∀ i : Fin 144,
      v0f4ActionData i = coordActionMatrix (hOf144 i))
    (reps : List XV0)
    (hmin : (reps.map (fun x => dataOrbitRawMin (v0CoordEquiv x.1))).Nodup) :
    ((reps.map v0OfX).map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup := by
  rw [List.map_map]
  have hraw : reps.Nodup := List.Nodup.of_map _ hmin
  apply hraw.map_on
  intro x hx y hy hq
  apply List.inj_on_of_nodup_map hmin hx hy
  exact dataOrbitRawMin_eq_of_paperQuotient_eq_of_check hcheck hq

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.dataOrbitCodeList
#print axioms Zpd.FZPDM2.V0F4.dataOrbitRawMin
#print axioms Zpd.FZPDM2.V0F4.coordActionMatrix_mul_action
#print axioms Zpd.FZPDM2.V0F4.dataOrbitCodeList_perm_smul_of_check
#print axioms Zpd.FZPDM2.V0F4.dataOrbitRawMin_eq_of_paperQuotient_eq_of_check
#print axioms Zpd.FZPDM2.V0F4.paperNodup_underlying_of_rawMin_nodup_of_check
