import Research.Zpd.V0F4OrbitSaturation

/-!
# A computable orbit key for the normalized `V₀/F₄` action

The key of a nonzero normalized scalar-blind vector is the finite set of its
144 scaled-symmetry images, written in the canonical eight coordinates. Two
keys are equal exactly when the normalized group orbits agree. The existing
`paperOrbitEquiv` turns this into the same criterion for corrected paper
quotient classes.

Consequently a kernel-checked `Nodup` statement for keys proves quotient
distinctness; it is not an appeal to an external census. The final theorem
still leaves the semantic status checks and the concrete list as explicit
inputs.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

/-- The underlying scalar-blind vector of a nonzero normalized point. -/
def v0OfX (x : XV0) : V0Space GF4c := x.1.1

/-- Every nonzero normalized point lies outside the standard-polynomial line. -/
lemma nonLineV0_v0OfX (x : XV0) : NonLineV0 (v0OfX x) := by
  exact normalized_not_mem x.1 x.2

/-- The computable key of a normalized orbit: all 144 scaled-symmetry images
in the canonical eight-coordinate basis. -/
noncomputable def normalizedOrbitKey (x : XV0) : Finset (Fin 8 → GF4c) :=
  Finset.univ.image (fun i : Fin 144 =>
    v0CoordEquiv ((hOf144 i) • x).1)

/-- A computable raw-coefficient version of one scaled-symmetry image. It
avoids the canonical action's noncomputable wrapper while using exactly the
same normalization and coordinate matrix. -/
def normalizedActionCode (h : GF4cˣ × G4Paper) (x : XV0) : Fin 8 → GF4c :=
  v0Cert.C *ᵥ ((h.1 : GF4c) •
    norm4 (actG4Comp h.2 (v0OfX x : P4c GF4c)))

/-- The raw-coefficient action code is the canonical coordinate image. -/
lemma normalizedActionCode_eq (h : GF4cˣ × G4Paper) (x : XV0) :
    normalizedActionCode h x = v0CoordEquiv ((h • x).1) := by
  rfl

/-- The kernel-computable orbit key on raw coefficients. -/
def normalizedOrbitCodeKey (x : XV0) : Finset (Fin 8 → GF4c) :=
  Finset.univ.image (fun i : Fin 144 => normalizedActionCode (hOf144 i) x)

/-- The computable raw-coefficient key is the semantic normalized-orbit key. -/
lemma normalizedOrbitCodeKey_eq (x : XV0) :
    normalizedOrbitCodeKey x = normalizedOrbitKey x := by
  unfold normalizedOrbitCodeKey normalizedOrbitKey
  apply congrArg (fun f : Fin 144 → (Fin 8 → GF4c) => Finset.univ.image f)
  funext i
  exact normalizedActionCode_eq (hOf144 i) x

/-- Every enumerated symmetry image belongs to the orbit key. -/
lemma symmetry_mem_normalizedOrbitKey (x : XV0) (i : Fin 144) :
    v0CoordEquiv ((hOf144 i) • x).1 ∈ normalizedOrbitKey x := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- A vector's own coordinates belong to its orbit key. -/
lemma coord_mem_normalizedOrbitKey (x : XV0) :
    v0CoordEquiv x.1 ∈ normalizedOrbitKey x := by
  obtain ⟨i, hi⟩ := hOf144_bijective.2 (1 : GF4cˣ × G4Paper)
  have hmem := symmetry_mem_normalizedOrbitKey x i
  rw [hi, one_smul] at hmem
  exact hmem

/-- The orbit key is invariant under the full scaled-symmetry action. -/
lemma normalizedOrbitKey_smul (k : GF4cˣ × G4Paper) (x : XV0) :
    normalizedOrbitKey (k • x) = normalizedOrbitKey x := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i, _hi, hiz⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj⟩ := hOf144_bijective.2 (hOf144 i * k)
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, mul_smul]
    exact hiz
  · intro hz
    obtain ⟨i, _hi, hiz⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj⟩ := hOf144_bijective.2 (hOf144 i * k⁻¹)
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, mul_smul, inv_smul_smul]
    exact hiz

/-- Equality of normalized group orbits is exactly equality of their finite
computable keys. -/
theorem normalizedOrbitQuotient_eq_iff_key_eq (x y : XV0) :
    Quotient.mk (MulAction.orbitRel (GF4cˣ × G4Paper) XV0) x =
      Quotient.mk (MulAction.orbitRel (GF4cˣ × G4Paper) XV0) y ↔
    normalizedOrbitKey x = normalizedOrbitKey y := by
  constructor
  · intro hq
    have hab : x ∈ MulAction.orbit (GF4cˣ × G4Paper) y := Quotient.exact hq
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hab
    calc
      normalizedOrbitKey x = normalizedOrbitKey (k • y) := congrArg normalizedOrbitKey hk.symm
      _ = normalizedOrbitKey y := normalizedOrbitKey_smul k y
  · intro hkey
    apply Quotient.sound
    have hmem : v0CoordEquiv x.1 ∈ normalizedOrbitKey y := by
      rw [← hkey]
      exact coord_mem_normalizedOrbitKey x
    obtain ⟨i, _hi, hiy⟩ := Finset.mem_image.mp hmem
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨hOf144 i, ?_⟩
    apply Subtype.ext
    exact v0CoordEquiv.injective hiy

/-- Equality of corrected paper classes is also exactly equality of the
computable normalized-orbit keys. -/
theorem paperQuotient_eq_iff_key_eq (x y : XV0) :
    Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y) ↔
    normalizedOrbitKey x = normalizedOrbitKey y := by
  rw [← normalizedOrbitQuotient_eq_iff_key_eq]
  constructor
  · intro hp
    apply paperOrbitEquiv.injective
    apply Subtype.ext
    exact hp
  · intro hq
    have he := congrArg paperOrbitEquiv hq
    exact congrArg (fun p : PaperOrbits => p.1) he

/-- Quotient duplicate-freeness for underlying vectors is equivalent to
duplicate-freeness of their computable orbit keys. -/
theorem paperNodup_underlying_iff_keyNodup (reps : List XV0) :
    ((reps.map v0OfX).map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup ↔
      (reps.map normalizedOrbitKey).Nodup := by
  rw [List.map_map]
  change (reps.map (fun x => Quotient.mk (g4OrbitSetoidV0Paper GF4c)
    (v0OfX x))).Nodup ↔ (reps.map normalizedOrbitKey).Nodup
  constructor
  · intro h
    have hraw : reps.Nodup := List.Nodup.of_map _ h
    apply hraw.map_on
    intro x hx y hy hkey
    apply List.inj_on_of_nodup_map h hx hy
    exact (paperQuotient_eq_iff_key_eq x y).mpr hkey
  · intro h
    have hraw : reps.Nodup := List.Nodup.of_map _ h
    apply hraw.map_on
    intro x hx y hy hq
    apply List.inj_on_of_nodup_map h hx hy
    exact (paperQuotient_eq_iff_key_eq x y).mp hq

/-- Quotient duplicate-freeness is likewise decided by the computable
raw-coefficient orbit keys. -/
theorem paperNodup_underlying_iff_codeKeyNodup (reps : List XV0) :
    ((reps.map v0OfX).map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup ↔
      (reps.map normalizedOrbitCodeKey).Nodup := by
  have hmap : reps.map normalizedOrbitCodeKey = reps.map normalizedOrbitKey := by
    induction reps with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.map_cons, normalizedOrbitCodeKey_eq, ih]
  rw [paperNodup_underlying_iff_keyNodup, hmap]

/-- The exact negative count follows from 691 key-distinct normalized points
and a Boolean status function proved negative on exactly 230 of them. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_keyedOrbitStatus
    (reps : List XV0) (status : V0Space GF4c → Bool)
    (hkeys : (reps.map normalizedOrbitCodeKey).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ x ∈ reps, status (v0OfX x) = true ↔ NegativeV0 (v0OfX x))
    (hnegative : ((reps.map v0OfX).filter status).length = 230) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  apply v0NegOrbitCountPaper_galoisField_eq_230_of_orbitStatus
    (reps.map v0OfX) status
  · intro α hα
    obtain ⟨x, _hx, rfl⟩ := List.mem_map.mp hα
    exact nonLineV0_v0OfX x
  · exact (paperNodup_underlying_iff_codeKeyNodup reps).mpr hkeys
  · rw [List.length_map]
    exact hlength
  · intro α hα
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hα
    exact hstatus x hx
  · exact hnegative

/-- Corrected `thm:v0-f4` with quotient distinctness replaced by the fully
computable normalized-orbit key check. -/
theorem statement_v0_f4_fixed_of_keyedOrbitStatus
    (reps : List XV0) (status : V0Space GF4c → Bool)
    (hkeys : (reps.map normalizedOrbitCodeKey).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ x ∈ reps, status (v0OfX x) = true ↔ NegativeV0 (v0OfX x))
    (hnegative : ((reps.map v0OfX).filter status).length = 230) :
    Statement_v0_f4_fixed := by
  constructor
  · exact v0OrbitCountPaper_galoisField
  · exact v0NegOrbitCountPaper_galoisField_eq_230_of_keyedOrbitStatus
      reps status hkeys hlength hstatus hnegative

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0OfX
#print axioms Zpd.FZPDM2.V0F4.nonLineV0_v0OfX
#print axioms Zpd.FZPDM2.V0F4.normalizedOrbitKey
#print axioms Zpd.FZPDM2.V0F4.normalizedActionCode
#print axioms Zpd.FZPDM2.V0F4.normalizedActionCode_eq
#print axioms Zpd.FZPDM2.V0F4.normalizedOrbitCodeKey
#print axioms Zpd.FZPDM2.V0F4.normalizedOrbitCodeKey_eq
#print axioms Zpd.FZPDM2.V0F4.symmetry_mem_normalizedOrbitKey
#print axioms Zpd.FZPDM2.V0F4.coord_mem_normalizedOrbitKey
#print axioms Zpd.FZPDM2.V0F4.normalizedOrbitKey_smul
#print axioms Zpd.FZPDM2.V0F4.normalizedOrbitQuotient_eq_iff_key_eq
#print axioms Zpd.FZPDM2.V0F4.paperQuotient_eq_iff_key_eq
#print axioms Zpd.FZPDM2.V0F4.paperNodup_underlying_iff_keyNodup
#print axioms Zpd.FZPDM2.V0F4.paperNodup_underlying_iff_codeKeyNodup
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_keyedOrbitStatus
#print axioms Zpd.FZPDM2.V0F4.statement_v0_f4_fixed_of_keyedOrbitStatus
