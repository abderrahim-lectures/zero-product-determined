import Research.Zpd.V0F4MinAssembled
import Research.Zpd.V0F4ActionAssembled
import Research.Zpd.V0F4ColumnAssembled

/-!
# The concrete 691-point `V₀/F₄` corrected-orbit transversal

The nonzero normalized representatives are reconstructed from the checked
coordinate list.  Distinct raw minima prove corrected quotient `Nodup`; the
canonical key equivalence then gives `normalizedOrbitCodeKey` `Nodup`.  The
proved total of 691 turns this into full orbit coverage.  Semantic
positivity/negativity and the 230 filter length are deliberately not asserted.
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

/-- Every candidate coordinate vector is nonzero. -/
theorem v0f4RepCoords_nonzero (z : Fin 8 → GF4c) (hz : z ∈ v0f4RepCoords) :
    z ≠ 0 := by
  have hall : v0f4RepCoords.all (fun z => decide (z ≠ 0)) = true := by
    exact of_decide_eq_true rfl
  have hz' := List.all_eq_true.mp hall z hz
  exact of_decide_eq_true hz' 

/-- The 691 nonzero normalized representatives, with no `Option` decoder. -/
noncomputable def v0f4Reps : List XV0 :=
  v0f4RepCoords.attach.map (fun z => xOfCoord z.1 (v0f4RepCoords_nonzero z.1 z.2))

/-- Reconstruction reads back the original coordinate list. -/
theorem v0f4Reps_coords :
    v0f4Reps.map (fun x => v0CoordEquiv x.1) = v0f4RepCoords := by
  unfold v0f4Reps
  rw [List.map_map]
  apply Eq.trans (b := v0f4RepCoords.attach.map Subtype.val)
  · apply List.map_congr_left
    intro z _hz
    exact coord_xOfCoord z.1 _
  · exact List.attach_map_subtype_val v0f4RepCoords

/-- There are exactly 691 normalized representatives. -/
theorem v0f4Reps_length : v0f4Reps.length = 691 := by
  rw [v0f4Reps, List.length_map, List.length_attach, v0f4RepCoords_length]

/-- The semantic raw-minimum list of the reconstructed representatives is the
checked global minimum list. -/
theorem v0f4Reps_rawMin :
    (v0f4Reps.map (fun x => dataOrbitRawMin (v0CoordEquiv x.1))) = minCodesTop := by
  calc
    (v0f4Reps.map (fun x => dataOrbitRawMin (v0CoordEquiv x.1))) =
        (v0f4Reps.map (fun x => v0CoordEquiv x.1)).map dataOrbitRawMin := by
      rw [List.map_map, Function.comp_def]
    _ = v0f4RepCoords.map dataOrbitRawMin := by rw [v0f4Reps_coords]
    _ = v0f4RepCoords.map packedFastOrbitRawMin := by
      apply List.map_congr_left
      intro z _hz
      exact (packedFastOrbitRawMin_eq_dataOrbitRawMin z).symm
    _ = minCodesTop := v0f4RepCoords_map_fastRawMin

/-- The 691 corrected paper quotient classes are duplicate-free. -/
theorem v0f4Reps_quotient_nodup :
    ((v0f4Reps.map v0OfX).map
      (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup := by
  apply paperNodup_underlying_of_rawMin_nodup v0f4Reps
  rw [v0f4Reps_rawMin]
  exact minCodesTop_nodup

/-- The computable normalized-orbit keys are duplicate-free as well. -/
theorem v0f4Reps_codeKey_nodup :
    (v0f4Reps.map normalizedOrbitCodeKey).Nodup := by
  exact (paperNodup_underlying_iff_codeKeyNodup v0f4Reps).mp
    v0f4Reps_quotient_nodup

/-- The 691 representatives cover every non-line corrected projective orbit. -/
theorem cover_v0f4Reps :
    ∀ y : Quotient (g4OrbitSetoidV0Paper GF4c),
      (∃ α : V0Space GF4c,
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y ∧ NonLineV0 α) →
      ∃ α ∈ v0f4Reps.map v0OfX,
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y := by
  apply cover_paperOrbits_of_nodup_of_length_691 (v0f4Reps.map v0OfX)
  · intro α hα
    obtain ⟨x, _hx, rfl⟩ := List.mem_map.mp hα
    exact nonLineV0_v0OfX x
  · exact v0f4Reps_quotient_nodup
  · rw [List.length_map, v0f4Reps_length]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4RepCoords_nonzero
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps_coords
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps_length
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps_rawMin
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps_quotient_nodup
#print axioms Zpd.FZPDM2.V0F4.v0f4Reps_codeKey_nodup
#print axioms Zpd.FZPDM2.V0F4.cover_v0f4Reps
