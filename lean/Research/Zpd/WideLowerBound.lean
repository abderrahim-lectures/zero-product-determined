import Research.Zpd.WideFinal

/-! A sharp lower bound from the verified negative representative list. -/

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.F2NegCert

namespace Zpd.FZPDM2.F2NegCert

open Zpd.FzpdM2.F2TraceZero
open Zpd.FzpdM2.ExactCountCertificate

/-- The 467 certified, pairwise orbit-distinct recorded representatives give
an unconditional lower bound for the binary negative-orbit census.  This does
not assert the still-open reverse inequality or orbit coverage. -/
theorem fourHundredSixtySeven_le_g4NegOrbitCountPaper :
    467 ≤ g4NegOrbitCountPaper (ZMod 2) := by
  classical
  let f : {m // m ∈ negativeMasks} →
      {x : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
        ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = x ∧
          ¬ IsFZPD4 α} := fun a =>
    ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff a.1),
      ⟨maskCoeff a.1, rfl, negativeMasks_negative_verified a.1 a.2⟩⟩
  let l := negativeMasks.attach.map f
  have hval : l.map Subtype.val = negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m)) := by
    simp only [l, List.map_map, Function.comp_def, f]
    conv_rhs => rw [← List.attach_map_subtype_val negativeMasks]
    rw [List.map_map]
    rfl
  have hl_nodup : l.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [hval]
    exact negativeMasks_quotient_nodup
  have hle : l.length ≤ g4NegOrbitCountPaper (ZMod 2) :=
    length_le_g4NegOrbitCountPaper_of_nodup l hl_nodup
  have hlen : l.length = 467 := by
    calc
      l.length = negativeMasks.length := by
        simp only [l, List.length_map, List.length_attach]
      _ = 467 := negativeMasks_length
  rw [hlen] at hle
  exact hle

#print axioms fourHundredSixtySeven_le_g4NegOrbitCountPaper

end Zpd.FZPDM2.F2NegCert
