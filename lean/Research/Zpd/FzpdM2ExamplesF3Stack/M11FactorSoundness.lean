import Research.Zpd.FzpdM2ExamplesF3Base

/-! Soundness of an arbitrary kernel-checked table of normalized row factors. -/
open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3

/-- If every normalized triple has a checked row factor, the sparse form
vanishes on every zero of the quartic.  This is the accepted normalization
argument with the RREF solver replaced by an arbitrary certified table. -/
lemma zeroPreserving_of_tableRowFactors {α : P4c F3} (ac : Fin 24 → Nat)
    (hac : ∀ j, (ac j : F3) = α j) (ts : Terms)
    (u : NormRep → NormRep → NormRep → Vec3)
    (hfactor : ∀ (i j k : NormRep) (r : Fin 4),
      rowComb (u i j k) (sliceVec ac (normOfV i) (normOfV j) (normOfV k)) r =
        ellTerms ts (normOfV i) (normOfV j) (normOfV k) r)
    (x : Fin 4 → M2 F3) (hx : eval4 α x = 0) : formOfTerms ts x = 0 := by
  obtain ⟨ia, ca, hca, ha⟩ := normRepOfMat_spec (x 0)
  obtain ⟨ib, cb, hcb, hb⟩ := normRepOfMat_spec (x 1)
  obtain ⟨ic, cc, hcc, hc⟩ := normRepOfMat_spec (x 2)
  have ha' : x 0 = ca • matOfVec (normOfV ia) := by
    rw [← matOfVec_vecOfMat (x 0)]
    exact matOfVec_eq_smul_norm ha
  have hb' : x 1 = cb • matOfVec (normOfV ib) := by
    rw [← matOfVec_vecOfMat (x 1)]
    exact matOfVec_eq_smul_norm hb
  have hc' : x 2 = cc • matOfVec (normOfV ic) := by
    rw [← matOfVec_vecOfMat (x 2)]
    exact matOfVec_eq_smul_norm hc
  let cs : Fin 4 → F3 := ![ca, cb, cc, 1]
  let y : Fin 4 → M2 F3 := Zpd.M2Deg4.tr4 (matOfVec (normOfV ia))
    (matOfVec (normOfV ib)) (matOfVec (normOfV ic)) (x 3)
  have hxy : (fun i => cs i • y i) = x := by
    funext i
    fin_cases i
    · exact ha'.symm
    · exact hb'.symm
    · exact hc'.symm
    · exact one_smul _ _
  have hscale : (ca * cb * cc) ≠ 0 := mul_ne_zero (mul_ne_zero hca hcb) hcc
  have hy : eval4 α y = 0 := by
    have hs := Zpd.FZPDM2.toML4 (F := F3) α |>.map_smul_univ cs y
    have hx' : Zpd.M2Deg4.evalP4 α x = 0 := hx
    rw [Zpd.FZPDM2.toML4_apply, Zpd.FZPDM2.toML4_apply, hxy, hx'] at hs
    simp only [RingHom.id_apply] at hs
    have hs0 : (∏ i, cs i) • Zpd.M2Deg4.evalP4 α y = 0 := hs.symm
    have hprod : (∏ i, cs i) = ca * cb * cc := by
      rw [Fin.prod_univ_four]
      change ca * cb * cc * 1 = ca * cb * cc
      exact mul_one _
    rw [hprod] at hs0
    exact (smul_eq_zero.mp hs0).resolve_left hscale
  have hy0 : formOfTerms ts y = 0 := by
    exact zero_of_rowFactor ac hac ts (normOfV ia) (normOfV ib) (normOfV ic) (x 3)
      (u ia ib ic) hy
      (hfactor ia ib ic)
  have hsφ := (formOfTerms ts).map_smul_univ cs y
  rw [hxy, hy0, smul_zero] at hsφ
  exact hsφ

end Zpd.FzpdM2.ExamplesF3
