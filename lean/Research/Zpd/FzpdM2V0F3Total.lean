import Research.Zpd.FzpdM2V0F3Cert00
import Research.Zpd.FzpdM2V0F3Cert12
import Research.Zpd.FzpdM2V0F3Cert24
import Research.Zpd.FzpdM2V0F3Cert36
import Research.Zpd.FzpdM2V0F3Cert48
import Research.Zpd.FzpdM2V0F3Cert60
import Research.Zpd.FzpdM2V0F3Cert72
import Research.Zpd.FzpdM2V0F3Cert84

/-!
# The V0 orbit count over F3

This module sums the fixed-space counts and proves `v0OrbitCountPaper_zmod3`.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F3

noncomputable section

/-- All 96 Boolean checks yield the matrix equations for their corresponding symmetry. -/
lemma fixedCerts_check (i : Fin 96) :
    (fixedCerts i).Check 23 8 (fixedDims i) (fixedMatrixV0 i) := by
  fin_cases i
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert0_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert1_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert2_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert3_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert4_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert5_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert6_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert7_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert8_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert9_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert10_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert11_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert12_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert13_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert14_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert15_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert16_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert17_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert18_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert19_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert20_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert21_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert22_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert23_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert24_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert25_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert26_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert27_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert28_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert29_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert30_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert31_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert32_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert33_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert34_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert35_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert36_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert37_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert38_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert39_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert40_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert41_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert42_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert43_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert44_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert45_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert46_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert47_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert48_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert49_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert50_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert51_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert52_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert53_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert54_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert55_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert56_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert57_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert58_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert59_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert60_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert61_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert62_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert63_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert64_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert65_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert66_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert67_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert68_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert69_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert70_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert71_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert72_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert73_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert74_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert75_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert76_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert77_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert78_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert79_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert80_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert81_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert82_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert83_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert84_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert85_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert86_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert87_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert88_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert89_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert90_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert91_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert92_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert93_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert94_check_bool
  · exact Zpd.FzpdM2Certs.checkKernelCertBool_spec fixedCert95_check_bool

/-- The number of fixed nonzero scalar-blind vectors at one enumeration index. -/
lemma fixedV0Card (i : Fin 96) :
    Fintype.card (MulAction.fixedBy XV0 (hOf96 i)) = 3 ^ fixedDims i - 1 :=
  fixedV0Card_of_check (fixedCerts_check i)

/-- The fixed-kernel dimensions sum to the expected Burnside total. -/
lemma fixedDims_sum : ∑ i : Fin 96, (3 ^ fixedDims i - 1) = 12384 := by
  with_unfolding_all rfl

/-- Evaluate the Burnside fixed-point sum over all 96 scaled symmetries. -/
lemma fixedSum_V0 :
    ∑ h : (ZMod 3)ˣ × G4Paper, Fintype.card (MulAction.fixedBy XV0 h) = 12384 := by
  rw [← Equiv.sum_comp h96Equiv
    (fun h : (ZMod 3)ˣ × G4Paper => Fintype.card (MulAction.fixedBy XV0 h))]
  change (∑ i : Fin 96, Fintype.card (MulAction.fixedBy XV0 (hOf96 i))) = 12384
  calc
    (∑ i : Fin 96, Fintype.card (MulAction.fixedBy XV0 (hOf96 i))) =
        ∑ i : Fin 96, (3 ^ fixedDims i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact fixedV0Card i
    _ = 12384 := fixedDims_sum

/-- Burnside's formula gives 129 corrected projective `G₄`-orbits in `V₀/Fs₄`. -/
lemma v0OrbitCountPaper_zmod3 : v0OrbitCountPaper (ZMod 3) = 129 := by
  have h := paperOrbitCount_mul_card_group
  have hc : Fintype.card ((ZMod 3)ˣ × G4Paper) = 96 := by
    norm_num [Fintype.card_prod, Fintype.card_units, G4Paper, C2,
      Fintype.card_perm, Fintype.card_fin]
  rw [fixedSum_V0, hc] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 96) h

end

end Zpd.FZPDM2.V0F3
