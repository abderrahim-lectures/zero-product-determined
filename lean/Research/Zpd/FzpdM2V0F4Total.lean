import Research.Zpd.FzpdM2V0F4Cert00
import Research.Zpd.FzpdM2V0F4Cert12
import Research.Zpd.FzpdM2V0F4Cert24
import Research.Zpd.FzpdM2V0F4Cert36
import Research.Zpd.FzpdM2V0F4Cert48
import Research.Zpd.FzpdM2V0F4Cert60
import Research.Zpd.FzpdM2V0F4Cert72
import Research.Zpd.FzpdM2V0F4Cert84
import Research.Zpd.FzpdM2V0F4Cert96
import Research.Zpd.FzpdM2V0F4Cert108
import Research.Zpd.FzpdM2V0F4Cert120
import Research.Zpd.FzpdM2V0F4Cert132
import Research.Zpd.FzpdF4Arithmetic

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

noncomputable section

/-- All 144 Boolean checks yield the corresponding matrix certificate. -/
lemma fixedCerts_check (i : Fin 144) :
    (fixedCerts i).Check 23 8 (fixedDims i) (fixedMatrixV0 i) := by
  fin_cases i
  · exact checkKernelCertBoolGF4_spec fixedCert0_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert1_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert2_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert3_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert4_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert5_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert6_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert7_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert8_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert9_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert10_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert11_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert12_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert13_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert14_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert15_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert16_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert17_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert18_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert19_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert20_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert21_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert22_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert23_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert24_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert25_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert26_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert27_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert28_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert29_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert30_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert31_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert32_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert33_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert34_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert35_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert36_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert37_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert38_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert39_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert40_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert41_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert42_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert43_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert44_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert45_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert46_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert47_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert48_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert49_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert50_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert51_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert52_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert53_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert54_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert55_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert56_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert57_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert58_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert59_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert60_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert61_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert62_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert63_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert64_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert65_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert66_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert67_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert68_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert69_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert70_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert71_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert72_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert73_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert74_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert75_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert76_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert77_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert78_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert79_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert80_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert81_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert82_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert83_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert84_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert85_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert86_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert87_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert88_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert89_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert90_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert91_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert92_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert93_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert94_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert95_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert96_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert97_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert98_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert99_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert100_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert101_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert102_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert103_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert104_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert105_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert106_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert107_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert108_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert109_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert110_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert111_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert112_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert113_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert114_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert115_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert116_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert117_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert118_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert119_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert120_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert121_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert122_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert123_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert124_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert125_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert126_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert127_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert128_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert129_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert130_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert131_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert132_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert133_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert134_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert135_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert136_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert137_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert138_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert139_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert140_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert141_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert142_check_bool
  · exact checkKernelCertBoolGF4_spec fixedCert143_check_bool

/-- The number of fixed nonzero normalized `V₀` vectors at one index. -/
lemma fixedV0Card (i : Fin 144) :
    Fintype.card (MulAction.fixedBy XV0 (hOf144 i)) = 4 ^ fixedDims i - 1 :=
  fixedV0Card_of_check (fixedCerts_check i)

/-- The fixed-kernel dimensions sum to `99504 = 144 * 691`. -/
lemma fixedDims_sum : ∑ i : Fin 144, (4 ^ fixedDims i - 1) = 99504 := by
  with_unfolding_all rfl

/-- Evaluate the Burnside fixed-point sum over all 144 scaled symmetries. -/
lemma fixedSum_V0 :
    ∑ h : GF4cˣ × G4Paper, Fintype.card (MulAction.fixedBy XV0 h) = 99504 := by
  rw [← Equiv.sum_comp h144Equiv
    (fun h : GF4cˣ × G4Paper => Fintype.card (MulAction.fixedBy XV0 h))]
  change (∑ i : Fin 144, Fintype.card (MulAction.fixedBy XV0 (hOf144 i))) = 99504
  calc
    (∑ i : Fin 144, Fintype.card (MulAction.fixedBy XV0 (hOf144 i))) =
        ∑ i : Fin 144, (4 ^ fixedDims i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact fixedV0Card i
    _ = 99504 := fixedDims_sum

/-- Burnside's formula gives 691 corrected projective `G₄`-orbits in `V₀/Fs₄`. -/
lemma v0OrbitCountPaper_gf4c : v0OrbitCountPaper GF4c = 691 := by
  have h := paperOrbitCount_mul_card_group
  have hg4 : Fintype.card G4Paper = 48 := of_decide_eq_true rfl
  have hc : Fintype.card (GF4cˣ × G4Paper) = 144 := by
    rw [Fintype.card_prod, Fintype.card_units, GF4c.card, hg4]
  rw [fixedSum_V0, hc] at h
  exact Nat.mul_right_cancel (of_decide_eq_true rfl : 0 < 144) h

/-- The first conjunct of corrected `thm:v0-f4`, transported to the paper's
`GaloisField 2 2`. The negative-orbit conjunct is not asserted here. -/
theorem v0OrbitCountPaper_galoisField :
    v0OrbitCountPaper (GaloisField 2 2) = 691 := by
  rw [← Zpd.FzpdM2.F4Arithmetic.F4.v0OrbitCountPaper_eq_of_ringEquiv
    GF4c.ringEquivGaloisField]
  exact v0OrbitCountPaper_gf4c

end

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.fixedSum_V0
#print axioms Zpd.FZPDM2.V0F4.v0OrbitCountPaper_gf4c
#print axioms Zpd.FZPDM2.V0F4.v0OrbitCountPaper_galoisField
