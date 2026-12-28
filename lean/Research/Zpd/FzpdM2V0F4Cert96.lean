import Research.Zpd.FzpdM2V0F4Fixed

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Kernel check for fixed-space certificate 96. -/
lemma fixedCert96_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 96) (fixedCerts 96) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 97. -/
lemma fixedCert97_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 97) (fixedCerts 97) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 98. -/
lemma fixedCert98_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 98) (fixedCerts 98) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 99. -/
lemma fixedCert99_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 99) (fixedCerts 99) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 100. -/
lemma fixedCert100_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 100) (fixedCerts 100) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 101. -/
lemma fixedCert101_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 101) (fixedCerts 101) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 102. -/
lemma fixedCert102_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 102) (fixedCerts 102) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 103. -/
lemma fixedCert103_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 103) (fixedCerts 103) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 104. -/
lemma fixedCert104_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 104) (fixedCerts 104) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 105. -/
lemma fixedCert105_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 105) (fixedCerts 105) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 106. -/
lemma fixedCert106_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 106) (fixedCerts 106) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 107. -/
lemma fixedCert107_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 107) (fixedCerts 107) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4
