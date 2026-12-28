import Research.Zpd.FzpdM2V0F4Fixed

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Kernel check for fixed-space certificate 108. -/
lemma fixedCert108_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 108) (fixedCerts 108) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 109. -/
lemma fixedCert109_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 109) (fixedCerts 109) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 110. -/
lemma fixedCert110_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 110) (fixedCerts 110) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 111. -/
lemma fixedCert111_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 111) (fixedCerts 111) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 112. -/
lemma fixedCert112_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 112) (fixedCerts 112) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 113. -/
lemma fixedCert113_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 113) (fixedCerts 113) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 114. -/
lemma fixedCert114_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 114) (fixedCerts 114) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 115. -/
lemma fixedCert115_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 115) (fixedCerts 115) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 116. -/
lemma fixedCert116_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 116) (fixedCerts 116) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 117. -/
lemma fixedCert117_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 117) (fixedCerts 117) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 118. -/
lemma fixedCert118_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 118) (fixedCerts 118) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 119. -/
lemma fixedCert119_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 119) (fixedCerts 119) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4
