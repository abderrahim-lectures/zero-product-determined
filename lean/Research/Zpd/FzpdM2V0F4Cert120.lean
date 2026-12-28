import Research.Zpd.FzpdM2V0F4Fixed

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Kernel check for fixed-space certificate 120. -/
lemma fixedCert120_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 120) (fixedCerts 120) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 121. -/
lemma fixedCert121_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 121) (fixedCerts 121) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 122. -/
lemma fixedCert122_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 122) (fixedCerts 122) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 123. -/
lemma fixedCert123_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 123) (fixedCerts 123) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 124. -/
lemma fixedCert124_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 124) (fixedCerts 124) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 125. -/
lemma fixedCert125_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 125) (fixedCerts 125) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 126. -/
lemma fixedCert126_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 126) (fixedCerts 126) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 127. -/
lemma fixedCert127_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 127) (fixedCerts 127) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 128. -/
lemma fixedCert128_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 128) (fixedCerts 128) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 129. -/
lemma fixedCert129_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 129) (fixedCerts 129) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 130. -/
lemma fixedCert130_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 130) (fixedCerts 130) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 131. -/
lemma fixedCert131_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 131) (fixedCerts 131) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4
