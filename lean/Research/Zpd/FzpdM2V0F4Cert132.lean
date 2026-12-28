import Research.Zpd.FzpdM2V0F4Fixed

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- Kernel check for fixed-space certificate 132. -/
lemma fixedCert132_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 132) (fixedCerts 132) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 133. -/
lemma fixedCert133_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 133) (fixedCerts 133) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 134. -/
lemma fixedCert134_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 134) (fixedCerts 134) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 135. -/
lemma fixedCert135_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 135) (fixedCerts 135) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 136. -/
lemma fixedCert136_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 136) (fixedCerts 136) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 137. -/
lemma fixedCert137_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 137) (fixedCerts 137) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 138. -/
lemma fixedCert138_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 138) (fixedCerts 138) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 139. -/
lemma fixedCert139_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 139) (fixedCerts 139) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 140. -/
lemma fixedCert140_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 140) (fixedCerts 140) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 141. -/
lemma fixedCert141_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 141) (fixedCerts 141) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 142. -/
lemma fixedCert142_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 142) (fixedCerts 142) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 143. -/
lemma fixedCert143_check_bool : checkKernelCertBoolGF4
    (fixedMatrixV0 143) (fixedCerts 143) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4
