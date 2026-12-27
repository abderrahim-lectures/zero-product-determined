import Research.Zpd.FzpdM2V0F3Fixed

/-!
# Kernel certificates for the V0 Burnside computation

This module checks twelve fixed-space matrices by kernel reduction.
-/

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F3

/-- Kernel check for fixed-space certificate 84. -/
lemma fixedCert84_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 84) (fixedCerts 84) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 85. -/
lemma fixedCert85_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 85) (fixedCerts 85) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 86. -/
lemma fixedCert86_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 86) (fixedCerts 86) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 87. -/
lemma fixedCert87_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 87) (fixedCerts 87) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 88. -/
lemma fixedCert88_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 88) (fixedCerts 88) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 89. -/
lemma fixedCert89_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 89) (fixedCerts 89) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 90. -/
lemma fixedCert90_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 90) (fixedCerts 90) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 91. -/
lemma fixedCert91_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 91) (fixedCerts 91) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 92. -/
lemma fixedCert92_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 92) (fixedCerts 92) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 93. -/
lemma fixedCert93_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 93) (fixedCerts 93) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 94. -/
lemma fixedCert94_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 94) (fixedCerts 94) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 95. -/
lemma fixedCert95_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 95) (fixedCerts 95) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
