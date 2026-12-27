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

/-- Kernel check for fixed-space certificate 60. -/
lemma fixedCert60_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 60) (fixedCerts 60) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 61. -/
lemma fixedCert61_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 61) (fixedCerts 61) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 62. -/
lemma fixedCert62_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 62) (fixedCerts 62) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 63. -/
lemma fixedCert63_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 63) (fixedCerts 63) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 64. -/
lemma fixedCert64_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 64) (fixedCerts 64) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 65. -/
lemma fixedCert65_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 65) (fixedCerts 65) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 66. -/
lemma fixedCert66_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 66) (fixedCerts 66) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 67. -/
lemma fixedCert67_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 67) (fixedCerts 67) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 68. -/
lemma fixedCert68_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 68) (fixedCerts 68) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 69. -/
lemma fixedCert69_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 69) (fixedCerts 69) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 70. -/
lemma fixedCert70_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 70) (fixedCerts 70) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 71. -/
lemma fixedCert71_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 71) (fixedCerts 71) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
