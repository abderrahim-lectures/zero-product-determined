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

/-- Kernel check for fixed-space certificate 48. -/
lemma fixedCert48_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 48) (fixedCerts 48) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 49. -/
lemma fixedCert49_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 49) (fixedCerts 49) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 50. -/
lemma fixedCert50_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 50) (fixedCerts 50) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 51. -/
lemma fixedCert51_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 51) (fixedCerts 51) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 52. -/
lemma fixedCert52_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 52) (fixedCerts 52) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 53. -/
lemma fixedCert53_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 53) (fixedCerts 53) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 54. -/
lemma fixedCert54_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 54) (fixedCerts 54) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 55. -/
lemma fixedCert55_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 55) (fixedCerts 55) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 56. -/
lemma fixedCert56_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 56) (fixedCerts 56) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 57. -/
lemma fixedCert57_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 57) (fixedCerts 57) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 58. -/
lemma fixedCert58_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 58) (fixedCerts 58) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 59. -/
lemma fixedCert59_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 59) (fixedCerts 59) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
