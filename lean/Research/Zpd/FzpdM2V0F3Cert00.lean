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

/-- Kernel check for fixed-space certificate 0. -/
lemma fixedCert0_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 0) (fixedCerts 0) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 1. -/
lemma fixedCert1_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 1) (fixedCerts 1) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 2. -/
lemma fixedCert2_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 2) (fixedCerts 2) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 3. -/
lemma fixedCert3_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 3) (fixedCerts 3) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 4. -/
lemma fixedCert4_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 4) (fixedCerts 4) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 5. -/
lemma fixedCert5_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 5) (fixedCerts 5) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 6. -/
lemma fixedCert6_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 6) (fixedCerts 6) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 7. -/
lemma fixedCert7_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 7) (fixedCerts 7) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 8. -/
lemma fixedCert8_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 8) (fixedCerts 8) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 9. -/
lemma fixedCert9_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 9) (fixedCerts 9) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 10. -/
lemma fixedCert10_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 10) (fixedCerts 10) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 11. -/
lemma fixedCert11_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 11) (fixedCerts 11) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
