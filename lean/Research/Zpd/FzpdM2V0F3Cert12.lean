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

/-- Kernel check for fixed-space certificate 12. -/
lemma fixedCert12_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 12) (fixedCerts 12) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 13. -/
lemma fixedCert13_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 13) (fixedCerts 13) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 14. -/
lemma fixedCert14_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 14) (fixedCerts 14) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 15. -/
lemma fixedCert15_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 15) (fixedCerts 15) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 16. -/
lemma fixedCert16_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 16) (fixedCerts 16) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 17. -/
lemma fixedCert17_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 17) (fixedCerts 17) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 18. -/
lemma fixedCert18_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 18) (fixedCerts 18) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 19. -/
lemma fixedCert19_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 19) (fixedCerts 19) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 20. -/
lemma fixedCert20_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 20) (fixedCerts 20) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 21. -/
lemma fixedCert21_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 21) (fixedCerts 21) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 22. -/
lemma fixedCert22_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 22) (fixedCerts 22) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 23. -/
lemma fixedCert23_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 23) (fixedCerts 23) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
