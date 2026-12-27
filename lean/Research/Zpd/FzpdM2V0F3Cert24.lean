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

/-- Kernel check for fixed-space certificate 24. -/
lemma fixedCert24_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 24) (fixedCerts 24) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 25. -/
lemma fixedCert25_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 25) (fixedCerts 25) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 26. -/
lemma fixedCert26_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 26) (fixedCerts 26) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 27. -/
lemma fixedCert27_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 27) (fixedCerts 27) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 28. -/
lemma fixedCert28_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 28) (fixedCerts 28) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 29. -/
lemma fixedCert29_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 29) (fixedCerts 29) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 30. -/
lemma fixedCert30_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 30) (fixedCerts 30) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 31. -/
lemma fixedCert31_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 31) (fixedCerts 31) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 32. -/
lemma fixedCert32_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 32) (fixedCerts 32) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 33. -/
lemma fixedCert33_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 33) (fixedCerts 33) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 34. -/
lemma fixedCert34_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 34) (fixedCerts 34) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 35. -/
lemma fixedCert35_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 35) (fixedCerts 35) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
