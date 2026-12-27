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

/-- Kernel check for fixed-space certificate 36. -/
lemma fixedCert36_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 36) (fixedCerts 36) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 37. -/
lemma fixedCert37_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 37) (fixedCerts 37) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 38. -/
lemma fixedCert38_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 38) (fixedCerts 38) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 39. -/
lemma fixedCert39_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 39) (fixedCerts 39) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 40. -/
lemma fixedCert40_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 40) (fixedCerts 40) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 41. -/
lemma fixedCert41_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 41) (fixedCerts 41) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 42. -/
lemma fixedCert42_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 42) (fixedCerts 42) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 43. -/
lemma fixedCert43_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 43) (fixedCerts 43) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 44. -/
lemma fixedCert44_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 44) (fixedCerts 44) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 45. -/
lemma fixedCert45_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 45) (fixedCerts 45) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 46. -/
lemma fixedCert46_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 46) (fixedCerts 46) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 47. -/
lemma fixedCert47_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 47) (fixedCerts 47) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
