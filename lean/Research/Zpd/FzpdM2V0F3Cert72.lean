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

/-- Kernel check for fixed-space certificate 72. -/
lemma fixedCert72_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 72) (fixedCerts 72) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 73. -/
lemma fixedCert73_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 73) (fixedCerts 73) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 74. -/
lemma fixedCert74_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 74) (fixedCerts 74) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 75. -/
lemma fixedCert75_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 75) (fixedCerts 75) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 76. -/
lemma fixedCert76_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 76) (fixedCerts 76) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 77. -/
lemma fixedCert77_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 77) (fixedCerts 77) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 78. -/
lemma fixedCert78_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 78) (fixedCerts 78) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 79. -/
lemma fixedCert79_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 79) (fixedCerts 79) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 80. -/
lemma fixedCert80_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 80) (fixedCerts 80) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 81. -/
lemma fixedCert81_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 81) (fixedCerts 81) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 82. -/
lemma fixedCert82_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 82) (fixedCerts 82) = true := of_decide_eq_true rfl

/-- Kernel check for fixed-space certificate 83. -/
lemma fixedCert83_check_bool : Zpd.FzpdM2Certs.checkKernelCertBool 3
    (fixedMatrixV0 83) (fixedCerts 83) = true := of_decide_eq_true rfl

end Zpd.FZPDM2.V0F3
