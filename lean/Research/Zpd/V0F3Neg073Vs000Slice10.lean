import Research.Zpd.V0F3Neg073PairBase

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- Symmetry image 80 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_80 :
    hOf96 80 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 81 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_81 :
    hOf96 81 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 82 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_82 :
    hOf96 82 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 83 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_83 :
    hOf96 83 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 84 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_84 :
    hOf96 84 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 85 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_85 :
    hOf96 85 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 86 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_86 :
    hOf96 86 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 87 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_87 :
    hOf96 87 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
