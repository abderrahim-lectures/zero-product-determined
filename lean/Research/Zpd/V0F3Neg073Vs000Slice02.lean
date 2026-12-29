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

/-- Symmetry image 16 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_16 :
    hOf96 16 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 17 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_17 :
    hOf96 17 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 18 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_18 :
    hOf96 18 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 19 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_19 :
    hOf96 19 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 20 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_20 :
    hOf96 20 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 21 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_21 :
    hOf96 21 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 22 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_22 :
    hOf96 22 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 23 does not identify representatives 000 and 73. -/
lemma normalized_ne_073_000_23 :
    hOf96 23 • normX Cert000.v000 v000_nonline_fast ≠ normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
