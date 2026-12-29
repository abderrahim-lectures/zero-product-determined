import Research.Zpd.V0F3Neg073NormBase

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

/-- Symmetry image 56 does not identify representatives 68 and 73. -/
lemma normalized_ne_56 :
    hOf96 56 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 57 does not identify representatives 68 and 73. -/
lemma normalized_ne_57 :
    hOf96 57 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 58 does not identify representatives 68 and 73. -/
lemma normalized_ne_58 :
    hOf96 58 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 59 does not identify representatives 68 and 73. -/
lemma normalized_ne_59 :
    hOf96 59 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 60 does not identify representatives 68 and 73. -/
lemma normalized_ne_60 :
    hOf96 60 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 61 does not identify representatives 68 and 73. -/
lemma normalized_ne_61 :
    hOf96 61 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 62 does not identify representatives 68 and 73. -/
lemma normalized_ne_62 :
    hOf96 62 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 63 does not identify representatives 68 and 73. -/
lemma normalized_ne_63 :
    hOf96 63 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
