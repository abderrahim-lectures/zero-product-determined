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

/-- Symmetry image 80 does not identify representatives 68 and 73. -/
lemma normalized_ne_80 :
    hOf96 80 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 81 does not identify representatives 68 and 73. -/
lemma normalized_ne_81 :
    hOf96 81 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 82 does not identify representatives 68 and 73. -/
lemma normalized_ne_82 :
    hOf96 82 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 83 does not identify representatives 68 and 73. -/
lemma normalized_ne_83 :
    hOf96 83 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 84 does not identify representatives 68 and 73. -/
lemma normalized_ne_84 :
    hOf96 84 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 85 does not identify representatives 68 and 73. -/
lemma normalized_ne_85 :
    hOf96 85 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 86 does not identify representatives 68 and 73. -/
lemma normalized_ne_86 :
    hOf96 86 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

/-- Symmetry image 87 does not identify representatives 68 and 73. -/
lemma normalized_ne_87 :
    hOf96 87 • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v073 v073_nonline :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
