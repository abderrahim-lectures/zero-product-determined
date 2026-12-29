import Research.Zpd.V0F3Neg073CountSliced
import Research.Zpd.V0F3Neg023Count3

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

/-- A small non-line proof for representative 0. -/
lemma v000_nonline_fast : (Cert000.v000 : P4c F3) ∉ Submodule.span F3 {s4Coeff F3} :=
  OrbitCert.nonline_of_norm4_ne_zero (of_decide_eq_true rfl)

/-- A small non-line proof for representative 23. -/
lemma v023_nonline_fast : (Cert023.v023 : P4c F3) ∉ Submodule.span F3 {s4Coeff F3} :=
  OrbitCert.nonline_of_norm4_ne_zero (of_decide_eq_true rfl)

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
