/- LRAT proof of the S0 mask unsatisfiability certificate from s0min.cnf and s0min.lrat. -/
import Mathlib.Tactic.Sat.FromLRAT
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
lrat_proof s0min_unsat (include_str "s0min.cnf") (include_str "s0min.lrat")

namespace S0Mask

noncomputable def s0minCtx : Sat.Fmla := s0min_unsat.ctx_5

theorem s0minProof (v : Sat.Valuation) (h : v.satisfies_fmla s0minCtx) : False :=
  s0min_unsat.proof_6 v h

end S0Mask
