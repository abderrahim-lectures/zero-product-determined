import Research.Zpd.AffineRankN11ExceptionsBridge
import Research.Zpd.AffineRankN11S2Finite

/-!
# Unconditional proof of `prop:no-s2`

This module combines the pure-Init fast exception certificates, their
matrix-model bridge proving `lem_exceptions`, and the seven slice
certificates proving `prop_no_s2_of_lem_exceptions`.
-/

namespace ZpdAffineRank
namespace N11

/-- Paper Proposition `prop:no-s2`, now proved unconditionally. -/
theorem prop_no_s2_proved : prop_no_s2 :=
  prop_no_s2_of_lem_exceptions lem_exceptions_proved

end N11
end ZpdAffineRank
