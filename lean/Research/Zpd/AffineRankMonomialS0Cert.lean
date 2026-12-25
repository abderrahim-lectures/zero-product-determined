import Research.Zpd.AffineRankMonomialS0Groups

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

/-- Semantic validity certificate for one `S`-certificate. -/
structure ValidCert (c : SCert) : Prop where
  lamLen : c.lam.length = 5
  wsEq : c.ws = c.lam.map (fun i => WperpList.getD i [])
  lamLt : ∀ i ∈ c.lam, i < 155
  dmLen : c.dmask.length = c.deps.length
  depZero : ∀ j < c.deps.length,
    xorLinear (c.deps.getD j 0) c.ws.flatten = 0
  dmEq : ∀ j < c.deps.length,
    c.dmask.getD j [] = splitXor (c.deps.getD j 0) c.ws
  rankLen : c.rankCombos.length = 20
  rankEq : ∀ i < 20,
    xorLinear (c.rankCombos.getD i 0) c.ws.flatten = 1 <<< i

/-- Executable checker for `ValidCert`. -/
def checkCertB (c : SCert) : Bool :=
  (c.lam.length == 5) &&
  (c.ws == c.lam.map (fun i => WperpList.getD i [])) &&
  c.lam.all (fun i => i < 155) &&
  (c.dmask.length == c.deps.length) &&
  (List.range c.deps.length).all (fun j =>
    (xorLinear (c.deps.getD j 0) c.ws.flatten == 0) &&
    (c.dmask.getD j [] == splitXor (c.deps.getD j 0) c.ws)) &&
  (c.rankCombos.length == 20) &&
  (List.range 20).all (fun i =>
    (xorLinear (c.rankCombos.getD i 0) c.ws.flatten == (1 <<< i)))

lemma checkCertB_sound {c : SCert} (h : checkCertB c = true) : ValidCert c := by
  unfold checkCertB at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlamLen, hwsEq⟩, hlamLt⟩, hdmLen⟩, hdeps⟩, hrankLen⟩, hrank⟩
  have hlamLt' : ∀ i ∈ c.lam, i < 155 := by
    intro i hi
    simpa using hlamLt i hi
  refine ⟨hlamLen, hwsEq, hlamLt', hdmLen, ?_, ?_, hrankLen, ?_⟩
  · intro j hj
    exact (hdeps j hj).1
  · intro j hj
    exact (hdeps j hj).2
  · intro i hi
    exact hrank i hi

end S0Finite
end Monomial
end ZpdAffineRank
