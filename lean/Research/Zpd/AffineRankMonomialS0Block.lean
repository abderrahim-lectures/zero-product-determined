import Research.Zpd.AffineRankMonomialS0Bits
import Research.Zpd.AffineRankMonomialS0Data

/-! # Bit-sliced evaluation of the universal `s`-certificates -/

set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

open S0Bits

def FULL16 : Nat := fullMask 16
def coordMasks16 : List Nat := coordMasks 16

/-- Parity of the four high bits of `u` paired with `hb`. -/
def hiParity (hb u : Nat) : Bool :=
  let hi := (u >>> 16) &&& hb
  xor (hi.testBit 0) (xor (hi.testBit 1) (xor (hi.testBit 2) (hi.testBit 3)))

/-- Truth table over `y < 2^16` of `dot(u, hb*2^16 + y)` modulo 2. -/
def parityBlock (hb u : Nat) : Nat :=
  let low := xorIndexed u 0 coordMasks16
  if hiParity hb u then FULL16 ^^^ low else low

/-- Truth table of `P(s,Λ)` for a fixed `Λ` (represented by its `Wperp` list). -/
def killsMask (hb : Nat) (W : List Nat) : Nat :=
  W.foldl (fun acc u => acc &&& (FULL16 ^^^ parityBlock hb u)) FULL16

/-- `AND` of the tables selected by the bits of `br`. -/
def andBr : Nat → List Nat → Nat
  | _, [] => FULL16
  | br, t::ts =>
      (if br.testBit 0 then t else FULL16) &&& andBr (br >>> 1) ts

/-- `XOR` of the tables selected by the bits of `br`. -/
def xorBr : Nat → List Nat → Nat
  | _, [] => 0
  | br, t::ts =>
      (if br.testBit 0 then t else 0) ^^^ xorBr (br >>> 1) ts

/-- Branch failures: consistent branch whose `ks` pattern is not forbidden. -/
def badBranch (br : Nat) (ks : List Nat) (rows : List (List Nat)) : Nat :=
  let consistent := rows.foldl (fun acc row => acc &&& (FULL16 ^^^ xorBr br row)) FULL16
  let forbidden := (andBr br ks) ||| (andBr (br ^^^ 31) ks)
  consistent &&& (FULL16 ^^^ forbidden)

def badLoop (ks : List Nat) (rows : List (List Nat)) : Nat → Nat → Nat
  | 0, acc => acc
  | br+1, acc => badLoop ks rows br (acc ||| badBranch br ks rows)

/-- Truth table of `GoodS` for one certificate on the block `hb`. -/
def validMaskCert (hb : Nat) (c : SCert) : Nat :=
  let ks := c.ws.map (fun W => killsMask hb W)
  let rows := c.dmask.map (fun row => row.map (parityBlock hb))
  FULL16 ^^^ badLoop ks rows 32 0

/-- Union of the good-set tables of all certificates on the block `hb`. -/
def validBlock (hb : Nat) : Nat :=
  certList.foldl (fun acc c => acc ||| validMaskCert hb c) 0

theorem validBlock_zero : validBlock 0 = FULL16 := by rfl

end S0Finite
end Monomial
end ZpdAffineRank
