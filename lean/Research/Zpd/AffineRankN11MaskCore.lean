/-!
# Mask-based RUP step checker core for `zpd-affine-rank-n11`

Small pure-`Init` types and functions for the mask-based reverse unit
propagation checker: `Hint`, `Step`, the bit masks `litBit` and `negBit`,
the hint loop `rupLoop`, and the step checker `rupCheck`.  The soundness
proofs live in `AffineRankN11MaskSound.lean`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace MaskN11
structure Hint where
  mask : Nat
  tag : Nat
structure Step where
  target : Nat
  hints : List Hint
def litBit (code : Nat) : Nat := (1 : Nat) <<< code
def negBit (code : Nat) : Nat := litBit (code ^^^ 1)
def rupLoop (A : Nat) : List Hint → Bool
  | [] => false
  | h :: hs =>
      if Nat.beq h.tag 0 then Nat.beq (h.mask &&& A) h.mask
      else
        let code := h.tag - 1
        if Nat.beq (h.mask ^^^ (h.mask &&& A)) (litBit code) then
          rupLoop (A ||| negBit code) hs
        else false
def rupCheck (target : Nat) (hs : List Hint) : Bool := rupLoop target hs
def hintNil : List Hint := []
def hintCons (h : Hint) (l : List Hint) : List Hint := h :: l
end MaskN11
