import Research.Zpd.AffineRankN11MaskCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace MaskN11

/-- A binary search tree of clause masks with explicit split points. -/
inductive MTree where
  | leaf : Nat → MTree
  | node : Nat → MTree → MTree → MTree

/-- Look up a clause id in the mask tree. -/
def MTree.get : MTree → Nat → Nat
  | MTree.leaf v, _ => v
  | MTree.node mid l r, id =>
      if Nat.blt id mid then MTree.get l id else MTree.get r id

/-- Helper constructors for meta-generated lists. -/
def dhintNil : List DHint := []
def dhintCons (h : DHint) (l : List DHint) : List DHint := h :: l
def dstepNil : List DStep := []
def dstepCons (s : DStep) (l : List DStep) : List DStep := s :: l

end MaskN11
