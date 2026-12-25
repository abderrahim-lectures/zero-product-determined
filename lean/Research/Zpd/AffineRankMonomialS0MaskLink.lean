import Research.Zpd.AffineRankMonomialS0MaskCore
import Research.Zpd.AffineRankMonomialS0MaskLRAT

/-!
# Definitional equality of the S0 mask CNF and the LRAT formula

We prove `s0minCtx = genFmla` by reflecting Boolean equality of lists of
`Sat.Literal` into a kernel-evaluated `Bool` test, avoiding a direct
definitional unfolding of the large clause list.
-/

open Sat

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace S0Mask

def zlitOfIntLink (x : Int) : Sat.Literal := Sat.Literal.ofInt x

def zclauseLink (c : List Int) : Sat.Clause := c.map zlitOfIntLink

def genFmlaLink : Sat.Fmla := S0MaskGen.genClauses.map zclauseLink

def litEqLink (a b : Sat.Literal) : Bool :=
  match a, b with
  | .pos i, .pos j => i == j
  | .neg i, .neg j => i == j
  | _, _ => false

def clauseEqLink : List Sat.Literal → List Sat.Literal → Bool
  | [], [] => true
  | x :: xs, y :: ys => litEqLink x y && clauseEqLink xs ys
  | _, _ => false

def fmlaEqLink : List Sat.Clause → List Sat.Clause → Bool
  | [], [] => true
  | x :: xs, y :: ys => clauseEqLink x y && fmlaEqLink xs ys
  | _, _ => false

lemma litEqLink_iff (a b : Sat.Literal) : litEqLink a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [litEqLink, beq_iff_eq]

lemma clauseEqLink_iff (a b : List Sat.Literal) :
    clauseEqLink a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [clauseEqLink]
  | cons x xs ih =>
      cases b with
      | nil => simp [clauseEqLink]
      | cons y ys =>
          constructor
          · intro h
            rw [clauseEqLink, Bool.and_eq_true] at h
            rw [(litEqLink_iff x y).mp h.1, (ih ys).mp h.2]
          · intro h
            cases h
            rw [clauseEqLink, Bool.and_eq_true]
            exact ⟨(litEqLink_iff x x).mpr rfl, (ih xs).mpr rfl⟩

lemma fmlaEqLink_iff (a b : Fmla) : fmlaEqLink a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [fmlaEqLink]
  | cons x xs ih =>
      cases b with
      | nil => simp [fmlaEqLink]
      | cons y ys =>
          constructor
          · intro h
            rw [fmlaEqLink, Bool.and_eq_true] at h
            rw [(clauseEqLink_iff x y).mp h.1, (ih ys).mp h.2]
          · intro h
            cases h
            rw [fmlaEqLink, Bool.and_eq_true]
            exact ⟨(clauseEqLink_iff x x).mpr rfl, (ih xs).mpr rfl⟩

lemma ctx_beqLink : fmlaEqLink s0minCtx genFmlaLink = true := rfl

theorem ctx_eq_genLink : s0minCtx = genFmlaLink :=
  (fmlaEqLink_iff s0minCtx genFmlaLink).mp ctx_beqLink

end S0Mask
