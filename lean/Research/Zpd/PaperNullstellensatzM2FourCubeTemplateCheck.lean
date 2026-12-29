import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Exact finite check for depth-three matching templates

The six codes describe three ordered pairs relative to three distinguished
pairs. Each code is either one of the six distinguished endpoints or an outside
label. A binary choice selects one endpoint from each distinguished pair.
Validity says that retained endpoint codes are not repeated; this is exactly
the disjointness information needed by the finite cover bound.
-/

namespace Zpd.PaperM2.FourCubeGeometry

/-- A retained endpoint `(i,b)` or an outside label. -/
abbrev TemplateCode := Option (Fin 3 × Bool)

/-- Whether a binary choice selects a retained template code. -/
def codeSelected (x : Fin 3 → Bool) : TemplateCode → Bool
  | none => false
  | some (i,b) => x i == b

/-- Whether either code of a pair is selected. -/
def pairSelected (x : Fin 3 → Bool) (a b : TemplateCode) : Bool :=
  codeSelected x a || codeSelected x b

/-- Boolean coverage of all three coded pairs. -/
def coverSix (a b c d e f : TemplateCode) (x : Fin 3 → Bool) : Bool :=
  pairSelected x a b && pairSelected x c d && pairSelected x e f

/-- The number of binary transversals covering the three coded pairs. -/
def coverCardSix (a b c d e f : TemplateCode) : ℕ :=
  (Finset.univ.filter (fun x : Fin 3 → Bool => coverSix a b c d e f x = true)).card

/-- Whether a code may be added without repeating a retained endpoint. -/
def codeFresh (a : TemplateCode) (rest : List TemplateCode) : Bool :=
  match a with
  | none => true
  | some _ => !rest.contains a

/-- Boolean validity of a list of codes: outside labels may repeat, retained
endpoint codes may not. -/
def validCodes : List TemplateCode → Bool
  | [] => true
  | a :: rest => codeFresh a rest && validCodes rest

/-- Exact exhaustive classification for valid depth-three templates. The
nested quantifiers test validity after the first two pairs, avoiding the third
pair enumeration whenever those four codes are already invalid. -/
theorem coverCardSix_cases_all :
    ∀ a b c d : TemplateCode, validCodes [a,b,c,d] = true →
      ∀ e f : TemplateCode, validCodes [a,b,c,d,e,f] = true →
        coverCardSix a b c d e f = 0 ∨ coverCardSix a b c d e f = 1 ∨
          coverCardSix a b c d e f = 2 ∨ coverCardSix a b c d e f = 4 ∨
          coverCardSix a b c d e f = 8 := by
  exact of_decide_eq_true rfl


end Zpd.PaperM2.FourCubeGeometry
