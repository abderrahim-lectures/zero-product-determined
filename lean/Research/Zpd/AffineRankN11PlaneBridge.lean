import Research.Zpd.AffineRankN11PlaneSpan
import Research.Zpd.AffineRankN11PlaneForms
import Research.Zpd.AffineRankN11PlaneData

/-!
# Reflection bridge for the 651 two-planes of `F_2^6`

This module connects the literal tables in `N11PlaneData` with the semantic
predicates `Kills`, `PlaneOfPair`, and the 31-bit functional code `codeNat`.

For every index `i < 651`, the boolean checker `checkIndex i` verifies:
the canonical basis pair `(a,b)` is a genuine two-plane basis; the pivot
rows `(p,q)` satisfy the determinant condition; `genMaskData i` is the
36-form list of `N11FormsCore`; and the change-of-basis, orthogonality and
dual-basis certificates between `wbData i` and `wperpData i`.

The theorem `kills_iff_allNot_code` then states that for every functional
`φ` on `K_nf` and every `i < 651`,
`Kills φ (PlaneOfPair a b) ↔ allNot (codeNat φ) (wperpAt i) = true`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-! ## Accessors for the literal data tables -/



def planeEntryAt (i : Nat) : Nat × Nat × Nat × Nat :=
  planeListData.getD i (0, 0, 0, 0)

def planeA (i : Nat) : Nat := (planeEntryAt i).1
def planeB (i : Nat) : Nat := (planeEntryAt i).2.1
def planeP (i : Nat) : Nat := (planeEntryAt i).2.2.1
def planeQ (i : Nat) : Nat := (planeEntryAt i).2.2.2

def genMaskAt (i : Nat) : List Nat := genMaskData.getD i []
def wbAt (i : Nat) : List Nat := wbData.getD i []
def wbCombAt (i : Nat) : List Nat := wbCombData.getD i []
def genCombAt (i : Nat) : List Nat := genCombData.getD i []
def dualWbAt (i : Nat) : List Nat := dualWbData.getD i []
def wperpAt (i : Nat) : List Nat := wperpData.getD i []
def dualWpAt (i : Nat) : List Nat := dualWpData.getD i []

/-! ## Boolean list equality -/



def listEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listEq as bs
  | _, _ => false



lemma listEq_sound : ∀ {l₁ l₂ : List Nat}, listEq l₁ l₂ = true → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons b bs => simp only [listEq] at h; exact Bool.noConfusion h
  | cons a as ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp only [listEq] at h; exact Bool.noConfusion h
      | cons b bs =>
          simp only [listEq, Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨hab, hrest⟩ := h
          rw [hab, ih hrest]

/-! ## The pivot condition as a Boolean check -/



def pivotOk (a b p q : Nat) : Bool :=
  Nat.blt p 6 && Nat.blt q 6 &&
    xor (a.testBit p && b.testBit q) (b.testBit p && a.testBit q)



lemma pivotOk_spec {a b p q : Nat} (h : pivotOk a b p q = true) :
    ∃ hp : p < 6, ∃ hq : q < 6, PivotCond a b ⟨p, hp⟩ ⟨q, hq⟩ := by
  unfold pivotOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hp, hq⟩, hxor⟩ := h
  refine ⟨hp, hq, ?_⟩
  unfold PivotCond v6OfNat
  have hpq1 : (if a.testBit p then (1 : F2) else 0) *
      (if b.testBit q then 1 else 0) =
      if (a.testBit p && b.testBit q) then (1 : F2) else 0 := by
    cases a.testBit p <;> cases b.testBit q <;> simp
  have hpq2 : (if b.testBit p then (1 : F2) else 0) *
      (if a.testBit q then 1 else 0) =
      if (b.testBit p && a.testBit q) then (1 : F2) else 0 := by
    cases b.testBit p <;> cases a.testBit q <;> simp
  rw [hpq1, hpq2]
  have hx : xor (a.testBit p && b.testBit q) (b.testBit p && a.testBit q) = true := hxor
  simpa [hx] using (bool_xor_char2 (a.testBit p && b.testBit q)
    (b.testBit p && a.testBit q)).symm

/-! ## The per-index checker -/



def checkIndex (i : Nat) : Bool :=
  let a := planeA i
  let b := planeB i
  let p := planeP i
  let q := planeQ i
  goodPlane a b &&
  pivotOk a b p q &&
  listEq (genMaskAt i) (genMaskListFrom a b p q) &&
  checkCombs (genMaskAt i) (wbAt i) (wbCombAt i) &&
  checkCombs (wbAt i) (genMaskAt i) (genCombAt i) &&
  checkOrth (wbAt i) (wperpAt i) &&
  checkDual (wbAt i) (dualWbAt i) &&
  checkDual (wperpAt i) (dualWpAt i) &&
  Nat.beq ((wbAt i).length + (wperpAt i).length) 31



lemma checkIndex_parts (i : Nat) (h : checkIndex i = true) :
    goodPlane (planeA i) (planeB i) = true ∧
    pivotOk (planeA i) (planeB i) (planeP i) (planeQ i) = true ∧
    listEq (genMaskAt i) (genMaskListFrom (planeA i) (planeB i) (planeP i) (planeQ i)) = true ∧
    checkCombs (genMaskAt i) (wbAt i) (wbCombAt i) = true ∧
    checkCombs (wbAt i) (genMaskAt i) (genCombAt i) = true ∧
    checkOrth (wbAt i) (wperpAt i) = true ∧
    checkDual (wbAt i) (dualWbAt i) = true ∧
    checkDual (wperpAt i) (dualWpAt i) = true ∧
    Nat.beq ((wbAt i).length + (wperpAt i).length) 31 = true := by
  change (goodPlane (planeA i) (planeB i) &&
    pivotOk (planeA i) (planeB i) (planeP i) (planeQ i) &&
    listEq (genMaskAt i) (genMaskListFrom (planeA i) (planeB i) (planeP i) (planeQ i)) &&
    checkCombs (genMaskAt i) (wbAt i) (wbCombAt i) &&
    checkCombs (wbAt i) (genMaskAt i) (genCombAt i) &&
    checkOrth (wbAt i) (wperpAt i) &&
    checkDual (wbAt i) (dualWbAt i) &&
    checkDual (wperpAt i) (dualWpAt i) &&
    Nat.beq ((wbAt i).length + (wperpAt i).length) 31) = true at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- The finite check over all 651 planes. -/


def ChecksAll : Prop := (List.range 651).all checkIndex = true


lemma checkIndex_of_lt {i : Nat} (hi : i < 651) (hchecks : ChecksAll) :
    checkIndex i = true :=
  List.all_eq_true.mp hchecks i (List.mem_range.mpr hi)

/-! ## Span equality and the kill reflection theorem -/



lemma spanMasks_gen_eq_wb (i : Nat) (h : checkIndex i = true) :
    spanMasks (genMaskAt i) = spanMasks (wbAt i) := by
  obtain ⟨hgood, hpiv, hleq, hcomb1, hcomb2, horth, hdwb, hdwp, hlen⟩ :=
    checkIndex_parts i h
  apply le_antisymm
  · rw [spanMasks, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact checkCombs_sound (wbAt i) (genMaskAt i) (wbCombAt i) hcomb1
      (listGet (genMaskAt i) k) (listGet_mem _ k)
  · rw [spanMasks, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact checkCombs_sound (genMaskAt i) (wbAt i) (genCombAt i) hcomb2
      (listGet (wbAt i) k) (listGet_mem _ k)

/-- The per-plane reflection theorem: for a checked plane `i`, a functional
`φ = phiOfVecEquiv (vecOfNat x)` kills `PlaneOfPair (planeA i) (planeB i)` iff
all masks of `wperpAt i` have zero dotted product with `x`. -/


theorem kills_iff_allNot_of_checkIndex {i x : Nat} (h : checkIndex i = true) :
    Kills (phiOfVecEquiv (vecOfNat x))
        (PlaneOfPair (planeA i) (planeB i)) ↔
      allNot x (wperpAt i) = true := by
  obtain ⟨hgood, hpiv, hleq, hcomb1, hcomb2, horth, hdwb, hdwp, hlen⟩ :=
    checkIndex_parts i h
  obtain ⟨hp, hq, hpc⟩ := pivotOk_spec hpiv
  have hgen_eq : genMaskAt i =
      genMaskListFrom (planeA i) (planeB i) (planeP i) (planeQ i) :=
    listEq_sound hleq
  have hkills := kills_iff_spanMasks_gen (a := planeA i) (b := planeB i)
    (p := ⟨planeP i, hp⟩) (q := ⟨planeQ i, hq⟩) hpc x
  rw [← hgen_eq] at hkills
  rw [hkills]
  rw [spanMasks_gen_eq_wb i h]
  have hlenNat : (wbAt i).length + (wperpAt i).length = 31 := Nat.beq_eq.mp hlen
  exact mem_spanMasks_iff_allNot horth hdwb hdwp hlenNat x

/-- The reflection theorem in terms of `codeNat` for all checked indices. -/


theorem kills_iff_allNot_code (hchecks : ChecksAll) {i : Nat} (hi : i < 651)
    (φ : Module.Dual F2 (KNf F2)) :
    Kills φ (PlaneOfPair (planeA i) (planeB i)) ↔
      allNot (codeNat φ) (wperpAt i) = true := by
  have hphi : phiOfVecEquiv (vecOfNat (codeNat φ)) = φ := phiOfVec_codeNat φ
  have h := kills_iff_allNot_of_checkIndex (i := i) (x := codeNat φ)
    (checkIndex_of_lt hi hchecks)
  rw [hphi] at h
  exact h

/-- Every listed plane is genuinely a two-plane. -/


lemma planeOfPair_isTwoPlane (hchecks : ChecksAll) {i : Nat} (hi : i < 651) :
    IsTwoPlane (PlaneOfPair (planeA i) (planeB i)) := by
  have h := checkIndex_of_lt hi hchecks
  obtain ⟨hgood, _⟩ := checkIndex_parts i h
  exact PlaneOfPair_isTwoPlane hgood



end Finite
end N11
end ZpdAffineRank