import Research.Zpd.FzpdM2ExamplesF3Complete
import Research.Zpd.FzpdM2SupportF3Counts
import Research.Zpd.FzpdM2V0F3Core

/-!
# The negative support-three orbit over `F₃`

The 24 normalized forms in the negative support-three stratum are the images
of `fs3coeff` under twelve explicit word permutations and optional reversal.
Their supports are distinct, which proves injectivity of the induced map to
projective space. The final cardinality theorem isolates coverage of the
stratum as the only additional input; no coverage is assumed here.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.SupportF3

/-- The reversal bit as an element of `C₂`. -/
def reversalBit (b : Bool) : C2 :=
  if b then Equiv.swap (0 : Fin 2) 1 else 1

/-- A word permutation together with an optional reversal. -/
def orbitGroupElement (p : Fin 24) (b : Bool) : G4Paper :=
  (w4permC p, reversalBit b)

/-- The twelve word permutations, each paired below with both reversal bits. -/
def negativeGroups : Fin 24 → Fin 24 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true),
    (2, false), (2, true), (3, false), (3, true),
    (4, false), (4, true), (5, false), (5, true),
    (6, false), (6, true), (7, false), (7, true),
    (8, false), (8, true), (10, false), (10, true),
    (12, false), (12, true), (14, false), (14, true)]

/-- The normalized negative representative attached to an index. -/
def negativeRep (i : Fin 24) : P4c (ZMod 3) :=
  actG4Comp (orbitGroupElement (negativeGroups i).1 (negativeGroups i).2)
    (fs3coeff (ZMod 3))

/-- The three-element supports of the 24 normalized representatives. -/
def negativeSupport : Fin 24 → Finset (Fin 24) :=
  ![{2, 11, 20}, {3, 12, 21}, {4, 9, 14}, {5, 15, 18},
    {0, 17, 22}, {1, 6, 23}, {5, 8, 15}, {4, 9, 19},
    {1, 16, 23}, {0, 7, 17}, {3, 10, 21}, {2, 11, 13},
    {5, 8, 18}, {9, 14, 19}, {3, 10, 12}, {11, 13, 20},
    {6, 16, 23}, {0, 7, 22}, {7, 17, 22}, {1, 6, 16},
    {4, 14, 19}, {8, 15, 18}, {10, 12, 21}, {2, 13, 20}]

/-- Scaling preserves `IsFZPD4`. -/
lemma isFZPD4_smul_iff {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (α : P4c F) : IsFZPD4 (c • α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4]
  change IsFZPDGen (c • coeffP4 α) ↔ IsFZPDGen (coeffP4 α)
  exact (paper_lem_symmetry (F := F) 4 (coeffP4 α)).1 c hc

/-- Corrected variable relabelling preserves `IsFZPD4`. -/
lemma isFZPD4_paperRelabel4_iff {F : Type*} [Field F]
    (π : Equiv.Perm (Fin 4)) (α : P4c F) :
    IsFZPD4 (paperRelabel4 π α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    coeffP4_paperRelabel4]
  exact Zpd.FZPDM2.M8.isFZPDGen_permCoeffGen_iff π (coeffP4 α)

/-- Word reversal preserves `IsFZPD4`. -/
lemma isFZPD4_rev4_iff {F : Type*} [Field F] (α : P4c F) :
    IsFZPD4 (rev4 α) ↔ IsFZPD4 α := by
  rw [isFZPD4_iff_isFZPDGen_coeffP4, isFZPD4_iff_isFZPDGen_coeffP4,
    coeffP4_rev4]
  exact Zpd.FZPDM2.M8.isFZPDGen_revCoeffGen_iff (coeffP4 α)

/-- The computable word-group action preserves `IsFZPD4`. -/
lemma isFZPD4_actG4Comp_iff {F : Type*} [Field F]
    (g : G4Paper) (α : P4c F) :
    IsFZPD4 (actG4Comp g α) ↔ IsFZPD4 α := by
  rw [actG4Comp_eq_paperRelabel_rev]
  by_cases hg : g.2 = 1
  · rw [if_pos hg]
    exact isFZPD4_paperRelabel4_iff g.1 α
  · rw [if_neg hg, isFZPD4_paperRelabel4_iff, isFZPD4_rev4_iff]

/-- Every explicit representative is negative, by symmetry from the completed
`prop:examples-f3` proof for `fs3`. -/
lemma not_isFZPD4_negativeRep (i : Fin 24) : ¬ IsFZPD4 (negativeRep i) := by
  intro hi
  have hbase : ¬ IsFZPD4 (fs3coeff (ZMod 3)) :=
    ExamplesF3.paper_prop_examples_f3_canonical.2.1.1
  apply hbase
  exact (isFZPD4_actG4Comp_iff _ _).mp hi

/-- The finite support of each representative is the tabulated triple. -/
lemma support4_negativeRep (i : Fin 24) :
    support4 (negativeRep i) = negativeSupport i := by
  fin_cases i <;>
    ext j <;>
    simp only [mem_support4, Finset.mem_insert, Finset.mem_singleton] <;>
    fin_cases j <;> exact of_decide_eq_true rfl

/-- Each representative has support size exactly three. -/
lemma supportSize4_negativeRep (i : Fin 24) :
    supportSize4 (negativeRep i) = 3 := by
  rw [supportSize4_eq_card_support4, support4_negativeRep]
  fin_cases i <;> rfl

/-- In particular, every representative is nonzero. -/
lemma negativeRep_ne_zero (i : Fin 24) : negativeRep i ≠ 0 := by
  intro hz
  have hzero : supportSize4 (negativeRep i) = 0 :=
    (supportSize4_eq_zero_iff _).mpr hz
  have hthree := supportSize4_negativeRep i
  rw [hzero] at hthree
  exact Nat.noConfusion hthree

/-- The negative projective support-three stratum from the paper statement. -/
abbrev NegativeSupport3 :=
  {x : Quotient (projSetoid4 (ZMod 3)) //
    ∃ α : P4c (ZMod 3), α ≠ 0 ∧ supportSize4 α ≤ 3 ∧
      Quotient.mk (projSetoid4 (ZMod 3)) α = x ∧ ¬ IsFZPD4 α}

/-- The 24 explicit negative forms as points of the paper stratum. -/
def negativePoint (i : Fin 24) : NegativeSupport3 :=
  ⟨Quotient.mk (projSetoid4 (ZMod 3)) (negativeRep i),
    ⟨negativeRep i, negativeRep_ne_zero i,
      by rw [supportSize4_negativeRep],
      rfl, not_isFZPD4_negativeRep i⟩⟩

/-- The tabulated supports are pairwise distinct. -/
lemma negativeSupport_injective : Function.Injective negativeSupport := by
  exact of_decide_eq_true rfl

/-- Distinct indices give distinct projective negative points. -/
lemma negativePoint_injective : Function.Injective negativePoint := by
  intro i j hij
  have hq : Quotient.mk (projSetoid4 (ZMod 3)) (negativeRep i) =
      Quotient.mk (projSetoid4 (ZMod 3)) (negativeRep j) :=
    congrArg Subtype.val hij
  rcases Quotient.exact hq with ⟨c, hc, hscale⟩
  have hs := congrArg support4 hscale
  rw [support4_smul hc, support4_negativeRep, support4_negativeRep] at hs
  have hji : j = i := negativeSupport_injective hs
  exact hji.symm

/-- Unconditional lower bound: at least 24 support-three projective forms are
negative. -/
theorem paper_support3_negative_lower : 24 ≤ Nat.card NegativeSupport3 := by
  have hcard : Nat.card (Fin 24) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    24 = Nat.card (Fin 24) := hcard.symm
    _ ≤ Nat.card NegativeSupport3 :=
      Nat.card_le_card_of_injective negativePoint negativePoint_injective

/-- Exact-count reduction. It remains to show that every negative form of
support at most three is projectively represented by one of the 24 indices.
Under that coverage hypothesis, the second conjunct of `thm:support3-f3`
follows immediately. -/
theorem paper_support3_negative_of_coverage
    (hcover : Function.Surjective negativePoint) :
    Nat.card NegativeSupport3 = 24 := by
  have hbij : Function.Bijective negativePoint :=
    ⟨negativePoint_injective, hcover⟩
  have hc := Nat.card_eq_of_bijective negativePoint hbij
  have hcard : Nat.card (Fin 24) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    Nat.card NegativeSupport3 = Nat.card (Fin 24) := hc.symm
    _ = 24 := hcard

/-- Full paper statement, reduced to the same explicit coverage input. The
first conjunct is the already verified total count. -/
theorem paper_support3_f3_of_coverage
    (hcover : Function.Surjective negativePoint) : Statement_support3_f3 := by
  exact ⟨paper_support3_total, paper_support3_negative_of_coverage hcover⟩

#print axioms Zpd.FzpdM2.SupportF3.paper_support3_negative_lower
#print axioms Zpd.FzpdM2.SupportF3.paper_support3_negative_of_coverage
#print axioms Zpd.FzpdM2.SupportF3.paper_support3_f3_of_coverage

end Zpd.FzpdM2.SupportF3
