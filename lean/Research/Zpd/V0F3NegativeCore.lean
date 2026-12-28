import Research.Zpd.V0NegFactor
import Research.Zpd.V0F3CensusData

/-! # Sparse negative certificates for scalar-blind quartics over `ZMod 3` -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Decode one packed vector in `F₃⁴`. -/
def factorDecode (n : Fin 81) : Vec3 :=
  ![n.val / 27 % 3, n.val / 9 % 3, n.val / 3 % 3, n.val % 3]

/-- The four output-coordinate forms followed by a restricted sparse form. -/
noncomputable def fiveForms (α : P4c F3) (ts : WTerms) : Fin 5 → WGen F3 4 :=
  ![ufBasis α 0, ufBasis α 1, ufBasis α 2, ufBasis α 3, wForm ts]

/-- Packed coordinates of a full coordinate point. -/
def fullCode (q : Fin 256) : Fin 4 → Vec3 :=
  fun s => stdOfB (basisVec (digit4 q s))

/-- Natural-number values of the five forms at one full coordinate point. -/
def evalFiveCode (ac : Fin 24 → Nat) (ts : WTerms) (q : Fin 256) : Fin 5 → Nat :=
  ![evalVec ac (fullCode q) 0, evalVec ac (fullCode q) 1,
    evalVec ac (fullCode q) 2, evalVec ac (fullCode q) 3,
    evalWTerms ts (fun s => basisVec (digit4 q s))]

/-- Form-by-point natural-number evaluation matrix. -/
def fivePairCode (ac : Fin 24 → Nat) (ts : WTerms) (qs : Fin 5 → Fin 256) :
    Matrix (Fin 5) (Fin 5) Nat :=
  fun j k => evalFiveCode ac ts (qs k) j

/-- A fourth-slot slice retaining all four output coordinates at once. -/
def sliceVecW (ac : Fin 24 → Nat) (a b c : WVecZ) (s : Fin 3) : Vec3 :=
  evalVec ac ![stdOfB (wcode a), stdOfB (wcode b), stdOfB (wcode c),
    stdOfB (wcode (wbasisVec s))]

/-- Combine output coordinates from three retained slice vectors. -/
def rowCombVecW (u : Vec3) (M : Fin 3 → Vec3) (r : Fin 3) : Nat :=
  rowCombW u (fun out s => M s out) r

/-- Check all three row-factor equations while sharing each slice evaluation. -/
def factorTripleBool (ac : Fin 24 → Nat) (ts : WTerms) (u : Vec3)
    (a b c : WVecZ) : Bool :=
  let M : Fin 3 → Vec3 := fun s => sliceVecW ac a b c s
  (List.finRange 3).all (fun r =>
    if rowCombVecW u M r = ellW ts a b c r then true else false)

/-- Soundness of the shared slice checker for one fourth-slot basis vector. -/
lemma factorTripleBool_spec {ac : Fin 24 → Nat} {ts : WTerms} {u : Vec3}
    {a b c : WVecZ} (h : factorTripleBool ac ts u a b c = true) (r : Fin 3) :
    rowCombW u (sliceW ac a b c) r = ellW ts a b c r := by
  have hr := (List.all_eq_true.mp h) r (List.mem_finRange r)
  change (if rowCombW u (sliceW ac a b c) r = ellW ts a b c r
    then true else false) = true at hr
  by_cases heq : rowCombW u (sliceW ac a b c) r = ellW ts a b c r
  · exact heq
  · rw [if_neg heq] at hr
    cases hr

/-- The coded evaluation values agree with the semantic five forms. -/
lemma cast_evalFiveCode {α : P4c F3} {ac : Fin 24 → Nat}
    (hac : ∀ j, (ac j : F3) = α j) (ts : WTerms) (q : Fin 256) (j : Fin 5) :
    (evalFiveCode ac ts q j : F3) = fiveForms α ts j (fullPoint (digit4 q)) := by
  fin_cases j
  · exact (ufBasis_apply_coded ac hac 0 (fullCode q)).symm
  · exact (ufBasis_apply_coded ac hac 1 (fullCode q)).symm
  · exact (ufBasis_apply_coded ac hac 2 (fullCode q)).symm
  · exact (ufBasis_apply_coded ac hac 3 (fullCode q)).symm
  · change (evalWTerms ts (fun s => basisVec (digit4 q s)) : F3) =
      wForm ts (fullPoint (digit4 q))
    exact (wForm_bmat ts (fun s => basisVec (digit4 q s))).symm

/-- An evaluation functional killing the output coordinates but not `φ`
proves that `φ` is outside `U_f`. -/
lemma not_mem_Uf_of_evaluation_separator {N : ℕ} {α : P4c F3} {φ : WGen F3 4}
    (Z : Fin N → Fin 4 → M2 F3) (c : Fin N → F3)
    (hU : ∀ r, ∑ i, c i * ufBasis α r (Z i) = 0)
    (hφ : ∑ i, c i * φ (Z i) ≠ 0) : φ ∉ Uf (coeffP4 α) := by
  intro hmem
  have hspan := Uf_le_span_ufBasis α hmem
  have hkill : (∑ i, c i • evAt (Z i)) φ = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro ψ ⟨r, rfl⟩
      simp only [LinearMap.sum_apply, _root_.smul_apply, smul_eq_mul, evAt_apply]
      exact hU r
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro d a _ ha
      rw [map_smul, ha, smul_zero]
  have hne : (∑ i, c i • evAt (Z i)) φ ≠ 0 := by
    simp only [LinearMap.sum_apply, _root_.smul_apply, smul_eq_mul, evAt_apply]
    exact hφ
  exact hne hkill

/-- A zero-preserving restricted form with an evaluation separator refutes `f`-zpd. -/
theorem not_isFZPD4_of_zeroPreserving_separator {N : ℕ} {α : P4c F3} {φ : WGen F3 4}
    (hzero : ∀ x, eval4 α x = 0 → φ x = 0)
    (Z : Fin N → Fin 4 → M2 F3) (c : Fin N → F3)
    (hU : ∀ r, ∑ i, c i * ufBasis α r (Z i) = 0)
    (hφ : ∑ i, c i * φ (Z i) ≠ 0) : ¬ IsFZPD4 α :=
  not_isFZPD4_of_zeroPreserving_not_mem hzero
    (not_mem_Uf_of_evaluation_separator Z c hU hφ)



end Zpd.FzpdM2.ExamplesF3.V0Negative
