import Research.Zpd.FzpdM2OrbitDeg4Main
import Research.Zpd.FzpdM2OrbitDeg4GF4TransferM9

/-!
# Evaluation of the degree-four Burnside sums

The ten quotient-dimension formulas from `OrbitDeg4M7` are collected into one
computable table.  Reindexing the 48 symmetries by a word index and a Boolean
then reduces both Burnside sums to small kernel computations.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.OrbitDeg4

noncomputable section

variable {F : Type*} [Field F]

/-- The corrected symmetry represented by a word index and a reversal bit. -/
def g4EnumFun : Fin 24 × Bool → G4Paper := fun x => gOf x.1 x.2

/-- Every corrected symmetry has a word index and a reversal bit. -/
lemma g4EnumFun_surjective : Function.Surjective g4EnumFun := by
  rintro ⟨π, ε⟩
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · refine ⟨(Zpd.FZPDM2.OrbitDeg4M9.permIndex4 π, false), ?_⟩
    apply Prod.ext
    · exact Zpd.FZPDM2.OrbitDeg4M9.w4permC_permIndex4 π
    · rfl
  · refine ⟨(Zpd.FZPDM2.OrbitDeg4M9.permIndex4 π, true), ?_⟩
    apply Prod.ext
    · exact Zpd.FZPDM2.OrbitDeg4M9.w4permC_permIndex4 π
    · rfl

/-- The explicit enumeration of all 48 corrected word symmetries. -/
noncomputable def g4Enum : Fin 24 × Bool ≃ G4Paper :=
  Equiv.ofBijective g4EnumFun ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨g4EnumFun_surjective, by
      norm_num [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, G4Paper, C2]⟩)

/-- Application of the explicit symmetry enumeration. -/
lemma g4Enum_apply (j : Fin 24) (b : Bool) : g4Enum (j, b) = gOf j b := rfl

/-- Number of cycles in each uniform block model (unused for mixed type 5). -/
def repK : Fin 10 → ℕ := ![24, 12, 12, 12, 12, 0, 8, 4, 6, 6]

/-- Cycle length in each uniform block model (unused for mixed type 5). -/
def repN : Fin 10 → ℕ := ![1, 2, 2, 2, 2, 0, 3, 6, 4, 4]

/-- The quotient-kernel dimension at scalar `c`, by conjugacy type. -/
def quotDimRep (F : Type*) [Field F] [DecidableEq F] (t : Fin 10) (c : F) : ℕ :=
  if t = 5 then
    if c = 1 then 15 else 8 * (if c ^ 2 = 1 then 1 else 0)
  else if c = (if muSign t = 1 then (1 : F) else -1) then
    repK t - 1 + (if ((repN t : ℕ) : F) = 0 then 1 else 0)
  else
    repK t * (if c ^ (repN t) = 1 then 1 else 0)

/-- All ten previously proved block formulas agree with `quotDimRep`. -/
lemma quotDim_rep [DecidableEq F] (t : Fin 10) (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG t))
      (s4Coeff F) (sgnF F (repG t).1) c (permLM_s4_eigen (repG t)))) =
      quotDimRep F t c := by
  classical
  fin_cases t
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_0 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_1 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_2 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_3 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_4 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_5 c using 1
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_6 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_7 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_8 c using 1
    rw [sgnF_rep]
    congr
  · simp only [quotDimRep, repK, repN, sgnF_rep,
    Fin.reduceFinMk, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_zero',
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false]
    convert quotDim_rep_9 c using 1
    rw [sgnF_rep]
    congr

/-- Fixed nonzero vectors for one scalar and one conjugacy type. -/
def fixedCardFormula (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (c : F) (t : Fin 10) : ℕ :=
  Fintype.card F ^ quotDimRep F t c⁻¹ - 1

/-- Fixed nonzero vectors depend only on the conjugacy type. -/
lemma fixedCardComp_eq_formula (u : Fˣ) (j : Fin 24) (b : Bool)
    [Fintype F] [DecidableEq F] :
    Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp F (u, gOf j b) =
      fixedCardFormula F (u : F) (typeIdx j b) := by
  rw [fixedCardComp_eq_pow_quotDim, quotDim_g_eq_rep, quotDim_rep]
  rfl

/-- Expand the scaled Burnside sum over the 48-entry conjugacy table. -/
lemma fixedSum_expand (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∑ h : Fˣ × G4Paper, Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp F h =
      ∑ u : Fˣ, ∑ j : Fin 24, ∑ b : Bool,
        fixedCardFormula F (u : F) (typeIdx j b) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp g4Enum
    (fun g : G4Paper => Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp F (u, g))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  exact fixedCardComp_eq_formula u j b

end

end Zpd.FzpdM2.OrbitDeg4
