import M3FDenseWitness
import FzpdM2ExamplesF3FDenseTriFast

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fdensecoeff (ZMod 3)

/-- Four tuples of matrix units pairing with the output forms. -/
def ufPointIdx : Fin 4 → Fin 4 → Fin 4 :=
  ![(show Fin 4 → Fin 4 from ![0, 0, 0, 1]),
    (show Fin 4 → Fin 4 from ![0, 0, 0, 2]),
    (show Fin 4 → Fin 4 from ![0, 0, 1, 2]),
    (show Fin 4 → Fin 4 from ![0, 0, 2, 1])]

/-- Decode the four pairing tuples to matrices. -/
def ufPoints (i : Fin 4) : Fin 4 → M2 F3 :=
  fun s => matOfVec (basisVec (ufPointIdx i s))

/-- Coded evaluation of an output form at its test tuples. -/
lemma ufPoints_eval (i r : Fin 4) :
    ufBasis α r (ufPoints i) =
      (evalVec αcode (fun s => basisVec (ufPointIdx i s)) r : F3) := by
  exact ufBasis_apply_coded αcode αcode_spec r _

/-- Literal table of the sixteen coded evaluations. -/
def ufVals : Fin 4 → Fin 4 → Nat :=
  !![0, 2, 0, 0; 0, 0, 2, 0; 2, 0, 0, 2; 0, 0, 0, 1]

/-- The coded evaluations compute the literal table. -/
lemma evalVec_uf (i r : Fin 4) :
    evalVec αcode (fun s => basisVec (ufPointIdx i s)) r = ufVals i r := by
  fin_cases i <;> fin_cases r <;> rfl

/-- Left inverse of the `4 × 4` evaluation matrix. -/
def ufL : Matrix (Fin 4) (Fin 4) F3 :=
  !![0, 0, 2, 2; 2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 0, 1]

/-- Exact arithmetic check of the left inverse for the output forms. -/
lemma ufL_check : ufL * evalMat (ufBasis α) ufPoints = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ufL, evalMat, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals simp only [ufPoints_eval, evalVec_uf]
  all_goals norm_num [ufL, evalMat, ufVals] <;> reduce_mod_char! <;> ring

/-- The four coordinate forms on the image of `fdense` are independent. -/
lemma linearIndependent_ufBasis : LinearIndependent F3 (ufBasis α) :=
  linearIndependent_of_evalMat_leftInverse (ufBasis α) ufPoints ufL ufL_check

/-- The four output forms together with the stored perpendicular witness. -/
noncomputable def upperForms : Fin 5 → WGen F3 4 :=
  ![ufBasis α 0, ufBasis α 1, ufBasis α 2, ufBasis α 3, formOfTerms witness0]

/-- Five tuples of matrix units used to prove independence of `upperForms`. -/
def upperPointIdx : Fin 5 → Fin 4 → Fin 4 :=
  ![(show Fin 4 → Fin 4 from ![0, 0, 0, 1]),
    (show Fin 4 → Fin 4 from ![0, 0, 0, 2]),
    (show Fin 4 → Fin 4 from ![0, 0, 1, 2]),
    (show Fin 4 → Fin 4 from ![0, 0, 2, 1]),
    (show Fin 4 → Fin 4 from ![0, 1, 0, 2])]

/-- Decode the five independence test tuples. -/
def upperPoints (i : Fin 5) : Fin 4 → M2 F3 :=
  fun s => matOfVec (basisVec (upperPointIdx i s))

/-- Literal table of the twenty coded output-form evaluations. -/
def upperUfVals : Fin 5 → Fin 4 → Nat :=
  !![0, 2, 0, 0; 0, 0, 2, 0; 2, 0, 0, 2; 0, 0, 0, 1; 0, 0, 0, 2]

/-- Literal table of the five coded witness evaluations. -/
def upperWVals : Fin 5 → Nat :=
  ![0, 0, 0, 1, 0]

/-- The coded output-form evaluations compute the literal table. -/
lemma upperUfVals_eval (i : Fin 5) (r : Fin 4) :
    evalVec αcode (fun s => basisVec (upperPointIdx i s)) r = upperUfVals i r := by
  fin_cases i <;> fin_cases r <;> rfl

/-- The coded witness evaluations compute the literal table. -/
lemma upperWVals_eval (i : Fin 5) :
    evalTerms witness0 (fun s => basisVec (upperPointIdx i s)) = upperWVals i := by
  fin_cases i <;> rfl

/-- Coded evaluation of an output form at the five-form test tuples. -/
lemma upperUfPoints_eval (i : Fin 5) (r : Fin 4) :
    ufBasis α r (upperPoints i) =
      (evalVec αcode (fun s => basisVec (upperPointIdx i s)) r : F3) := by
  exact ufBasis_apply_coded αcode αcode_spec r _

/-- Coded evaluation of the stored witness at the five-form test tuples. -/
lemma upperWitnessPoints_eval (i : Fin 5) :
    formOfTerms witness0 (upperPoints i) =
      (evalTerms witness0 (fun s => basisVec (upperPointIdx i s)) : F3) := by
  exact formOfTerms_apply_coded _ _

/-- Left inverse of the `5 × 5` evaluation matrix. -/
def upperL : Matrix (Fin 5) (Fin 5) F3 :=
  !![0, 0, 2, 0, 1; 2, 0, 0, 0, 0; 0, 2, 0, 0, 0; 0, 0, 0, 0, 2; 0, 0, 0, 1, 1]

/-- Exact arithmetic check of the five-form left inverse. -/
lemma upperL_check : upperL * evalMat upperForms upperPoints = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperL, upperForms, evalMat, Matrix.mul_apply, Fin.sum_univ_five]
  all_goals simp only [upperUfPoints_eval, upperWitnessPoints_eval, upperUfVals_eval, upperWVals_eval]
  all_goals norm_num [upperL, upperForms, evalMat, upperUfVals, upperWVals] <;> reduce_mod_char! <;> ring

/-- The four output forms and the stored witness are linearly independent. -/
lemma linearIndependent_upperForms : LinearIndependent F3 upperForms :=
  linearIndependent_of_evalMat_leftInverse upperForms upperPoints upperL upperL_check

/-- The output forms vanish on zeros, and the hypothesis is needed only for the witness. -/
lemma upperForms_zero
    (hw : ∀ {x : Fin 4 → M2 F3}, eval4 α x = 0 → formOfTerms witness0 x = 0)
    {x : Fin 4 → M2 F3} (hx : evalMap (coeffP4 α) x = 0) :
    ∀ j, upperForms j x = 0 := by
  have hx4 : eval4 α x = 0 := by
    rw [eval4_eq_evalP4, ← evalMap_coeffP4_apply]
    exact hx
  intro j
  fin_cases j
  · exact ufBasis_zero α hx 0
  · exact ufBasis_zero α hx 1
  · exact ufBasis_zero α hx 2
  · exact ufBasis_zero α hx 3
  · exact hw hx4

/-- The image-coordinate space of `fdense` has dimension four. -/
theorem finrank_Uf : finrank F3 (Uf (coeffP4 α)) = 4 := by
  apply le_antisymm
  · rw [Uf_eq_range]
    calc
      finrank F3 (LinearMap.range (ufMap (coeffP4 α))) ≤
          finrank F3 (M2 F3 →ₗ[F3] F3) := LinearMap.finrank_range_le _
      _ = 4 := by rw [Subspace.dual_finrank_eq, finrank_M2]
  · have hspan : finrank F3 (Submodule.span F3 (Set.range (ufBasis α))) = 4 := by
      rw [finrank_span_eq_card linearIndependent_ufBasis]
      exact Fintype.card_fin 4
    have hmono : Submodule.span F3 (Set.range (ufBasis α)) ≤ Uf (coeffP4 α) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact ufBasis_mem_Uf α r
    calc
      4 = finrank F3 (Submodule.span F3 (Set.range (ufBasis α))) := hspan.symm
      _ ≤ finrank F3 (Uf (coeffP4 α)) := Submodule.finrank_mono hmono

/-- Five independent zero-preserving forms give the upper bound `dim Ef ≤ 251`. -/
theorem finrank_Ef_le
    (hw : ∀ {x : Fin 4 → M2 F3}, eval4 α x = 0 → formOfTerms witness0 x = 0) :
    finrank F3 (Ef (coeffP4 α)) ≤ 251 := by
  have hle : Ef (coeffP4 α) ≤
      (Submodule.span F3 (Set.range upperForms)).dualAnnihilator := by
    rw [Ef, Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change evAt x ∈ (Submodule.span F3 (Set.range upperForms)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw'
    change w x = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨j, rfl⟩
      exact upperForms_zero hw hx j
    · exact zero_apply _
    · intro a b _ _ ha hb
      simp only [add_apply, ha, hb, add_zero]
    · intro c a _ ha
      simp only [_root_.smul_apply, ha, smul_zero]
  have hspan : finrank F3 (Submodule.span F3 (Set.range upperForms)) = 5 := by
    rw [finrank_span_eq_card linearIndependent_upperForms]
    exact Fintype.card_fin 5
  have hann : finrank F3 (Submodule.span F3 (Set.range upperForms)).dualAnnihilator = 251 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (K := F3) (V := WGen F3 4) (Submodule.span F3 (Set.range upperForms))
    have hW : finrank F3 (WGen F3 4) = 256 := by
      rw [finrank_WGen (F := F3) (m := 4)]
      norm_num [Nat.pow_succ]
    rw [hW, hspan] at h
    linarith
  rw [← hann]
  exact Submodule.finrank_mono hle

/-- The complete `fdense` clause follows from its witness and lower-rank certificates. -/
theorem example_fdense_of_witness_zero_and_lower
    (hw : ∀ {x : Fin 4 → M2 F3}, eval4 α x = 0 → formOfTerms witness0 x = 0)
    (hlower : 251 ≤ finrank F3 (Ef (coeffP4 α))) :
    ¬ IsFZPD4 α ∧ finrank F3 (Ef (coeffP4 α)) = 251 ∧
      finrank F3 (Uf (coeffP4 α)) = 4 := by
  have hE : finrank F3 (Ef (coeffP4 α)) = 251 :=
    le_antisymm (finrank_Ef_le hw) hlower
  have hn : ¬ IsFZPD4 α := by
    intro hf
    have hgen := (isFZPD4_iff_isFZPDGen_coeffP4 α).mp hf
    have h := (isFZPDGen_iff_finrank_Ef (coeffP4 α)).mp hgen
    have hUr : rf (coeffP4 α) = 4 := (rf_eq_finrank_Uf _).trans finrank_Uf
    rw [hE, hUr] at h
    norm_num at h
  exact ⟨hn, hE, finrank_Uf⟩

/-- The final `fdense` conjunct, with all inputs discharged. -/
theorem example_fdense : ¬ IsFZPD4 α ∧
    finrank F3 (Ef (coeffP4 α)) = 251 ∧ finrank F3 (Uf (coeffP4 α)) = 4 := by
  refine example_fdense_of_witness_zero_and_lower witness0_zero ?_
  have hspan : finrank F3 (Submodule.span F3 (Set.range (fun i : Fin 251 => evAt (Ztuple i)))) = 251 := by
    rw [finrank_span_eq_card linearIndependent_evAt_Z]
    exact Fintype.card_fin 251
  have hmono : Submodule.span F3 (Set.range (fun i : Fin 251 => evAt (Ztuple i))) ≤ Ef (coeffP4 α) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact evAt_Z_mem_Ef i
  calc
    251 = finrank F3 (Submodule.span F3 (Set.range (fun i : Fin 251 => evAt (Ztuple i)))) := hspan.symm
    _ ≤ finrank F3 (Ef (coeffP4 α)) := Submodule.finrank_mono hmono

end Zpd.FzpdM2.ExamplesF3.FDense
