import Research.Zpd.FzpdM2StatementsFixes

/-!
# `lem:deg3-negative-sum` from the corrected degree-three classification

The paper derives the vanishing of the coefficient sum of a negative ternary
form from the uniform degree-three classification `thm:uniform-deg3`.  This
module proves that implication for the corrected `G_3 = S_3 × C_2` action of
`FzpdM2StatementsFixes`; the two exceptional `F_2` orbits and the
characteristic-two family all have coefficient sum zero.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-! ## Injectivity and sums for the corrected `G_3` action -/

/-- The lexicographic position map `Fin 6 → Fin 6` is injective (its inverse
is `lexInv3`). -/
lemma lexPos3_injective : Function.Injective lexPos3 := by
  intro a b h
  have h' := congrArg lexInv3 h
  simpa only [lexInv3_lexPos3] using h'

/-- The map `i ↦ Zpd.w (lexInv3 i)` from paper lexicographic indices to the
six word permutations is injective. -/
lemma paperPerm3_injective : Function.Injective paperPerm3 := by
  intro i j h
  have h' := congrArg (fun σ : Equiv.Perm (Fin 3) => Zpd.w.symm σ) h
  have h2 : lexInv3 i = lexInv3 j := by
    simpa only [paperPerm3, Equiv.symm_apply_apply] using h'
  have h3 := congrArg lexPos3 h2
  simpa only [lexPos3_lexInv3] using h3

/-- The index bijection underlying the corrected left relabelling action. -/
lemma paperRelabel3_index_injective (π : Equiv.Perm (Fin 3)) :
    Function.Injective (fun i : Fin 6 =>
      lexPos3 (Zpd.w.symm (π⁻¹ * paperPerm3 i))) := by
  intro i j hij
  have h1 : lexInv3 (lexPos3 (Zpd.w.symm (π⁻¹ * paperPerm3 i))) =
      lexInv3 (lexPos3 (Zpd.w.symm (π⁻¹ * paperPerm3 j))) :=
    congrArg lexInv3 hij
  rw [lexInv3_lexPos3, lexInv3_lexPos3] at h1
  have h2 : π⁻¹ * paperPerm3 i = π⁻¹ * paperPerm3 j := by
    have h2' := congrArg Zpd.w h1
    simpa only [Equiv.apply_symm_apply] using h2'
  have h3 : paperPerm3 i = paperPerm3 j := by
    calc paperPerm3 i = (π * π⁻¹) * paperPerm3 i := by
          rw [mul_inv_cancel, one_mul]
      _ = π * (π⁻¹ * paperPerm3 i) := by rw [mul_assoc]
      _ = π * (π⁻¹ * paperPerm3 j) := by rw [h2]
      _ = (π * π⁻¹) * paperPerm3 j := by rw [mul_assoc]
      _ = paperPerm3 j := by rw [mul_inv_cancel, one_mul]
  exact paperPerm3_injective h3

/-- The index bijection underlying word reversal. -/
lemma paperRev3_index_injective :
    Function.Injective (fun i : Fin 6 =>
      lexPos3 (Zpd.w.symm (paperPerm3 i * Fin.revPerm))) := by
  intro i j hij
  have h1 : lexInv3 (lexPos3 (Zpd.w.symm (paperPerm3 i * Fin.revPerm))) =
      lexInv3 (lexPos3 (Zpd.w.symm (paperPerm3 j * Fin.revPerm))) :=
    congrArg lexInv3 hij
  rw [lexInv3_lexPos3, lexInv3_lexPos3] at h1
  have h2 : paperPerm3 i * Fin.revPerm = paperPerm3 j * Fin.revPerm := by
    have h2' := congrArg Zpd.w h1
    simpa only [Equiv.apply_symm_apply] using h2'
  have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 3)) := by
    ext k
    fin_cases k <;> rfl
  have h3 : paperPerm3 i = paperPerm3 j := by
    calc paperPerm3 i = (paperPerm3 i * Fin.revPerm) * Fin.revPerm := by
          rw [mul_assoc, hrev, mul_one]
      _ = (paperPerm3 j * Fin.revPerm) * Fin.revPerm := by rw [h2]
      _ = paperPerm3 j := by rw [mul_assoc, hrev, mul_one]
  exact paperPerm3_injective h3

/-- Scalar multiples scale the coefficient sum. -/
lemma sum3_smul (c : F) (α : P3c F) : sum3 (c • α) = c * sum3 α := by
  rw [sum3, sum3, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]

/-- The corrected relabelling action preserves the coefficient sum. -/
lemma sum3_paperRelabel3 (π : Equiv.Perm (Fin 3)) (α : P3c F) :
    sum3 (paperRelabel3 π α) = sum3 α := by
  unfold sum3 paperRelabel3
  let f : Fin 6 → Fin 6 := fun i =>
    lexPos3 (Zpd.w.symm (π⁻¹ * paperPerm3 i))
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_fin]⟩
    exact paperRelabel3_index_injective π
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f hbij
  rw [← Equiv.sum_comp e (fun j : Fin 6 => α j)]
  rfl

/-- Word reversal preserves the coefficient sum. -/
lemma sum3_paperRev3 (α : P3c F) : sum3 (paperRev3 α) = sum3 α := by
  unfold sum3 paperRev3
  let f : Fin 6 → Fin 6 := fun i =>
    lexPos3 (Zpd.w.symm (paperPerm3 i * Fin.revPerm))
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_fin]⟩
    exact paperRev3_index_injective
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f hbij
  rw [← Equiv.sum_comp e (fun j : Fin 6 => α j)]
  rfl

/-- Every corrected `G_3` step preserves the vanishing of the coefficient sum. -/
lemma sum3_eq_zero_iff_of_step {α β : P3c F}
    (h : g3StepPaper F α β) : sum3 α = 0 ↔ sum3 β = 0 := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
  · constructor
    · intro hα
      rw [sum3_smul, hα, mul_zero]
    · intro hβ
      have hcα : c * sum3 α = 0 := by
        simpa only [sum3_smul] using hβ
      rcases mul_eq_zero.mp hcα with hc0 | hα
      · exact absurd hc0 hc
      · exact hα
  · constructor
    · intro hα
      rwa [sum3_paperRelabel3]
    · intro hβ
      rwa [sum3_paperRelabel3] at hβ
  · constructor
    · intro hα
      rwa [sum3_paperRev3]
    · intro hβ
      rwa [sum3_paperRev3] at hβ

/-- `G_3`-orbit equivalence preserves the vanishing of the coefficient sum. -/
lemma eqvGen_sum3_eq_zero_iff {α β : P3c F}
    (h : Relation.EqvGen (g3StepPaper F) α β) :
    sum3 α = 0 ↔ sum3 β = 0 := by
  induction h with
  | rel x y hxy => exact sum3_eq_zero_iff_of_step hxy
  | refl x => rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih1 ih2 => exact ih1.trans ih2

/-! ## Coefficient sums of the two exceptional binary orbits and the
characteristic-two family -/

/-- `repA3 = (1,1,0,0,0,0)` has coefficient sum `2`, which vanishes in
characteristic two. -/
lemma sum3_repA [CharP F 2] : sum3 (repA3 F) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsum : sum3 (repA3 F) = (2 : F) := by
    rw [sum3, Fin.sum_univ_six]
    change (1 : F) + 1 + 0 + 0 + 0 + 0 = (2 : F)
    ring
  rw [hsum, h2]

/-- `repB3 = (0,1,1,0,1,1)` has coefficient sum `4`, which vanishes in
characteristic two. -/
lemma sum3_repB [CharP F 2] : sum3 (repB3 F) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h4 : (4 : F) = 0 := by
    calc (4 : F) = (2 : F) + 2 := by norm_num
      _ = 0 := by rw [h2, zero_add]
  have hsum : sum3 (repB3 F) = (4 : F) := by
    rw [sum3, Fin.sum_univ_six]
    change (0 : F) + 1 + 1 + 0 + 1 + 1 = (4 : F)
    ring
  rw [hsum, h4]

/-- The characteristic-two family `α(t) = (1,t,1+t,t,1+t,1)` has coefficient
sum `4 + 4t = 0` in characteristic two. -/
lemma sum3_char2Alpha [CharP F 2] (t : F) :
    sum3 (char2Alpha (F := F) t) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h4 : (4 : F) = 0 := by
    calc (4 : F) = (2 : F) + 2 := by norm_num
      _ = 0 := by rw [h2, zero_add]
  have hsum : sum3 (char2Alpha (F := F) t) = (4 : F) + (4 : F) * t := by
    rw [sum3, Fin.sum_univ_six]
    change (1 : F) + t + (1 + t) + t + (1 + t) + 1 = (4 : F) + (4 : F) * t
    ring
  rw [hsum, h4, zero_mul, add_zero]

/-! ## `lem:deg3-negative-sum` from `thm:uniform-deg3` -/

/-- Lemma `lem:deg3-negative-sum`, conditional on the corrected uniform
degree-three classification `Statement_uniform_deg3_fixed`. -/
theorem paper_lem_deg3_negative_sum_of_uniform.{u}
    (huni : Statement_uniform_deg3_fixed.{u}) :
    Statement_deg3_negative_sum.{u} := by
  intro F _ α hα hneg
  have hr := (huni F α hα).mp hneg
  rcases hr with ⟨hchar2, _hcard2, horb⟩ |
      ⟨hchar2, _hmore, t, c, _ht0, _ht1, _hc, hαeq⟩
  · have : CharP F 2 := hchar2
    rcases horb with hA | hB
    · exact (eqvGen_sum3_eq_zero_iff hA).mpr (sum3_repA (F := F))
    · exact (eqvGen_sum3_eq_zero_iff hB).mpr (sum3_repB (F := F))
  · have : CharP F 2 := hchar2
    rw [hαeq, sum3_smul, sum3_char2Alpha, mul_zero]

end Zpd.FzpdM2
