import Research.Zpd.FzpdM2OrbitPrimeCounts

/-! The `F₄` count from unit-group algebra, without evaluating GaloisField. -/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

/-- GaloisField is finite but has no computational `Fintype` enumeration.
This instance is used only for algebraic cardinality arguments, not for `rfl`
evaluation of field operations. -/
noncomputable instance gf4Fintype : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- Classical equality on the splitting field, needed for unit enumeration. -/
noncomputable instance gf4DecidableEq : DecidableEq (GaloisField 2 2) :=
  Classical.decEq (GaloisField 2 2)

/-- The four-element field has four elements under the instance above. -/
lemma gf4_card_field : Fintype.card (GaloisField 2 2) = 4 := by
  have h := GaloisField.card 2 2 (by norm_num : 2 ≠ 0)
  rw [Nat.card_eq_fintype_card] at h
  norm_num at h
  exact h

/-- The unit group of `F₄` has three elements. -/
lemma gf4_card_units : Fintype.card (GaloisField 2 2)ˣ = 3 := by
  rw [Fintype.card_units, gf4_card_field]

/-- Every unit of `F₄` has cube one, by Lagrange's theorem. -/
lemma gf4_unit_cube (u : (GaloisField 2 2)ˣ) :
    (u : GaloisField 2 2) ^ 3 = 1 := by
  have h := pow_card_eq_one (x := u)
  rw [gf4_card_units] at h
  have h' := congrArg (fun v : (GaloisField 2 2)ˣ => (v : GaloisField 2 2)) h
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h'

/-- Every unit of `F₄` has sixth power one. -/
lemma gf4_unit_sixth (u : (GaloisField 2 2)ˣ) :
    (u : GaloisField 2 2) ^ 6 = 1 := by
  calc
    (u : GaloisField 2 2) ^ 6 = ((u : GaloisField 2 2) ^ 3) ^ 2 := by ring
    _ = 1 := by rw [gf4_unit_cube]; norm_num

/-- In a three-element unit group, square one forces the unit to be one. -/
lemma gf4_eq_one_of_square (u : (GaloisField 2 2)ˣ)
    (h2 : (u : GaloisField 2 2) ^ 2 = 1) :
    (u : GaloisField 2 2) = 1 := by
  have h3 : (u : GaloisField 2 2) ^ 2 * (u : GaloisField 2 2) = 1 := by
    calc
      (u : GaloisField 2 2) ^ 2 * (u : GaloisField 2 2) =
          (u : GaloisField 2 2) ^ 3 := by ring
      _ = 1 := gf4_unit_cube u
  rw [h2, one_mul] at h3
  exact h3

/-- A nonidentity unit has value different from one in the field. -/
lemma gf4_val_ne_one (u : (GaloisField 2 2)ˣ) (hu : u ≠ 1) :
    (u : GaloisField 2 2) ≠ 1 := by
  intro h
  apply hu
  apply Units.ext
  exact h

/-- The expanded `F₄` unit sum is 5220.  The identity term is 5148 and
each of the two other terms is 36. -/
lemma fixedSum_gf4 :
    ∑ h : (GaloisField 2 2)ˣ × G3Paper,
      fixedCardComp (GaloisField 2 2) h = 5220 := by
  rw [fixedSum_expand]
  let T : (GaloisField 2 2)ˣ → ℕ := fun u =>
    (if (u : GaloisField 2 2) = 1 then Fintype.card (GaloisField 2 2) ^ 6 - 1 else 0) +
    4 * (if (u : GaloisField 2 2) ^ 2 = 1 then
      Fintype.card (GaloisField 2 2) ^ 3 - 1 else 0) +
    3 * (if (u : GaloisField 2 2) = 1 then
      Fintype.card (GaloisField 2 2) ^ 4 - 1 else
      if (u : GaloisField 2 2) ^ 2 = 1 then
        Fintype.card (GaloisField 2 2) ^ 2 - 1 else 0) +
    2 * (if (u : GaloisField 2 2) ^ 3 = 1 then
      Fintype.card (GaloisField 2 2) ^ 2 - 1 else 0) +
    2 * (if (u : GaloisField 2 2) ^ 6 = 1 then
      Fintype.card (GaloisField 2 2) - 1 else 0)
  change ∑ u : (GaloisField 2 2)ˣ, T u = 5220
  have hterm (u : (GaloisField 2 2)ˣ) :
      T u = 36 + if u = 1 then 5112 else 0 := by
    by_cases hu : u = 1
    · subst u
      norm_num [T, gf4_card_field]
    · have hu1 : (u : GaloisField 2 2) ≠ 1 := gf4_val_ne_one u hu
      have husq : (u : GaloisField 2 2) ^ 2 ≠ 1 := by
        intro h2
        exact hu1 (gf4_eq_one_of_square u h2)
      simp only [T, if_neg hu1, if_neg husq, if_pos (gf4_unit_cube u),
        if_pos (gf4_unit_sixth u), if_neg hu]
      norm_num [gf4_card_field]
  calc
    ∑ u : (GaloisField 2 2)ˣ, T u =
        ∑ u : (GaloisField 2 2)ˣ, (36 + if u = 1 then 5112 else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      exact hterm u
    _ = (∑ _u : (GaloisField 2 2)ˣ, 36) +
        ∑ u : (GaloisField 2 2)ˣ, (if u = 1 then 5112 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = 5220 := by
      have hsingle : ∑ u : (GaloisField 2 2)ˣ, (if u = 1 then 5112 else 0) = 5112 := by
        rw [Finset.sum_eq_single (1 : (GaloisField 2 2)ˣ)]
        · norm_num
        · intro u _ hu
          rw [if_neg hu]
        · intro h
          exact absurd (Finset.mem_univ (1 : (GaloisField 2 2)ˣ)) h
      rw [hsingle, Finset.sum_const, Finset.card_univ, gf4_card_units]
      norm_num

/-- The `F₄` projective orbit count follows by cancelling 36. -/
lemma count_gf4 : g3ProjOrbitCountPaper (GaloisField 2 2) = 145 := by
  have h := paperOrbitCount_mul_card_group (GaloisField 2 2)
  have hcard : Fintype.card ((GaloisField 2 2)ˣ × G3Paper) = 36 := by
    rw [card_fullGroup, gf4_card_field]
  rw [fixedSum_gf4, hcard] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 36) h

end

end Zpd.FZPDM2.OrbitDeg3
