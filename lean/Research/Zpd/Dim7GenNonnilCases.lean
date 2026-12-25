import Research.Zpd.Dim7GenNonnilBound
import Research.Zpd.Dim7GenNonnilR2Dims


/-!
# Dimension restrictions on the Peirce corner `C`

For a nonzero idempotent `e` in an algebra `A` of the decomposition class,
the dimension `r = dim C` lies in `{2,3,4,5,6}`; the value `r = 5` is
impossible.  We also record the possible triples `(a,b,c)` of the
dimensions of `S, X, Y` for `r = 3,4,6`.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

section DimensionCases

variable (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e)

include he in
lemma dimC_cases (hne : e ≠ 0) (hA : InDecompClass A) :
    Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
    Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
    Module.finrank K (ZpdPeirce.C (K := K) e) = 4 ∨
    Module.finrank K (ZpdPeirce.C (K := K) e) = 5 ∨
    Module.finrank K (ZpdPeirce.C (K := K) e) = 6 := by
  have h2 := finrank_C_ge_two A e he hA
  have h6 := finrank_C_le_six A e he hne
  set r := Module.finrank K (ZpdPeirce.C (K := K) e) with hr
  interval_cases r <;> norm_num

lemma YX_eq_bot_of_finrank_X_zero
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 0) :
    ZpdPeirce.YX (K := K) e = ⊥ := by
  have hXbot : ZpdPeirce.X (K := K) e = ⊥ := (Submodule.finrank_eq_zero).mp hX
  rw [ZpdPeirce.YX, ZpdPeirce.mulSpan]
  apply le_antisymm ?_ bot_le
  rw [Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [hXbot] at hv
  have hv0 : v = 0 := by simpa using hv
  subst hv0
  simp only [mul_zero]
  exact Submodule.zero_mem _

lemma YX_eq_bot_of_finrank_Y_zero
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 0) :
    ZpdPeirce.YX (K := K) e = ⊥ := by
  have hYbot : ZpdPeirce.Y (K := K) e = ⊥ := (Submodule.finrank_eq_zero).mp hY
  rw [ZpdPeirce.YX, ZpdPeirce.mulSpan]
  apply le_antisymm ?_ bot_le
  rw [Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [hYbot] at hu
  have hu0 : u = 0 := by simpa using hu
  subst hu0
  simp only [zero_mul]
  exact Submodule.zero_mem _

include he in
lemma finrank_C_ne_five (hne : e ≠ 0) (hA : InDecompClass A) :
    Module.finrank K (ZpdPeirce.C (K := K) e) ≠ 5 := by
  intro hr
  have hsum := finrank_peirce_eq_seven A e he
  rw [hr] at hsum
  have ha1 := finrank_S_ge_one A e he hne
  have hAnnL4 := inDecompClass_finrank_AnnL hA
  have hAnnR4 := inDecompClass_finrank_AnnR hA
  -- Since a + b + c = 2 and a ≥ 1, either b = 0 or c = 0.
  have hbc : Module.finrank K (ZpdPeirce.X (K := K) e) = 0 ∨
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 0 := by
    by_contra h
    have hbne : Module.finrank K (ZpdPeirce.X (K := K) e) ≠ 0 := by
      intro hx
      exact h (Or.inl hx)
    have hcne : Module.finrank K (ZpdPeirce.Y (K := K) e) ≠ 0 := by
      intro hx
      exact h (Or.inr hx)
    have hb1 : 1 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) :=
      Nat.pos_of_ne_zero hbne
    have hc1 : 1 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) :=
      Nat.pos_of_ne_zero hcne
    linarith
  have hC2YX_add := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  rw [hr] at hC2YX_add
  have hLC_ge := finrank_LC_ge A e he hAnnL4
  have hRC_ge := finrank_RC_ge A e he hAnnR4
  have hC2_le := finrank_C2_le_product A e
  rw [hr] at hC2_le
  rcases hbc with hb0 | hc0
  · have hYX := YX_eq_bot_of_finrank_X_zero A e hb0
    have hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 3 := by
      have hsup : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e =
          ZpdPeirce.C2 (K := K) e := by rw [hYX, sup_bot_eq]
      rw [hsup] at hC2YX_add
      linarith
    have hc_le_one : Module.finrank K (ZpdPeirce.Y (K := K) e) ≤ 1 := by
      linarith
    rw [hb0] at hLC_ge
    simp only [Nat.sub_zero] at hLC_ge
    have hf1 : 5 - Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 1 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hr3 : 3 ≤ Module.finrank K (ZpdPeirce.RC (K := K) e) := by
      apply le_trans ?_ hRC_ge
      apply Nat.le_sub_of_add_le
      linarith
    have hf2 : 5 - Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 2 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hmul : (5 - Module.finrank K (ZpdPeirce.LC (K := K) e)) *
        (5 - Module.finrank K (ZpdPeirce.RC (K := K) e)) ≤ 2 :=
      le_trans (Nat.mul_le_mul hf1 hf2) (by norm_num)
    linarith
  · have hYX := YX_eq_bot_of_finrank_Y_zero A e hc0
    have hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 3 := by
      have hsup : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e =
          ZpdPeirce.C2 (K := K) e := by rw [hYX, sup_bot_eq]
      rw [hsup] at hC2YX_add
      linarith
    have hb_le_one : Module.finrank K (ZpdPeirce.X (K := K) e) ≤ 1 := by
      linarith
    rw [hc0] at hRC_ge
    simp only [Nat.sub_zero] at hRC_ge
    have hf2 : 5 - Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 1 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hl3 : 3 ≤ Module.finrank K (ZpdPeirce.LC (K := K) e) := by
      apply le_trans ?_ hLC_ge
      apply Nat.le_sub_of_add_le
      linarith
    have hf1 : 5 - Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 2 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hmul : (5 - Module.finrank K (ZpdPeirce.LC (K := K) e)) *
        (5 - Module.finrank K (ZpdPeirce.RC (K := K) e)) ≤ 2 :=
      le_trans (Nat.mul_le_mul hf1 hf2) (by norm_num)
    linarith

include he in
lemma dimC_eq_six_dims (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hne : e ≠ 0) :
    Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.X (K := K) e) = 0 ∧
    Module.finrank K (ZpdPeirce.Y (K := K) e) = 0 := by
  have hsum := finrank_peirce_eq_seven A e he
  rw [hr] at hsum
  have ha1 := finrank_S_ge_one A e he hne
  have hb0 : 0 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) := Nat.zero_le _
  have hc0 : 0 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) := Nat.zero_le _
  constructor
  · linarith
  constructor <;> linarith

end DimensionCases

end ZpdGenNonnil
