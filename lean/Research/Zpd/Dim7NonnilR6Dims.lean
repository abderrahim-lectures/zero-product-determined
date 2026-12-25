import Research.Zpd.Dim7NonnilDimensions

/-!
# Corner dimensions in the `r = 6` Peirce case

When `dim C = 6`, one has `dim S = 1`, `X = Y = 0`, and hence
`dim C² = 4`.  The quotient-tensor bound then forces both corner
annihilators to have dimension four.
-/

open Zpd.Dim7

namespace ZpdNonnil

variable {K : Type*} [Field K]

/-- The numerical corner data in the `r = 6` case. -/
theorem dimC_eq_six_corner_dims (A : Alg7 K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6) :
    Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.X (K := K) e) = 0 ∧
    Module.finrank K (ZpdPeirce.Y (K := K) e) = 0 ∧
    Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4 ∧
    Module.finrank K (ZpdPeirce.LC (K := K) e) = 4 ∧
    Module.finrank K (ZpdPeirce.RC (K := K) e) = 4 := by
  obtain ⟨ha, hb, hc⟩ := dimC_eq_six_dims A e he hr hne
  have hC2YX_add := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  rw [hr] at hC2YX_add
  have hYX := YX_eq_bot_of_finrank_X_zero A e hb
  have hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4 := by
    have hsup : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e =
        ZpdPeirce.C2 (K := K) e := by rw [hYX, sup_bot_eq]
    rw [hsup] at hC2YX_add
    linarith
  have hLC_ge := finrank_LC_ge A e he (inDecompClass_finrank_AnnL hA)
  have hRC_ge := finrank_RC_ge A e he (inDecompClass_finrank_AnnR hA)
  rw [hb] at hLC_ge
  rw [hc] at hRC_ge
  simp only [Nat.sub_zero] at hLC_ge hRC_ge
  have hC2_le := finrank_C2_le_product A e
  rw [hr] at hC2_le
  have hfL2 : 6 - Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 2 := by
    apply Nat.sub_le_iff_le_add.mpr
    linarith
  have hfR2 : 6 - Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 2 := by
    apply Nat.sub_le_iff_le_add.mpr
    linarith
  have hLC_eq : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4 := by
    by_contra hneL
    have hL5 : 5 ≤ Module.finrank K (ZpdPeirce.LC (K := K) e) :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hLC_ge (Ne.symm hneL))
    have hfL1 : 6 - Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 1 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hmul : (6 - Module.finrank K (ZpdPeirce.LC (K := K) e)) *
        (6 - Module.finrank K (ZpdPeirce.RC (K := K) e)) ≤ 2 :=
      le_trans (Nat.mul_le_mul hfL1 hfR2) (by norm_num)
    linarith
  have hRC_eq : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4 := by
    by_contra hneR
    have hR5 : 5 ≤ Module.finrank K (ZpdPeirce.RC (K := K) e) :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hRC_ge (Ne.symm hneR))
    have hfR1 : 6 - Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 1 := by
      apply Nat.sub_le_iff_le_add.mpr
      linarith
    have hmul : (6 - Module.finrank K (ZpdPeirce.LC (K := K) e)) *
        (6 - Module.finrank K (ZpdPeirce.RC (K := K) e)) ≤ 2 :=
      le_trans (Nat.mul_le_mul hfL2 hfR1) (by norm_num)
    linarith
  exact ⟨ha, hb, hc, hC2dim, hLC_eq, hRC_eq⟩

end ZpdNonnil
