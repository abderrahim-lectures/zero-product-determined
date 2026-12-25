import Research.Zpd.Dim7GenNonnilCases


/-!
# Dimension triples in the `r = 3` and `r = 4` Peirce cases

The annihilator lower bounds and the quotient-tensor bound for `C²` force
the same numerical triples `(a,b,c) = (dim S,dim X,dim Y)` as in the paper.
-/

open Zpd.Dim7

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- The left annihilator bound gives `4 ≤ dim X + dim C`. -/
lemma four_le_finrank_X_add_C (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hL : 4 ≤ Module.finrank K (AnnL A)) :
    4 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) +
      Module.finrank K (ZpdPeirce.C (K := K) e) := by
  have hge := finrank_LC_ge A e he hL
  have hle : Module.finrank K (ZpdPeirce.LC (K := K) e) ≤
      Module.finrank K (ZpdPeirce.C (K := K) e) :=
    Submodule.finrank_mono inf_le_left
  have h := le_trans hge hle
  rw [Nat.sub_le_iff_le_add] at h
  linarith

/-- The right annihilator bound gives `4 ≤ dim Y + dim C`. -/
lemma four_le_finrank_Y_add_C (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hR : 4 ≤ Module.finrank K (AnnR A)) :
    4 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) +
      Module.finrank K (ZpdPeirce.C (K := K) e) := by
  have hge := finrank_RC_ge A e he hR
  have hle : Module.finrank K (ZpdPeirce.RC (K := K) e) ≤
      Module.finrank K (ZpdPeirce.C (K := K) e) :=
    Submodule.finrank_mono inf_le_left
  have h := le_trans hge hle
  rw [Nat.sub_le_iff_le_add] at h
  linarith

/-- If `dim C = 3`, the Peirce dimensions are one of
`(2,1,1)`, `(1,1,2)`, or `(1,2,1)`. -/
theorem dimC_eq_three_dims (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    (Module.finrank K (ZpdPeirce.S (K := K) e) = 2 ∧
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 ∧
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1) ∨
    (Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
      Module.finrank K (ZpdPeirce.X (K := K) e) = 1 ∧
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 2) ∨
    (Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
      Module.finrank K (ZpdPeirce.X (K := K) e) = 2 ∧
      Module.finrank K (ZpdPeirce.Y (K := K) e) = 1) := by
  have hsum := finrank_peirce_eq_seven A e he
  rw [hr] at hsum
  have ha1 := finrank_S_ge_one A e he hne
  have hX4 := four_le_finrank_X_add_C A e he (inDecompClass_finrank_AnnL hA)
  have hY4 := four_le_finrank_Y_add_C A e he (inDecompClass_finrank_AnnR hA)
  rw [hr] at hX4 hY4
  have hb1 : 1 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) := by linarith
  have hc1 : 1 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) := by linarith
  by_cases ha : Module.finrank K (ZpdPeirce.S (K := K) e) = 1
  · by_cases hb : Module.finrank K (ZpdPeirce.X (K := K) e) = 1
    · exact Or.inr (Or.inl ⟨ha, hb, by linarith⟩)
    · apply Or.inr
      apply Or.inr
      have hbge : 2 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hb1 (Ne.symm hb))
      have hb2 : Module.finrank K (ZpdPeirce.X (K := K) e) = 2 := by
        linarith
      exact ⟨by linarith, hb2, by linarith⟩
  · apply Or.inl
    have hage : 2 ≤ Module.finrank K (ZpdPeirce.S (K := K) e) :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ha1 (Ne.symm ha))
    have ha2 : Module.finrank K (ZpdPeirce.S (K := K) e) = 2 := by
      linarith
    exact ⟨ha2, by linarith, by linarith⟩

/-- If `dim C = 4`, all three remaining Peirce components are lines.
If `X = 0`, then `YX = 0` and `L_C = C`; the quotient bound therefore gives
`C² = 0`, contradicting `dim (C² + YX) = 2`.  The case `Y = 0` is symmetric. -/
theorem dimC_eq_four_dims (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.X (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 := by
  have hsum := finrank_peirce_eq_seven A e he
  rw [hr] at hsum
  have ha1 := finrank_S_ge_one A e he hne
  have hC2YX_add := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  rw [hr] at hC2YX_add
  have hC2_le := finrank_C2_le_product A e
  rw [hr] at hC2_le
  have hbne : Module.finrank K (ZpdPeirce.X (K := K) e) ≠ 0 := by
    intro hb0
    have hYX := YX_eq_bot_of_finrank_X_zero A e hb0
    have hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 2 := by
      have hsup : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e =
          ZpdPeirce.C2 (K := K) e := by rw [hYX, sup_bot_eq]
      rw [hsup] at hC2YX_add
      linarith
    have hLC_ge := finrank_LC_ge A e he (inDecompClass_finrank_AnnL hA)
    rw [hb0] at hLC_ge
    simp only [Nat.sub_zero] at hLC_ge
    have hLC_le : Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 4 := by
      have h := Submodule.finrank_mono (inf_le_left :
        ZpdPeirce.LC (K := K) e ≤ ZpdPeirce.C (K := K) e)
      rw [hr] at h
      exact h
    have hLC_eq : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4 :=
      le_antisymm hLC_le hLC_ge
    rw [hLC_eq] at hC2_le
    simp only [Nat.sub_self, Nat.zero_mul] at hC2_le
    linarith
  have hcne : Module.finrank K (ZpdPeirce.Y (K := K) e) ≠ 0 := by
    intro hc0
    have hYX := YX_eq_bot_of_finrank_Y_zero A e hc0
    have hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 2 := by
      have hsup : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e =
          ZpdPeirce.C2 (K := K) e := by rw [hYX, sup_bot_eq]
      rw [hsup] at hC2YX_add
      linarith
    have hRC_ge := finrank_RC_ge A e he (inDecompClass_finrank_AnnR hA)
    rw [hc0] at hRC_ge
    simp only [Nat.sub_zero] at hRC_ge
    have hRC_le : Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 4 := by
      have h := Submodule.finrank_mono (inf_le_left :
        ZpdPeirce.RC (K := K) e ≤ ZpdPeirce.C (K := K) e)
      rw [hr] at h
      exact h
    have hRC_eq : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4 :=
      le_antisymm hRC_le hRC_ge
    rw [hRC_eq] at hC2_le
    simp only [Nat.sub_self, Nat.mul_zero] at hC2_le
    linarith
  have hb1 : 1 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) :=
    Nat.pos_of_ne_zero hbne
  have hc1 : 1 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) :=
    Nat.pos_of_ne_zero hcne
  have ha : Module.finrank K (ZpdPeirce.S (K := K) e) = 1 := by linarith
  have hb : Module.finrank K (ZpdPeirce.X (K := K) e) = 1 := by linarith
  have hc : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 := by linarith
  exact ⟨ha, hb, hc⟩

end ZpdGenNonnil
