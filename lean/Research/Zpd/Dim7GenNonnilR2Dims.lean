import Research.Zpd.Dim7GenNonnilBase
import Research.Zpd.Dim7GenNonnilBound


/-!
# The `r = 2` case of `thm:nonnilpotent`: the class `R_2`

If `e` is a nonzero idempotent of `A` with `dim C = 2` (where
`C = (1-e)A(1-e)` in the Peirce decomposition), then `A` is isomorphic to
the explicit model `R_2`.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-! ## Elementary consequences of `InDecompClass` -/

lemma inDecompClass_finrank_A2 {A : Alg7Gen K} (h : InDecompClass A) :
    Module.finrank K (A2 A) = 5 := h.1

lemma inDecompClass_finrank_AnnL {A : Alg7Gen K} (h : InDecompClass A) :
    4 ≤ Module.finrank K (AnnL A) := by
  rcases h.2 with ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hX
  rw [finrank_V7, hX1] at hsum
  have hX0dim : Module.finrank K X0 = 4 := by linarith
  calc 4 = Module.finrank K X0 := hX0dim.symm
    _ ≤ Module.finrank K (AnnL A) := Submodule.finrank_mono hX0

lemma inDecompClass_finrank_AnnR {A : Alg7Gen K} (h : InDecompClass A) :
    4 ≤ Module.finrank K (AnnR A) := by
  rcases h.2 with ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hY
  rw [finrank_V7, hY1] at hsum
  have hY0dim : Module.finrank K Y0 = 4 := by linarith
  calc 4 = Module.finrank K Y0 := hY0dim.symm
    _ ≤ Module.finrank K (AnnR A) := Submodule.finrank_mono hY0

lemma finrank_S_ge_one (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e) (hne : e ≠ 0) :
    1 ≤ Module.finrank K (ZpdPeirce.S (K := K) e) := by
  have hmem : e ∈ ZpdPeirce.S (K := K) e :=
    (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hle : Submodule.span K {e} ≤ ZpdPeirce.S (K := K) e := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hmem
  have h1 : Module.finrank K (Submodule.span K {e}) = 1 := by
    simpa using finrank_span_singleton (K := K) (v := e) hne
  calc 1 = Module.finrank K (Submodule.span K {e}) := h1.symm
    _ ≤ Module.finrank K (ZpdPeirce.S (K := K) e) := Submodule.finrank_mono hle

lemma finrank_C_ge_two (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e)
    (hA : InDecompClass A) :
    2 ≤ Module.finrank K (ZpdPeirce.C (K := K) e) := by
  have h := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  linarith

lemma finrank_C_le_six (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e) (hne : e ≠ 0) :
    Module.finrank K (ZpdPeirce.C (K := K) e) ≤ 6 := by
  have hsum := finrank_peirce_eq_seven A e he
  have ha := finrank_S_ge_one A e he hne
  have hb : 0 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) := Nat.zero_le _
  have hc : 0 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) := Nat.zero_le _
  linarith

/-! ## Extraction of product vanishings from the Peirce annihilator data -/

section PeirceProducts

variable (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e)

lemma mem_Xl_imp {x : AlgCarrier A} (hx : x ∈ ZpdPeirce.Xl (K := K) e) :
    x ∈ ZpdPeirce.X (K := K) e ∧
      (∀ y ∈ ZpdPeirce.Y (K := K) e, x * y = 0) ∧
      (∀ c ∈ ZpdPeirce.C (K := K) e, x * c = 0) := by
  rw [ZpdPeirce.Xl, Submodule.mem_inf, Submodule.mem_inf, ZpdPeirce.annLWithin,
    ZpdPeirce.annLWithin] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

lemma mem_Cl_imp {c : AlgCarrier A} (hc : c ∈ ZpdPeirce.Cl (K := K) e) :
    c ∈ ZpdPeirce.C (K := K) e ∧
      (∀ y ∈ ZpdPeirce.Y (K := K) e, c * y = 0) ∧
      (∀ c' ∈ ZpdPeirce.C (K := K) e, c * c' = 0) := by
  rw [ZpdPeirce.Cl, Submodule.mem_inf, Submodule.mem_inf, ZpdPeirce.annLWithin,
    ZpdPeirce.annLWithin] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

lemma mem_Yr_imp {y : AlgCarrier A} (hy : y ∈ ZpdPeirce.Yr (K := K) e) :
    y ∈ ZpdPeirce.Y (K := K) e ∧
      (∀ x ∈ ZpdPeirce.X (K := K) e, x * y = 0) ∧
      (∀ c ∈ ZpdPeirce.C (K := K) e, c * y = 0) := by
  rw [ZpdPeirce.Yr, Submodule.mem_inf, Submodule.mem_inf, ZpdPeirce.annRWithin,
    ZpdPeirce.annRWithin] at hy
  exact ⟨hy.1.1, hy.1.2, hy.2⟩

lemma mem_Cr_imp {c : AlgCarrier A} (hc : c ∈ ZpdPeirce.Cr (K := K) e) :
    c ∈ ZpdPeirce.C (K := K) e ∧
      (∀ x ∈ ZpdPeirce.X (K := K) e, x * c = 0) ∧
      (∀ c' ∈ ZpdPeirce.C (K := K) e, c' * c = 0) := by
  rw [ZpdPeirce.Cr, Submodule.mem_inf, Submodule.mem_inf, ZpdPeirce.annRWithin,
    ZpdPeirce.annRWithin] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

lemma mul_eq_zero_of_mem_C2_bot
    (hC2 : ZpdPeirce.C2 (K := K) e = ⊥)
    {c c' : AlgCarrier A} (hc : c ∈ ZpdPeirce.C (K := K) e)
    (hc' : c' ∈ ZpdPeirce.C (K := K) e) : c * c' = 0 := by
  have hmem : c * c' ∈ ZpdPeirce.C2 (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan (U := ZpdPeirce.C (K := K) e)
      (V := ZpdPeirce.C (K := K) e) hc hc'
  rw [hC2] at hmem
  simpa using hmem

lemma mul_eq_zero_of_mem_YX_bot
    (hYX : ZpdPeirce.YX (K := K) e = ⊥)
    {y x : AlgCarrier A} (hy : y ∈ ZpdPeirce.Y (K := K) e)
    (hx : x ∈ ZpdPeirce.X (K := K) e) : y * x = 0 := by
  have hmem : y * x ∈ ZpdPeirce.YX (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan (U := ZpdPeirce.Y (K := K) e)
      (V := ZpdPeirce.X (K := K) e) hy hx
  rw [hYX] at hmem
  simpa using hmem

end PeirceProducts

lemma R2_peirce_structure (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    Module.finrank K (ZpdPeirce.X (K := K) e) = 2 ∧
    Module.finrank K (ZpdPeirce.Y (K := K) e) = 2 ∧
    Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
    ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e ∧
    ZpdPeirce.Cl (K := K) e = ZpdPeirce.C (K := K) e ∧
    ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e ∧
    ZpdPeirce.Cr (K := K) e = ZpdPeirce.C (K := K) e ∧
    ZpdPeirce.C2 (K := K) e = ⊥ ∧
    ZpdPeirce.YX (K := K) e = ⊥ := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  -- dimension count
  have hsum : Module.finrank K S + Module.finrank K X +
      Module.finrank K Y + Module.finrank K C = 7 :=
    finrank_peirce_eq_seven A e he
  have hC2YX_add : Module.finrank K ↥(ZpdPeirce.C2 (K := K) e ⊔
      ZpdPeirce.YX (K := K) e) + 2 = Module.finrank K C :=
    finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
      (inDecompClass_finrank_A2 hA)
  rw [hr] at hC2YX_add
  have hC2YX_zero : Module.finrank K ↥(ZpdPeirce.C2 (K := K) e ⊔
      ZpdPeirce.YX (K := K) e) = 0 := by linarith
  have hsup_bot : ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e = ⊥ :=
    (Submodule.finrank_eq_zero).mp hC2YX_zero
  have hC2_bot : ZpdPeirce.C2 (K := K) e = ⊥ := (sup_eq_bot_iff.mp hsup_bot).1
  have hYX_bot : ZpdPeirce.YX (K := K) e = ⊥ := (sup_eq_bot_iff.mp hsup_bot).2
  -- annihilator bounds give b, c ≥ 2
  have hAnnL4 : 4 ≤ Module.finrank K (AnnL A) := inDecompClass_finrank_AnnL hA
  have hAnnR4 : 4 ≤ Module.finrank K (AnnR A) := inDecompClass_finrank_AnnR hA
  have hLC_le_C : Module.finrank K (ZpdPeirce.LC (K := K) e) ≤
      Module.finrank K C := by
    apply Submodule.finrank_mono
    exact inf_le_left
  have hRC_le_C : Module.finrank K (ZpdPeirce.RC (K := K) e) ≤
      Module.finrank K C := by
    apply Submodule.finrank_mono
    exact inf_le_left
  have hAnnL_le : Module.finrank K (ZpdPeirce.X (K := K) e) +
      Module.finrank K (ZpdPeirce.LC (K := K) e) ≥ 4 := by
    have h1 : 4 ≤ Module.finrank K (Zpd.AnnL K (AlgCarrier A)) := by
      rw [finrank_annL_carrier]; exact hAnnL4
    exact le_trans h1 (finrank_annL_le_LC A e he)
  have hAnnR_le : Module.finrank K (ZpdPeirce.Y (K := K) e) +
      Module.finrank K (ZpdPeirce.RC (K := K) e) ≥ 4 := by
    have h1 : 4 ≤ Module.finrank K (Zpd.AnnR K (AlgCarrier A)) := by
      rw [finrank_annR_carrier]; exact hAnnR4
    exact le_trans h1 (finrank_annR_le_RC A e he)
  have hb_ge : 2 ≤ Module.finrank K X := by linarith
  have hc_ge : 2 ≤ Module.finrank K Y := by linarith
  have ha_ge : 1 ≤ Module.finrank K S := finrank_S_ge_one A e he hne
  have hb2 : Module.finrank K X = 2 := by linarith
  have hc2 : Module.finrank K Y = 2 := by linarith
  -- equality in the annihilator decomposition forces Xl = X, Cl = C, etc.
  have hAnnL_upper : Module.finrank K (Zpd.AnnL K (AlgCarrier A)) ≤ 4 := by
    rw [ZpdPeirce.annL_eq e he]
    have h1 : Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔
        ZpdPeirce.Cl (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Xl (K := K) e) +
          Module.finrank K (ZpdPeirce.Cl (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Xl (K := K) e) ≤
        Module.finrank K X := Submodule.finrank_mono (ZpdPeirce.Xl_le_X e)
    have h3 : Module.finrank K (ZpdPeirce.Cl (K := K) e) ≤
        Module.finrank K C := Submodule.finrank_mono (ZpdPeirce.Cl_le_C e)
    linarith
  have hAnnL_lower : 4 ≤ Module.finrank K (Zpd.AnnL K (AlgCarrier A)) := by
    rw [finrank_annL_carrier]; exact hAnnL4
  have hAnnL_eq_four : Module.finrank K (Zpd.AnnL K (AlgCarrier A)) = 4 := by linarith
  have hXl_dim : Module.finrank K (ZpdPeirce.Xl (K := K) e) = 2 := by
    rw [ZpdPeirce.annL_eq e he] at hAnnL_eq_four
    have h1 : Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔
        ZpdPeirce.Cl (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Xl (K := K) e) +
          Module.finrank K (ZpdPeirce.Cl (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Xl (K := K) e) ≤ 2 := by
      rw [← hb2]; exact Submodule.finrank_mono (ZpdPeirce.Xl_le_X e)
    have h3 : Module.finrank K (ZpdPeirce.Cl (K := K) e) ≤ 2 := by
      rw [← hr]; exact Submodule.finrank_mono (ZpdPeirce.Cl_le_C e)
    linarith
  have hCl_dim : Module.finrank K (ZpdPeirce.Cl (K := K) e) = 2 := by
    rw [ZpdPeirce.annL_eq e he] at hAnnL_eq_four
    have h1 : Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔
        ZpdPeirce.Cl (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Xl (K := K) e) +
          Module.finrank K (ZpdPeirce.Cl (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Xl (K := K) e) ≤ 2 := by
      rw [← hb2]; exact Submodule.finrank_mono (ZpdPeirce.Xl_le_X e)
    have h3 : Module.finrank K (ZpdPeirce.Cl (K := K) e) ≤ 2 := by
      rw [← hr]; exact Submodule.finrank_mono (ZpdPeirce.Cl_le_C e)
    linarith
  have hXl_eq : ZpdPeirce.Xl (K := K) e = X :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Xl_le_X e) (by rw [hXl_dim, hb2])
  have hCl_eq : ZpdPeirce.Cl (K := K) e = C :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cl_le_C e) (by rw [hCl_dim, hr])
  have hAnnR_upper : Module.finrank K (Zpd.AnnR K (AlgCarrier A)) ≤ 4 := by
    rw [ZpdPeirce.annR_eq e he]
    have h1 : Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔
        ZpdPeirce.Cr (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Yr (K := K) e) +
          Module.finrank K (ZpdPeirce.Cr (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Yr (K := K) e) ≤
        Module.finrank K Y := Submodule.finrank_mono (ZpdPeirce.Yr_le_Y e)
    have h3 : Module.finrank K (ZpdPeirce.Cr (K := K) e) ≤
        Module.finrank K C := Submodule.finrank_mono (ZpdPeirce.Cr_le_C e)
    linarith
  have hAnnR_lower : 4 ≤ Module.finrank K (Zpd.AnnR K (AlgCarrier A)) := by
    rw [finrank_annR_carrier]; exact hAnnR4
  have hAnnR_eq_four : Module.finrank K (Zpd.AnnR K (AlgCarrier A)) = 4 := by linarith
  have hYr_dim : Module.finrank K (ZpdPeirce.Yr (K := K) e) = 2 := by
    rw [ZpdPeirce.annR_eq e he] at hAnnR_eq_four
    have h1 : Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔
        ZpdPeirce.Cr (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Yr (K := K) e) +
          Module.finrank K (ZpdPeirce.Cr (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Yr (K := K) e) ≤ 2 := by
      rw [← hc2]; exact Submodule.finrank_mono (ZpdPeirce.Yr_le_Y e)
    have h3 : Module.finrank K (ZpdPeirce.Cr (K := K) e) ≤ 2 := by
      rw [← hr]; exact Submodule.finrank_mono (ZpdPeirce.Cr_le_C e)
    linarith
  have hCr_dim : Module.finrank K (ZpdPeirce.Cr (K := K) e) = 2 := by
    rw [ZpdPeirce.annR_eq e he] at hAnnR_eq_four
    have h1 : Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔
        ZpdPeirce.Cr (K := K) e) ≤
        Module.finrank K (ZpdPeirce.Yr (K := K) e) +
          Module.finrank K (ZpdPeirce.Cr (K := K) e) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : Module.finrank K (ZpdPeirce.Yr (K := K) e) ≤ 2 := by
      rw [← hc2]; exact Submodule.finrank_mono (ZpdPeirce.Yr_le_Y e)
    have h3 : Module.finrank K (ZpdPeirce.Cr (K := K) e) ≤ 2 := by
      rw [← hr]; exact Submodule.finrank_mono (ZpdPeirce.Cr_le_C e)
    linarith
  have hYr_eq : ZpdPeirce.Yr (K := K) e = Y :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Yr_le_Y e) (by rw [hYr_dim, hc2])
  have hCr_eq : ZpdPeirce.Cr (K := K) e = C :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cr_le_C e) (by rw [hCr_dim, hr])
  have ha1 : Module.finrank K S = 1 := by linarith
  exact ⟨hb2, hc2, ha1, hXl_eq, hCl_eq, hYr_eq, hCr_eq, hC2_bot, hYX_bot⟩

end ZpdGenNonnil
