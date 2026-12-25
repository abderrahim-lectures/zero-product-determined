import Research.Zpd.Dim7GenNonnilR3Common


/-!
# The `r = 3` cases `(2,1,1)` and `(1,2,1)` of `thm:nonnilpotent`

The file proves the structural Peirce reductions and normalized Peirce bases
for the two dimension triples not covered by the `(1,1,2)` case, and then
identifies the resulting algebras with `R3a`, `R3d`, and `R3c`.
-/

open LinearMap
open FiniteDimensional
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-! ## Small coordinate helpers -/

lemma fin2_coords {V : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V) (v : V) :
    v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
  have h := b.sum_repr v
  rw [Fin.sum_univ_two] at h
  exact h.symm

lemma exists_mul_ne_zero_of_mulSpan_ne_bot {A : Type*} [NonUnitalRing A] [Module K A]
    {U V : Submodule K A} (h : ZpdPeirce.mulSpan (K := K) U V ≠ ⊥) :
    ∃ u v : A, u ∈ U ∧ v ∈ V ∧ u * v ≠ 0 := by
  by_contra hn
  have hall : ∀ u v : A, u ∈ U → v ∈ V → u * v = 0 := by
    intro u v hu hv
    by_contra huv
    exact hn ⟨u, v, hu, hv, huv⟩
  apply h
  rw [ZpdPeirce.mulSpan]
  apply le_antisymm ?_ bot_le
  rw [Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [hall u v hu hv]
  exact Submodule.zero_mem _

/-! ## Peirce reductions -/

/-- In the `(2,1,1,3)` case, the annihilator bounds fill all four Peirce
annihilator corners and force `C² = 0`, `dim YX = 1`. -/
theorem r3_211_peirce_structure (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1) :
    ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e ∧
    ZpdPeirce.Cl (K := K) e = ZpdPeirce.C (K := K) e ∧
    ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e ∧
    ZpdPeirce.Cr (K := K) e = ZpdPeirce.C (K := K) e ∧
    ZpdPeirce.C2 (K := K) e = ⊥ ∧
    Module.finrank K (ZpdPeirce.YX (K := K) e) = 1 := by
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  have hL4 : 4 ≤ Module.finrank K (Zpd.AnnL K (AlgCarrier A)) := by
    rw [finrank_annL_carrier]
    exact inDecompClass_finrank_AnnL hA
  have hsup_le : Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔
      ZpdPeirce.Cl (K := K) e) ≤
      Module.finrank K (ZpdPeirce.Xl (K := K) e) +
        Module.finrank K (ZpdPeirce.Cl (K := K) e) :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have hXl_le : Module.finrank K (ZpdPeirce.Xl (K := K) e) ≤ 1 := by
    rw [← hX]
    exact Submodule.finrank_mono (ZpdPeirce.Xl_le_X e)
  have hCl_le : Module.finrank K (ZpdPeirce.Cl (K := K) e) ≤ 3 := by
    rw [← hr]
    exact Submodule.finrank_mono (ZpdPeirce.Cl_le_C e)
  have hL_decomp : Module.finrank K (Zpd.AnnL K (AlgCarrier A)) =
      Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔ ZpdPeirce.Cl (K := K) e) := by
    rw [ZpdPeirce.annL_eq e he]
  have hXl_dim : Module.finrank K (ZpdPeirce.Xl (K := K) e) = 1 := by
    rw [hL_decomp] at hL4
    linarith
  have hCl_dim : Module.finrank K (ZpdPeirce.Cl (K := K) e) = 3 := by
    rw [hL_decomp] at hL4
    linarith
  have hXl : ZpdPeirce.Xl (K := K) e = X :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Xl_le_X e) (by rw [hXl_dim, hX])
  have hCl : ZpdPeirce.Cl (K := K) e = C :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cl_le_C e) (by rw [hCl_dim, hr])
  have hCC : ∀ c d : AlgCarrier A, c ∈ C → d ∈ C → c * d = 0 := by
    intro c d hc hd
    have hc' : c ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact hc
    exact (mem_Cl_imp A e hc').2.2 d hd
  have hC2 : ZpdPeirce.C2 (K := K) e = ⊥ := by
    rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
    apply le_antisymm ?_ bot_le
    rw [Submodule.span_le]
    rintro z ⟨c, hc, d, hd, rfl⟩
    rw [hCC c d hc hd]
    exact Submodule.zero_mem _
  have hYr : ZpdPeirce.Yr (K := K) e = Y := by
    apply le_antisymm (ZpdPeirce.Yr_le_Y e) ?_
    intro y hy
    rw [ZpdPeirce.Yr, Submodule.mem_inf, Submodule.mem_inf]
    refine ⟨⟨hy, ?_⟩, ?_⟩
    · intro x hx
      have hx' : x ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact hx
      exact (mem_Xl_imp A e hx').2.1 y hy
    · intro c hc
      have hc' : c ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact hc
      exact (mem_Cl_imp A e hc').2.1 y hy
  have hCr : ZpdPeirce.Cr (K := K) e = C := by
    apply le_antisymm (ZpdPeirce.Cr_le_C e) ?_
    intro c hc
    rw [ZpdPeirce.Cr, Submodule.mem_inf, Submodule.mem_inf]
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · intro x hx
      have hx' : x ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact hx
      exact (mem_Xl_imp A e hx').2.2 c hc
    · intro d hd
      exact hCC d c hd hc
  have hadd := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  rw [hr, hC2, bot_sup_eq] at hadd
  have hYXdim : Module.finrank K (ZpdPeirce.YX (K := K) e) = 1 := by linarith
  exact ⟨hXl, hCl, hYr, hCr, hC2, hYXdim⟩

/-- Symmetric reduction in the `(1,2,1,3)` case: the right annihilator
bounds fill `Y_r` and `C_r`, force `C² = 0`, and `dim YX = 1`. -/
theorem r3_121_peirce_structure (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1) :
    ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e ∧
    ZpdPeirce.Cr (K := K) e = ZpdPeirce.C (K := K) e ∧
    ZpdPeirce.C2 (K := K) e = ⊥ ∧
    Module.finrank K (ZpdPeirce.YX (K := K) e) = 1 := by
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  have hR4 : 4 ≤ Module.finrank K (Zpd.AnnR K (AlgCarrier A)) := by
    rw [finrank_annR_carrier]
    exact inDecompClass_finrank_AnnR hA
  have hsup_le : Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔
      ZpdPeirce.Cr (K := K) e) ≤
      Module.finrank K (ZpdPeirce.Yr (K := K) e) +
        Module.finrank K (ZpdPeirce.Cr (K := K) e) :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have hYr_le : Module.finrank K (ZpdPeirce.Yr (K := K) e) ≤ 1 := by
    rw [← hY]
    exact Submodule.finrank_mono (ZpdPeirce.Yr_le_Y e)
  have hCr_le : Module.finrank K (ZpdPeirce.Cr (K := K) e) ≤ 3 := by
    rw [← hr]
    exact Submodule.finrank_mono (ZpdPeirce.Cr_le_C e)
  have hR_decomp : Module.finrank K (Zpd.AnnR K (AlgCarrier A)) =
      Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔ ZpdPeirce.Cr (K := K) e) := by
    rw [ZpdPeirce.annR_eq e he]
  have hYr_dim : Module.finrank K (ZpdPeirce.Yr (K := K) e) = 1 := by
    rw [hR_decomp] at hR4
    linarith
  have hCr_dim : Module.finrank K (ZpdPeirce.Cr (K := K) e) = 3 := by
    rw [hR_decomp] at hR4
    linarith
  have hYr : ZpdPeirce.Yr (K := K) e = Y :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Yr_le_Y e) (by rw [hYr_dim, hY])
  have hCr : ZpdPeirce.Cr (K := K) e = C :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cr_le_C e) (by rw [hCr_dim, hr])
  have hCC : ∀ c d : AlgCarrier A, c ∈ C → d ∈ C → d * c = 0 := by
    intro c d hc hd
    have hc' : c ∈ ZpdPeirce.Cr (K := K) e := by rw [hCr]; exact hc
    exact (mem_Cr_imp A e hc').2.2 d hd
  have hC2 : ZpdPeirce.C2 (K := K) e = ⊥ := by
    rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
    apply le_antisymm ?_ bot_le
    rw [Submodule.span_le]
    rintro z ⟨c, hc, d, hd, rfl⟩
    exact hCC d c hd hc
  have hadd := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
    (inDecompClass_finrank_A2 hA)
  rw [hr, hC2, bot_sup_eq] at hadd
  have hYXdim : Module.finrank K (ZpdPeirce.YX (K := K) e) = 1 := by linarith
  exact ⟨hYr, hCr, hC2, hYXdim⟩

/-! ## Normalized bases in the `(2,1,1,3)` case -/

theorem r3_211_normalized_bases (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 2)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    ∃ (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
      (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
      (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
      (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e))
      (lam : K),
      (bS 0 : AlgCarrier A) = e ∧
      (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
        lam • (bS 1 : AlgCarrier A) ∧
      (bS 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0 ∧
      (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) = 0 ∧
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) =
        (bC 0 : AlgCarrier A) ∧
      (bC 0 : AlgCarrier A) ≠ 0 := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨hXl, hCl, hYr, hCr, hC2, hYXdim⟩ :=
    r3_211_peirce_structure A e he hA hr hX
  have hYX_ne : ZpdPeirce.YX (K := K) e ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank K (ZpdPeirce.YX (K := K) e) = 0 :=
      (Submodule.finrank_eq_zero).mpr hbot
    rw [hYXdim] at hzero
    exact Nat.zero_ne_one hzero.symm
  obtain ⟨y, x, hyY, hxX, hxy⟩ :=
    exists_mul_ne_zero_of_mulSpan_ne_bot (K := K) hYX_ne
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hxy
    exact hxy rfl
  let xX : X := ⟨x, hxX⟩
  have hxX_ne : xX ≠ 0 := by
    intro h0
    exact hx_ne (congrArg Subtype.val h0)
  let bX : Module.Basis (Fin 1) K X :=
    basisSingleton (Fin 1) (K := K) hX xX hxX_ne
  have hbX0 : (bX 0 : AlgCarrier A) = x := by
    simp [bX, xX]
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hxy
    exact hxy rfl
  let yY : Y := ⟨y, hyY⟩
  have hyY_ne : yY ≠ 0 := by
    intro h0
    exact hy_ne (congrArg Subtype.val h0)
  let bY : Module.Basis (Fin 1) K Y :=
    basisSingleton (Fin 1) (K := K) hY yY hyY_ne
  have hbY0 : (bY 0 : AlgCarrier A) = y := by
    simp [bY, yY]
  have hw_ne : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ≠ 0 := by
    simpa [hbY0, hbX0] using hxy
  -- basis of `S` starting with `e`
  have heS : e ∈ S := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have heS_ne : (⟨e, heS⟩ : S) ≠ 0 := by
    intro h0
    exact hne (congrArg Subtype.val h0)
  let bS0 : Module.Basis (Fin 2) K S :=
    basisFin2WithFirst (K := K) hS ⟨e, heS⟩ heS_ne
  have hbS0_0 : (bS0 0 : AlgCarrier A) = e :=
    congrArg Subtype.val (basisFin2WithFirst_zero (K := K) hS
      (⟨e, heS⟩ : S) heS_ne)
  -- remove from the second basis vector its `X`-component
  have haX_mem : (bS0 1 : AlgCarrier A) * x ∈ X :=
    ZpdPeirce.mul_mem_X_of_mem_S_of_mem_X he (bS0 1).2 hxX
  let aX : X := ⟨(bS0 1 : AlgCarrier A) * x, haX_mem⟩
  obtain ⟨α, hαX⟩ := exists_smul_of_basis_fin1 (K := K) bX aX
  have hα_apply : (bS0 1 : AlgCarrier A) * x = α • x := by
    have h := congrArg Subtype.val hαX
    simpa [aX, hbX0] using h
  let bS : Module.Basis (Fin 2) K S := basisFin2Shear (K := K) hS bS0 α
  have hbS0 : (bS 0 : AlgCarrier A) = e :=
    (congrArg Subtype.val (basisFin2Shear_zero (K := K) hS bS0 α)).trans hbS0_0
  have hbS1 : (bS 1 : AlgCarrier A) =
      (bS0 1 : AlgCarrier A) - α • e := by
    have h := congrArg Subtype.val (basisFin2Shear_one (K := K) hS bS0 α)
    simpa only [Submodule.coe_sub, Submodule.coe_smul, hbS0_0] using h
  have hbS1_mul_X : (bS 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0 := by
    rw [hbS1, hbX0, sub_mul, hα_apply, smul_mul_assoc]
    have hex : e * x = x := ((ZpdPeirce.mem_X_iff he x).mp hxX).1
    rw [hex, sub_self]
  have hY_mul_bS1 : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) = 0 := by
    have hmem : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) ∈ Y :=
      ZpdPeirce.mul_mem_Y_of_mem_Y_of_mem_S he (bY 0).2 (bS 1).2
    obtain ⟨β, hβY⟩ := exists_smul_of_basis_fin1 (K := K) bY
      ⟨(bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A), hmem⟩
    have hβ_apply : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
        β • y := by
      have h := congrArg Subtype.val hβY
      simpa [hbY0] using h
    have hassoc : ((bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A)) *
        (bX 0 : AlgCarrier A) = 0 := by
      rw [mul_assoc, hbS1_mul_X, mul_zero]
    have hβ' : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
        β • (bY 0 : AlgCarrier A) := by
      simpa [hbY0] using hβ_apply
    have hβw : β • ((bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A)) = 0 := by
      calc
        β • ((bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A))
            = (β • (bY 0 : AlgCarrier A)) * (bX 0 : AlgCarrier A) := by
                rw [smul_mul_assoc]
        _ = ((bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A)) *
              (bX 0 : AlgCarrier A) := by rw [← hβ']
        _ = 0 := hassoc
    have hβ0 : β = 0 := (smul_eq_zero.mp hβw).resolve_right hw_ne
    rw [hβ_apply, hβ0, zero_smul]
  -- square of the normalized second `S` vector
  have hsqS : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) ∈ S :=
    ZpdPeirce.mul_mem_S_of_mem_S_of_mem_S he (bS 1).2 (bS 1).2
  let vSq : S := ⟨(bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A), hsqS⟩
  let μ : K := bS.repr vSq 0
  let lam : K := bS.repr vSq 1
  have hsq_decomp : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
      μ • (bS 0 : AlgCarrier A) + lam • (bS 1 : AlgCarrier A) := by
    have h := congrArg Subtype.val (fin2_coords (K := K) bS vSq)
    simpa [μ, lam, vSq] using h
  have hS1_mul_x : (bS 1 : AlgCarrier A) * x = 0 := by
    simpa [hbX0] using hbS1_mul_X
  have hμx : μ • x = 0 := by
    have hassoc : ((bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A)) * x = 0 := by
      rw [mul_assoc, hS1_mul_x, mul_zero]
    have hex : e * x = x := ((ZpdPeirce.mem_X_iff he x).mp hxX).1
    rw [hsq_decomp, add_mul, smul_mul_assoc, smul_mul_assoc, hbS0, hex,
      hS1_mul_x, smul_zero, add_zero] at hassoc
    exact hassoc
  have hμ0 : μ = 0 := (smul_eq_zero.mp hμx).resolve_right hx_ne
  have hsq : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
      lam • (bS 1 : AlgCarrier A) := by
    rw [hsq_decomp, hμ0, zero_smul, zero_add]
  -- basis of `C` starting with `y * x`
  have hwC : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ∈ C :=
    ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he (bY 0).2 (bX 0).2
  let wC : C := ⟨(bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A), hwC⟩
  have hwC_ne : wC ≠ 0 := by
    intro h0
    exact hw_ne (congrArg Subtype.val h0)
  let bC : Module.Basis (Fin 3) K C :=
    basisFin3WithFirst (K := K) hr wC hwC_ne
  have hbC0 : (bC 0 : AlgCarrier A) =
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) :=
    congrArg Subtype.val (basisFin3WithFirst_zero (K := K) hr wC hwC_ne)
  have hbC_ne : (bC 0 : AlgCarrier A) ≠ 0 := by
    rwa [hbC0]
  exact ⟨bS, bX, bY, bC, lam, hbS0, hsq, hbS1_mul_X, hY_mul_bS1, hbC0.symm,
    hbC_ne⟩

/-! ## Normalized bases in the `(1,2,1,3)` case -/

theorem r3_121_normalized_bases (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 1)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 2)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    ∃ (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
      (bX : Module.Basis (Fin 2) K (ZpdPeirce.X (K := K) e))
      (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
      (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e)),
      (bS 0 : AlgCarrier A) = e ∧
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) =
        (bC 0 : AlgCarrier A) ∧
      (bC 0 : AlgCarrier A) ≠ 0 ∧
      (bY 0 : AlgCarrier A) * (bX 1 : AlgCarrier A) = 0 := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨hYr, hCr, hC2, hYXdim⟩ := r3_121_peirce_structure A e he hA hr hY
  have hYX_ne : ZpdPeirce.YX (K := K) e ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank K (ZpdPeirce.YX (K := K) e) = 0 :=
      (Submodule.finrank_eq_zero).mpr hbot
    rw [hYXdim] at hzero
    exact Nat.zero_ne_one hzero.symm
  obtain ⟨y, x, hyY, hxX, hxy⟩ :=
    exists_mul_ne_zero_of_mulSpan_ne_bot (K := K) hYX_ne
  let yY : Y := ⟨y, hyY⟩
  have hyY_ne : yY ≠ 0 := by
    intro h0
    have hy0 : y = 0 := congrArg Subtype.val h0
    rw [hy0, zero_mul] at hxy
    exact hxy rfl
  let bY : Module.Basis (Fin 1) K Y :=
    basisSingleton (Fin 1) (K := K) hY yY hyY_ne
  have hbY0 : (bY 0 : AlgCarrier A) = y := by
    simp [bY, yY]
  let xX : X := ⟨x, hxX⟩
  have hbYx_ne : (bY 0 : AlgCarrier A) * (xX : AlgCarrier A) ≠ 0 := by
    simpa [hbY0, xX] using hxy
  -- the map `X → YX`, `u ↦ y * u`, has one-dimensional range
  let φ : X →ₗ[K] AlgCarrier A := (LinearMap.mulLeft K y).comp X.subtype
  have hφ_apply (u : X) : φ u = y * (u : AlgCarrier A) := rfl
  have hrange_le : LinearMap.range φ ≤ ZpdPeirce.YX (K := K) e := by
    rintro z ⟨u, rfl⟩
    exact ZpdPeirce.mul_mem_mulSpan hyY u.2
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    have hm : φ xX ∈ LinearMap.range φ := LinearMap.mem_range_self φ xX
    rw [hbot, Submodule.mem_bot] at hm
    have hzero : y * x = 0 := by
      have h := hφ_apply xX
      rw [h] at hm
      simpa [xX] using hm
    exact hxy hzero
  have hrange_le_one : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    have h := Submodule.finrank_mono hrange_le
    rw [hYXdim] at h
    exact h
  have hrange_pos : 1 ≤ Module.finrank K (LinearMap.range φ) :=
    Submodule.one_le_finrank_iff.mpr hrange_ne
  have hrange_dim : Module.finrank K (LinearMap.range φ) = 1 :=
    le_antisymm hrange_le_one hrange_pos
  have hkerdim : Module.finrank K (LinearMap.ker φ) = 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_dim, hX] at hrank
    linarith
  let bk : Module.Basis (Fin 1) K (LinearMap.ker φ) :=
    Module.finBasisOfFinrankEq K (LinearMap.ker φ) hkerdim
  let x1X : X := (bk 0 : LinearMap.ker φ).1
  have hx1_ne : x1X ≠ 0 := by
    intro hzero
    have hbk0 : (bk 0 : LinearMap.ker φ) = 0 := by
      apply Subtype.ext
      exact hzero
    exact Module.Basis.ne_zero bk 0 hbk0
  have hx1_kernel : φ x1X = 0 := (bk 0 : LinearMap.ker φ).2
  have hx1_mul : y * (x1X : AlgCarrier A) = 0 := by
    have h := hx1_kernel
    rwa [hφ_apply] at h
  have hnot_smul : ∀ c : K, c • x1X ≠ xX := by
    intro c hc
    have hφc : φ (c • x1X) = 0 := by
      rw [map_smul, hx1_kernel, smul_zero]
    have hφx : φ xX = y * x := by
      simpa [xX] using hφ_apply xX
    have hc' := congrArg φ hc
    rw [hφc, hφx] at hc'
    exact hxy hc'.symm
  have hlin : LinearIndependent K ![xX, x1X] :=
    linearIndependent_fin2_of_not_smul (K := K) xX x1X hx1_ne hnot_smul
  let bX : Module.Basis (Fin 2) K X :=
    basisOfLinearIndependentOfCardEqFinrank (K := K) (V := X)
      (b := ![xX, x1X]) hlin (by rw [Fintype.card_fin, hX])
  have hbX0 : (bX 0 : X) = xX := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![xX, x1X]) hlin _) 0 = xX
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]
  have hbX1 : (bX 1 : X) = x1X := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![xX, x1X]) hlin _) 1 = x1X
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hYX_eq : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ≠ 0 := by
    simpa [hbX0] using hbYx_ne
  have hYX1_zero : (bY 0 : AlgCarrier A) * (bX 1 : AlgCarrier A) = 0 := by
    rw [hbY0, hbX1, ← hφ_apply]
    exact hx1_kernel
  -- basis of `S`
  have heS : e ∈ S := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have heS_ne : (⟨e, heS⟩ : S) ≠ 0 := by
    intro h0
    exact hne (congrArg Subtype.val h0)
  let bS : Module.Basis (Fin 1) K S :=
    basisSingleton (Fin 1) (K := K) hS ⟨e, heS⟩ heS_ne
  have hbS0 : (bS 0 : AlgCarrier A) = e := by
    simp [bS]
  -- basis of `C` starting with `y * x`
  have hwC : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) ∈ C :=
    ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he (bY 0).2 (bX 0).2
  let wC : C := ⟨(bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A), hwC⟩
  have hwC_ne : wC ≠ 0 := by
    intro h0
    exact hYX_eq (congrArg Subtype.val h0)
  let bC : Module.Basis (Fin 3) K C :=
    basisFin3WithFirst (K := K) hr wC hwC_ne
  have hbC0 : (bC 0 : AlgCarrier A) =
      (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) :=
    congrArg Subtype.val (basisFin3WithFirst_zero (K := K) hr wC hwC_ne)
  have hbC_ne : (bC 0 : AlgCarrier A) ≠ 0 := by
    rwa [hbC0]
  exact ⟨bS, bX, bY, bC, hbS0, hbC0.symm, hbC_ne, hYX1_zero⟩

end ZpdGenNonnil
