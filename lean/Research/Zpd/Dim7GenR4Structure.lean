import Research.Zpd.Dim7GenNonnilDimensions
import Research.Zpd.Dim7GenNonnilBound


/-!
# The `r = 4` Peirce case: structure and rank-one multiplication on `C`
-/

open LinearMap
open scoped TensorProduct
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

section Generic

/-- The product space `U * V` has dimension at most `dim U * dim V`. -/
lemma finrank_mulSpan_le (A : Alg7Gen K) (U V : Submodule K (AlgCarrier A)) :
    Module.finrank K (ZpdPeirce.mulSpan (K := K) U V) ≤
      Module.finrank K U * Module.finrank K V := by
  let f : U →ₗ[K] V →ₗ[K] AlgCarrier A :=
    LinearMap.mk₂ K
      (fun u v => (u : AlgCarrier A) * (v : AlgCarrier A))
      (by
        intro u u' v
        change (((u + u' : U) : AlgCarrier A) * (v : AlgCarrier A)) =
          (u : AlgCarrier A) * (v : AlgCarrier A) + (u' : AlgCarrier A) * (v : AlgCarrier A)
        simp only [Submodule.coe_add, add_mul])
      (by
        intro c u v
        change (((c • u : U) : AlgCarrier A) * (v : AlgCarrier A)) =
          c • ((u : AlgCarrier A) * (v : AlgCarrier A))
        simp only [Submodule.coe_smul, smul_mul_assoc])
      (by
        intro u v v'
        change ((u : AlgCarrier A) * ((v + v' : V) : AlgCarrier A)) =
          (u : AlgCarrier A) * (v : AlgCarrier A) + (u : AlgCarrier A) * (v' : AlgCarrier A)
        simp only [Submodule.coe_add, mul_add])
      (by
        intro c u v
        change ((u : AlgCarrier A) * ((c • v : V) : AlgCarrier A)) =
          c • ((u : AlgCarrier A) * (v : AlgCarrier A))
        simp only [Submodule.coe_smul, mul_smul_comm])
  let g : U ⊗[K] V →ₗ[K] AlgCarrier A := TensorProduct.lift f
  have hle : ZpdPeirce.mulSpan (K := K) U V ≤ g.range := by
    rw [ZpdPeirce.mulSpan]
    apply Submodule.span_le.mpr
    rintro z ⟨u, hu, v, hv, rfl⟩
    refine ⟨(⟨u, hu⟩ : U) ⊗ₜ[K] (⟨v, hv⟩ : V), ?_⟩
    rw [TensorProduct.lift.tmul]
    rfl
  have h1 : Module.finrank K (ZpdPeirce.mulSpan (K := K) U V) ≤
      Module.finrank K g.range := Submodule.finrank_mono hle
  have h2 : Module.finrank K g.range ≤ Module.finrank K (U ⊗[K] V) :=
    LinearMap.finrank_range_le g
  have h3 : Module.finrank K (U ⊗[K] V) =
      Module.finrank K U * Module.finrank K V := Module.finrank_tensorProduct
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- If `p` is a nonzero linear functional, there is a vector on which it is `1`. -/
lemma exists_apply_eq_one_of_ne_zero {V : Type*} [AddCommGroup V] [Module K V]
    (p : V →ₗ[K] K) (hp : p ≠ 0) : ∃ u : V, p u = 1 := by
  have hx : ∃ x : V, p x ≠ 0 := by
    by_contra h
    apply hp
    ext x
    exact not_not.mp (not_exists.mp h x)
  obtain ⟨x, hx⟩ := hx
  refine ⟨(p x)⁻¹ • x, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

/-- A codimension-one submodule is the kernel of a nonzero functional. -/
lemma exists_ker_eq_of_finrank_add_one {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L : Submodule K V)
    (hL : Module.finrank K L + 1 = Module.finrank K V) :
    ∃ p : V →ₗ[K] K, p ≠ 0 ∧ LinearMap.ker p = L := by
  have hLt : L < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, finrank_top] at hL
    exact Nat.succ_ne_self _ hL
  obtain ⟨p, hp, hpL⟩ := Submodule.exists_le_ker_of_lt_top L hLt
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K) (V₁ := V) hp
  have hfin : Module.finrank K L = Module.finrank K (LinearMap.ker p) := by
    exact Nat.add_right_cancel (hL.trans hker.symm)
  refine ⟨p, hp, ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq hpL hfin).symm

end Generic


section R4

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- The corner dimensions and annihilator structure in the `r = 4` case. -/
theorem r4_peirce_structure (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    Module.finrank K (ZpdPeirce.S (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.X (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.Y (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.C2 (K := K) e) = 1 ∧
    Module.finrank K (ZpdPeirce.YX (K := K) e) = 1 ∧
    ZpdPeirce.C2 (K := K) e ⊓ ZpdPeirce.YX (K := K) e = ⊥ ∧
    Module.finrank K (ZpdPeirce.LC (K := K) e) = 3 ∧
    Module.finrank K (ZpdPeirce.RC (K := K) e) = 3 ∧
    ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e ∧
    ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e ∧
    ZpdPeirce.Cl (K := K) e = ZpdPeirce.LC (K := K) e ∧
    ZpdPeirce.Cr (K := K) e = ZpdPeirce.RC (K := K) e := by
  obtain ⟨hS1, hX1, hY1⟩ := dimC_eq_four_dims A e he hne hA hr
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  let C2 := ZpdPeirce.C2 (K := K) e
  let YX := ZpdPeirce.YX (K := K) e
  have hsup_dim : Module.finrank K ↥(C2 ⊔ YX) = 2 := by
    have h := finrank_C2_sup_YX_add_two A e he (finrank_carrier A)
      (inDecompClass_finrank_A2 hA)
    rw [hr] at h
    linarith
  have hYX_le1 : Module.finrank K YX ≤ 1 := by
    change Module.finrank K (ZpdPeirce.mulSpan (K := K) Y X) ≤ 1
    calc Module.finrank K (ZpdPeirce.mulSpan (K := K) Y X)
        ≤ Module.finrank K Y * Module.finrank K X :=
          finrank_mulSpan_le A Y X
      _ = 1 := by rw [hY1, hX1, mul_one]
  have hC2_ne_bot : C2 ≠ ⊥ := by
    intro hbot
    have hsup_eq : C2 ⊔ YX = YX := by rw [hbot, bot_sup_eq]
    have hYXdim : Module.finrank K YX = 2 := by
      rw [hsup_eq] at hsup_dim
      exact hsup_dim
    linarith
  have hC2_pos : 0 < Module.finrank K C2 := by
    apply Nat.pos_of_ne_zero
    intro h0
    exact hC2_ne_bot ((Submodule.finrank_eq_zero).mp h0)
  -- annihilator lower bounds on `L_C` and `R_C`
  have hAnnL4 : 4 ≤ Module.finrank K (AnnL A) := inDecompClass_finrank_AnnL hA
  have hAnnR4 : 4 ≤ Module.finrank K (AnnR A) := inDecompClass_finrank_AnnR hA
  have hLC_ge : 3 ≤ Module.finrank K (ZpdPeirce.LC (K := K) e) := by
    have h := finrank_LC_ge A e he hAnnL4
    rw [hX1] at h
    simpa using h
  have hRC_ge : 3 ≤ Module.finrank K (ZpdPeirce.RC (K := K) e) := by
    have h := finrank_RC_ge A e he hAnnR4
    rw [hY1] at h
    simpa using h
  have hLC_le4 : Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 4 := by
    have h := Submodule.finrank_mono
      (inf_le_left : ZpdPeirce.LC (K := K) e ≤ C)
    rw [hr] at h
    exact h
  have hRC_le4 : Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 4 := by
    have h := Submodule.finrank_mono
      (inf_le_left : ZpdPeirce.RC (K := K) e ≤ C)
    rw [hr] at h
    exact h
  have hC2_le := finrank_C2_le_product A e
  rw [hr] at hC2_le
  have hprod_pos : 0 < (4 - Module.finrank K (ZpdPeirce.LC (K := K) e)) *
      (4 - Module.finrank K (ZpdPeirce.RC (K := K) e)) :=
    lt_of_lt_of_le hC2_pos hC2_le
  have hfL_ne : 4 - Module.finrank K (ZpdPeirce.LC (K := K) e) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hfR_ne : 4 - Module.finrank K (ZpdPeirce.RC (K := K) e) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hfL_pos : 0 < 4 - Module.finrank K (ZpdPeirce.LC (K := K) e) :=
    Nat.pos_of_ne_zero hfL_ne
  have hfR_pos : 0 < 4 - Module.finrank K (ZpdPeirce.RC (K := K) e) :=
    Nat.pos_of_ne_zero hfR_ne
  have hLC_le3 : Module.finrank K (ZpdPeirce.LC (K := K) e) ≤ 3 := by
    by_contra h
    have hge : 4 ≤ Module.finrank K (ZpdPeirce.LC (K := K) e) :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    have hd4 : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4 :=
      le_antisymm hLC_le4 hge
    have hzero : 4 - Module.finrank K (ZpdPeirce.LC (K := K) e) = 0 := by
      rw [hd4]
    rw [hzero] at hfL_pos
    exact lt_irrefl 0 hfL_pos
  have hRC_le3 : Module.finrank K (ZpdPeirce.RC (K := K) e) ≤ 3 := by
    by_contra h
    have hge : 4 ≤ Module.finrank K (ZpdPeirce.RC (K := K) e) :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
    have hd4 : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4 :=
      le_antisymm hRC_le4 hge
    have hzero : 4 - Module.finrank K (ZpdPeirce.RC (K := K) e) = 0 := by
      rw [hd4]
    rw [hzero] at hfR_pos
    exact lt_irrefl 0 hfR_pos
  have hLC_eq : Module.finrank K (ZpdPeirce.LC (K := K) e) = 3 :=
    le_antisymm hLC_le3 hLC_ge
  have hRC_eq : Module.finrank K (ZpdPeirce.RC (K := K) e) = 3 :=
    le_antisymm hRC_le3 hRC_ge
  have hC2_le1 : Module.finrank K C2 ≤ 1 := by
    rw [hLC_eq, hRC_eq] at hC2_le
    simpa using hC2_le
  have hC2dim : Module.finrank K C2 = 1 := le_antisymm hC2_le1 hC2_pos
  -- dimension of `YX`
  have hYX_ge1 : 1 ≤ Module.finrank K YX := by
    have hle_sum : Module.finrank K ↥(C2 ⊔ YX) ≤
        Module.finrank K C2 + Module.finrank K YX :=
      Submodule.finrank_add_le_finrank_add_finrank C2 YX
    rw [hsup_dim, hC2dim] at hle_sum
    linarith
  have hYXdim : Module.finrank K YX = 1 := le_antisymm hYX_le1 hYX_ge1
  have hdisj : C2 ⊓ YX = ⊥ := by
    have hformula := Submodule.finrank_sup_add_finrank_inf_eq C2 YX
    rw [hsup_dim, hC2dim, hYXdim] at hformula
    have hinf0 : Module.finrank K ↥(C2 ⊓ YX) = 0 := by linarith
    exact (Submodule.finrank_eq_zero).mp hinf0
  -- the left annihilator fills `X_l` and `C_l = L_C`
  have hL4c : 4 ≤ Module.finrank K (Zpd.AnnL K (AlgCarrier A)) := by
    rw [finrank_annL_carrier]
    exact hAnnL4
  have hL_eq : Module.finrank K (Zpd.AnnL K (AlgCarrier A)) =
      Module.finrank K ↥(ZpdPeirce.Xl (K := K) e ⊔ ZpdPeirce.Cl (K := K) e) := by
    rw [ZpdPeirce.annL_eq e he]
  have hXl_le1 : Module.finrank K (ZpdPeirce.Xl (K := K) e) ≤ 1 := by
    have h := Submodule.finrank_mono (ZpdPeirce.Xl_le_X (K := K) e)
    rw [hX1] at h
    exact h
  have hCl_le3 : Module.finrank K (ZpdPeirce.Cl (K := K) e) ≤ 3 := by
    have h := Submodule.finrank_mono (ZpdPeirce.Cl_le_LC (K := K) e)
    rw [hLC_eq] at h
    exact h
  have hXlCl_sum : 4 ≤ Module.finrank K (ZpdPeirce.Xl (K := K) e) +
      Module.finrank K (ZpdPeirce.Cl (K := K) e) := by
    have hsumle := Submodule.finrank_add_le_finrank_add_finrank
      (ZpdPeirce.Xl (K := K) e) (ZpdPeirce.Cl (K := K) e)
    linarith
  have hXl_dim : Module.finrank K (ZpdPeirce.Xl (K := K) e) = 1 := by linarith
  have hCl_dim : Module.finrank K (ZpdPeirce.Cl (K := K) e) = 3 := by linarith
  have hXl : ZpdPeirce.Xl (K := K) e = X :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Xl_le_X (K := K) e)
      (by rw [hXl_dim, hX1])
  have hCl : ZpdPeirce.Cl (K := K) e = ZpdPeirce.LC (K := K) e :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cl_le_LC (K := K) e)
      (by rw [hCl_dim, hLC_eq])
  -- the right annihilator fills `Y_r` and `C_r = R_C`
  have hR4c : 4 ≤ Module.finrank K (Zpd.AnnR K (AlgCarrier A)) := by
    rw [finrank_annR_carrier]
    exact hAnnR4
  have hR_eq : Module.finrank K (Zpd.AnnR K (AlgCarrier A)) =
      Module.finrank K ↥(ZpdPeirce.Yr (K := K) e ⊔ ZpdPeirce.Cr (K := K) e) := by
    rw [ZpdPeirce.annR_eq e he]
  have hYr_le1 : Module.finrank K (ZpdPeirce.Yr (K := K) e) ≤ 1 := by
    have h := Submodule.finrank_mono (ZpdPeirce.Yr_le_Y (K := K) e)
    rw [hY1] at h
    exact h
  have hCr_le3 : Module.finrank K (ZpdPeirce.Cr (K := K) e) ≤ 3 := by
    have h := Submodule.finrank_mono (ZpdPeirce.Cr_le_RC (K := K) e)
    rw [hRC_eq] at h
    exact h
  have hYrCr_sum : 4 ≤ Module.finrank K (ZpdPeirce.Yr (K := K) e) +
      Module.finrank K (ZpdPeirce.Cr (K := K) e) := by
    have hsumle := Submodule.finrank_add_le_finrank_add_finrank
      (ZpdPeirce.Yr (K := K) e) (ZpdPeirce.Cr (K := K) e)
    linarith
  have hYr_dim : Module.finrank K (ZpdPeirce.Yr (K := K) e) = 1 := by linarith
  have hCr_dim : Module.finrank K (ZpdPeirce.Cr (K := K) e) = 3 := by linarith
  have hYr : ZpdPeirce.Yr (K := K) e = Y :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Yr_le_Y (K := K) e)
      (by rw [hYr_dim, hY1])
  have hCr : ZpdPeirce.Cr (K := K) e = ZpdPeirce.RC (K := K) e :=
    Submodule.eq_of_le_of_finrank_eq (ZpdPeirce.Cr_le_RC (K := K) e)
      (by rw [hCr_dim, hRC_eq])
  exact ⟨hS1, hX1, hY1, hC2dim, hYXdim, hdisj, hLC_eq, hRC_eq,
    hXl, hYr, hCl, hCr⟩

end R4


section R4RankOne

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- `L_C` inside the corner `C` kills `C` on the left. -/
lemma mul_eq_zero_of_mem_LCsub (he : e * e = e)
    {r : ZpdPeirce.C (K := K) e} (hr : r ∈ LCsub (K := K) A e)
    (d : ZpdPeirce.C (K := K) e) : (r : AlgCarrier A) * (d : AlgCarrier A) = 0 := by
  have hr' : (r : AlgCarrier A) ∈ ZpdPeirce.LC (K := K) e :=
    (mem_LCsub (K := K) A e).mp hr
  rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin] at hr'
  exact hr'.2 (d : AlgCarrier A) d.2

/-- `R_C` inside the corner `C` is killed by `C` on the left. -/
lemma mul_eq_zero_of_mem_RCsub (he : e * e = e)
    {s : ZpdPeirce.C (K := K) e} (hs : s ∈ RCsub (K := K) A e)
    (d : ZpdPeirce.C (K := K) e) : (d : AlgCarrier A) * (s : AlgCarrier A) = 0 := by
  have hs' : (s : AlgCarrier A) ∈ ZpdPeirce.RC (K := K) e :=
    (mem_RCsub (K := K) A e).mp hs
  rw [ZpdPeirce.RC, Submodule.mem_inf, ZpdPeirce.annRWithin] at hs'
  exact hs'.2 (d : AlgCarrier A) d.2

/-- In the `r = 4` case, the multiplication on `C` is rank one:
`c * d = p c * q d • z`, with `p, q` nonzero functionals whose kernels are
`L_C` and `R_C`, and with an associativity relation
`p z * q b = q z * p b`. -/
theorem r4_exists_rankOne_data (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass A) (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    ∃ (p q : ZpdPeirce.C (K := K) e →ₗ[K] K) (z : ZpdPeirce.C (K := K) e),
      p ≠ 0 ∧ q ≠ 0 ∧
      LinearMap.ker p = LCsub (K := K) A e ∧
      LinearMap.ker q = RCsub (K := K) A e ∧
      z ≠ 0 ∧
      (∀ c d : ZpdPeirce.C (K := K) e,
        (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * q d) • (z : AlgCarrier A)) ∧
      (∀ b : ZpdPeirce.C (K := K) e,
        p z * q b = q z * p b) := by
  obtain ⟨hS1, hX1, hY1, hC2dim, hYXdim, hdisj, hLCdim, hRCdim,
    hXl, hYr, hCl, hCr⟩ := r4_peirce_structure A e he hne hA hr
  let C := ZpdPeirce.C (K := K) e
  have hLCsub_fin : Module.finrank K (LCsub (K := K) A e) = 3 := by
    rw [finrank_LCsub, hLCdim]
  have hRCsub_fin : Module.finrank K (RCsub (K := K) A e) = 3 := by
    rw [finrank_RCsub, hRCdim]
  have hLC_codim : Module.finrank K (LCsub (K := K) A e) + 1 = Module.finrank K C := by
    rw [hLCsub_fin, hr]
  have hRC_codim : Module.finrank K (RCsub (K := K) A e) + 1 = Module.finrank K C := by
    rw [hRCsub_fin, hr]
  obtain ⟨p, hpne, hkerp⟩ := exists_ker_eq_of_finrank_add_one (K := K) (V := C)
    (LCsub (K := K) A e) hLC_codim
  obtain ⟨q, hqne, hkerq⟩ := exists_ker_eq_of_finrank_add_one (K := K) (V := C)
    (RCsub (K := K) A e) hRC_codim
  obtain ⟨u, hu⟩ := exists_apply_eq_one_of_ne_zero p hpne
  obtain ⟨v, hv⟩ := exists_apply_eq_one_of_ne_zero q hqne
  let z : C := ⟨(u : AlgCarrier A) * (v : AlgCarrier A),
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he u.2 v.2⟩
  have hformula : ∀ c d : C,
      (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * q d) • (z : AlgCarrier A) := by
    intro c d
    let r : C := c - p c • u
    have hp_r : p r = 0 := by
      change p (c - p c • u) = 0
      rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
    have hr_mem : r ∈ LCsub (K := K) A e := by
      rw [← hkerp]
      exact LinearMap.mem_ker.mpr hp_r
    let s : C := d - q d • v
    have hq_s : q s = 0 := by
      change q (d - q d • v) = 0
      rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
    have hs_mem : s ∈ RCsub (K := K) A e := by
      rw [← hkerq]
      exact LinearMap.mem_ker.mpr hq_s
    have hc_eq : c = p c • u + r := by
      dsimp [r]
      abel
    have hd_eq : d = q d • v + s := by
      dsimp [s]
      abel
    have hcA : (c : AlgCarrier A) = p c • (u : AlgCarrier A) + (r : AlgCarrier A) := by
      have := congrArg (fun x : C => (x : AlgCarrier A)) hc_eq
      simpa only [Submodule.coe_add, Submodule.coe_smul] using this
    have hdA : (d : AlgCarrier A) = q d • (v : AlgCarrier A) + (s : AlgCarrier A) := by
      have := congrArg (fun x : C => (x : AlgCarrier A)) hd_eq
      simpa only [Submodule.coe_add, Submodule.coe_smul] using this
    have hleft : (p c • (u : AlgCarrier A) + (r : AlgCarrier A)) * (d : AlgCarrier A) =
        p c • ((u : AlgCarrier A) * (d : AlgCarrier A)) := by
      rw [add_mul, smul_mul_assoc, mul_eq_zero_of_mem_LCsub A e he hr_mem d, add_zero]
    have hright : (u : AlgCarrier A) * (d : AlgCarrier A) =
        q d • ((u : AlgCarrier A) * (v : AlgCarrier A)) := by
      rw [hdA, mul_add, mul_smul_comm, mul_eq_zero_of_mem_RCsub A e he hs_mem u, add_zero]
    calc
      (c : AlgCarrier A) * (d : AlgCarrier A)
          = (p c • (u : AlgCarrier A) + (r : AlgCarrier A)) * (d : AlgCarrier A) := by rw [hcA]
      _ = p c • ((u : AlgCarrier A) * (d : AlgCarrier A)) := hleft
      _ = p c • (q d • ((u : AlgCarrier A) * (v : AlgCarrier A))) := by rw [hright]
      _ = p c • (q d • (z : AlgCarrier A)) := rfl
      _ = (p c * q d) • (z : AlgCarrier A) := by rw [smul_smul]
  have hC2_ne_bot : ZpdPeirce.C2 (K := K) e ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 0 :=
      (Submodule.finrank_eq_zero).mpr hbot
    rw [hC2dim] at h0
    exact Nat.succ_ne_zero 0 h0
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hzA : (z : AlgCarrier A) = 0 := by
      exact congrArg (fun x : C => (x : AlgCarrier A)) hz0
    have hC2bot : ZpdPeirce.C2 (K := K) e = ⊥ := by
      rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
      apply le_antisymm ?_ bot_le
      rw [Submodule.span_le]
      rintro x ⟨c, hc, d, hd, rfl⟩
      let cC : C := ⟨c, hc⟩
      let dC : C := ⟨d, hd⟩
      have hprod := hformula cC dC
      have hprod0 : (cC : AlgCarrier A) * (dC : AlgCarrier A) = 0 := by
        rw [hprod, hzA, smul_zero]
      simpa [cC, dC] using hprod0
    exact hC2_ne_bot hC2bot
  have hzA_ne : (z : AlgCarrier A) ≠ 0 := by
    intro h
    exact hz_ne (Subtype.ext h)
  have hrel : ∀ b : C, p z * q b = q z * p b := by
    intro b
    have hleft : ((u : AlgCarrier A) * (b : AlgCarrier A)) * (v : AlgCarrier A) =
        (p z * q b) • (z : AlgCarrier A) := by
      calc
        ((u : AlgCarrier A) * (b : AlgCarrier A)) * (v : AlgCarrier A)
            = (q b • (z : AlgCarrier A)) * (v : AlgCarrier A) := by
              rw [hformula u b, hu, one_mul]
        _ = q b • ((z : AlgCarrier A) * (v : AlgCarrier A)) := by
              rw [smul_mul_assoc]
        _ = q b • ((p z * q v) • (z : AlgCarrier A)) := by
              rw [hformula z v]
        _ = q b • (p z • (z : AlgCarrier A)) := by
              rw [hv, mul_one]
        _ = (q b * p z) • (z : AlgCarrier A) := by
              rw [smul_smul]
        _ = (p z * q b) • (z : AlgCarrier A) := by
              rw [mul_comm]
    have hright : (u : AlgCarrier A) * ((b : AlgCarrier A) * (v : AlgCarrier A)) =
        (p b * q z) • (z : AlgCarrier A) := by
      calc
        (u : AlgCarrier A) * ((b : AlgCarrier A) * (v : AlgCarrier A))
            = (u : AlgCarrier A) * (p b • (z : AlgCarrier A)) := by
              rw [hformula b v, hv, mul_one]
        _ = p b • ((u : AlgCarrier A) * (z : AlgCarrier A)) := by
              rw [mul_smul_comm]
        _ = p b • ((p u * q z) • (z : AlgCarrier A)) := by
              rw [hformula u z]
        _ = p b • (q z • (z : AlgCarrier A)) := by
              rw [hu, one_mul]
        _ = (p b * q z) • (z : AlgCarrier A) := by
              rw [smul_smul]
    have hassoc : ((u : AlgCarrier A) * (b : AlgCarrier A)) * (v : AlgCarrier A) =
        (u : AlgCarrier A) * ((b : AlgCarrier A) * (v : AlgCarrier A)) :=
      mul_assoc _ _ _
    have hscalar_eq : (p z * q b) • (z : AlgCarrier A) =
        (p b * q z) • (z : AlgCarrier A) := by
      rw [← hleft, hassoc, hright]
    have hscalar : p z * q b = p b * q z :=
      smul_left_injective K hzA_ne hscalar_eq
    simpa [mul_comm] using hscalar
  exact ⟨p, q, z, hpne, hqne, hkerp, hkerq, hz_ne, hformula, hrel⟩

end R4RankOne


section R4Lines

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- In the `r = 4` case there are nonzero line generators `x0 ∈ X`, `y0 ∈ Y`,
and `w = y0 * x0` is a nonzero element of `YX ∩ L_C ∩ R_C`, spanning `YX`
and lying outside `C²`. -/
theorem r4_exists_line_generators (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass A) (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    ∃ x0 y0 w : AlgCarrier A,
      x0 ∈ ZpdPeirce.X (K := K) e ∧ x0 ≠ 0 ∧
      y0 ∈ ZpdPeirce.Y (K := K) e ∧ y0 ≠ 0 ∧
      w = y0 * x0 ∧ w ≠ 0 ∧
      Submodule.span K {w} = ZpdPeirce.YX (K := K) e ∧
      w ∈ ZpdPeirce.LC (K := K) e ∧
      w ∈ ZpdPeirce.RC (K := K) e ∧
      w ∉ ZpdPeirce.C2 (K := K) e := by
  obtain ⟨hS1, hX1, hY1, hC2dim, hYXdim, hdisj, hLCdim, hRCdim,
    hXl, hYr, hCl, hCr⟩ := r4_peirce_structure A e he hne hA hr
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  let bX : Module.Basis (Fin 1) K X := Module.finBasisOfFinrankEq K X hX1
  let bY : Module.Basis (Fin 1) K Y := Module.finBasisOfFinrankEq K Y hY1
  let x0 : AlgCarrier A := (bX 0 : AlgCarrier A)
  let y0 : AlgCarrier A := (bY 0 : AlgCarrier A)
  have hx0X : x0 ∈ X := (bX 0).2
  have hy0Y : y0 ∈ Y := (bY 0).2
  have hx0ne : x0 ≠ 0 := by
    intro h
    exact bX.ne_zero 0 (Subtype.ext h)
  have hy0ne : y0 ≠ 0 := by
    intro h
    exact bY.ne_zero 0 (Subtype.ext h)
  let w : AlgCarrier A := y0 * x0
  have hwC : w ∈ C := ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he hy0Y hx0X
  have hwYX : w ∈ ZpdPeirce.YX (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan (U := Y) (V := X) hy0Y hx0X
  have hx0Xl : x0 ∈ ZpdPeirce.Xl (K := K) e := by
    rw [hXl]
    exact hx0X
  have hy0Yr : y0 ∈ ZpdPeirce.Yr (K := K) e := by
    rw [hYr]
    exact hy0Y
  have hx0C : ∀ c : AlgCarrier A, c ∈ C → x0 * c = 0 :=
    (mem_Xl_imp A e hx0Xl).2.2
  have hCy0 : ∀ c : AlgCarrier A, c ∈ C → c * y0 = 0 :=
    (mem_Yr_imp A e hy0Yr).2.2
  have hwLC : w ∈ ZpdPeirce.LC (K := K) e := by
    rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin]
    refine ⟨hwC, ?_⟩
    intro c hc
    change (y0 * x0) * c = 0
    rw [mul_assoc, hx0C c hc, mul_zero]
  have hwRC : w ∈ ZpdPeirce.RC (K := K) e := by
    rw [ZpdPeirce.RC, Submodule.mem_inf, ZpdPeirce.annRWithin]
    refine ⟨hwC, ?_⟩
    intro c hc
    change c * (y0 * x0) = 0
    rw [← mul_assoc, hCy0 c hc, zero_mul]
  have hXspan : Submodule.span K {x0} = X := by
    have hle : Submodule.span K {x0} ≤ X := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hx0X
    have hfin : Module.finrank K (Submodule.span K {x0}) = 1 := by
      simpa using finrank_span_singleton (K := K) (v := x0) hx0ne
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, hX1])
  have hYspan : Submodule.span K {y0} = Y := by
    have hle : Submodule.span K {y0} ≤ Y := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hy0Y
    have hfin : Module.finrank K (Submodule.span K {y0}) = 1 := by
      simpa using finrank_span_singleton (K := K) (v := y0) hy0ne
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, hY1])
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hYXbot : ZpdPeirce.YX (K := K) e = ⊥ := by
      rw [ZpdPeirce.YX, ZpdPeirce.mulSpan]
      apply le_antisymm ?_ bot_le
      rw [Submodule.span_le]
      rintro z ⟨y, hy, x, hx, rfl⟩
      have hy' : y ∈ Submodule.span K {y0} := by rw [hYspan]; exact hy
      have hx' : x ∈ Submodule.span K {x0} := by rw [hXspan]; exact hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy'
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx'
      have hprod : (a • y0) * (b • x0) = 0 := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        change (a * b) • w = 0
        rw [hw0, smul_zero]
      rw [hprod]
      exact Submodule.zero_mem _
    have h0 : Module.finrank K (ZpdPeirce.YX (K := K) e) = 0 :=
      (Submodule.finrank_eq_zero).mpr hYXbot
    rw [hYXdim] at h0
    exact Nat.succ_ne_zero 0 h0
  have hYXspan : Submodule.span K {w} = ZpdPeirce.YX (K := K) e := by
    have hle : Submodule.span K {w} ≤ ZpdPeirce.YX (K := K) e := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hwYX
    have hfin : Module.finrank K (Submodule.span K {w}) = 1 := by
      simpa using finrank_span_singleton (K := K) (v := w) hw_ne
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, hYXdim])
  have hw_notC2 : w ∉ ZpdPeirce.C2 (K := K) e := by
    intro hwC2
    have hmem : w ∈ ZpdPeirce.C2 (K := K) e ⊓ ZpdPeirce.YX (K := K) e :=
      ⟨hwC2, hwYX⟩
    rw [hdisj] at hmem
    exact hw_ne (by simpa using hmem)
  exact ⟨x0, y0, w, hx0X, hx0ne, hy0Y, hy0ne, rfl, hw_ne, hYXspan, hwLC, hwRC, hw_notC2⟩

end R4Lines

end ZpdGenNonnil
