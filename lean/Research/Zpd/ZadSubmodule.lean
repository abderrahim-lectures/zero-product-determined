import Research.Zpd.ZadLoopArrow

open Research.Zpd

/-!
# Submodule failure and minimality for loop-arrow algebras

This file formalizes the submodule corollaries of Section `sec:submodules` of
`papers/zpd-zad-modules.tex`: `cor:submodule-failure` and
`cor:submodule-minimal`, over the `A_{0;k}`-module model `LoopModule` of
`Research.Zpd.ZadLoopArrow`.

The concrete `A_4`-module `T_8` is the three-dimensional module on
`Fin 3 → F` with basis `v₀, v₁, v₂` and
`e₁ v₀ = v₀`, `e₁ v₁ = v₁`, `e₂ v₂ = v₂`, `x v₁ = v₀`, `a v₂ = v₀`;
its submodule `T_2` is `{v | v 2 = 0}`.
-/

open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace LoopArrow
namespace Sub

variable {F : Type*} [Field F]

/-! ## Rank-one coordinate operators on `Fin n → F` -/

/-- The rank-one coordinate operator `v ↦ v j • e_i` on `Fin n → F`. -/
noncomputable def unitOp (n : ℕ) (i j : Fin n) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  (LinearMap.single F (fun _ : Fin n => F) i).comp
    (LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j)

@[simp] lemma unitOp_apply (n : ℕ) (i j : Fin n) (v : Fin n → F) :
    unitOp n i j v = Pi.single i (v j) := rfl

/-! ### Inequalities among the three indices of `Fin 3` -/

lemma fin3_01 : (0 : Fin 3) ≠ 1 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

lemma fin3_02 : (0 : Fin 3) ≠ 2 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

lemma fin3_10 : (1 : Fin 3) ≠ 0 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

lemma fin3_12 : (1 : Fin 3) ≠ 2 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

lemma fin3_20 : (2 : Fin 3) ≠ 0 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

lemma fin3_21 : (2 : Fin 3) ≠ 1 := by
  intro h; exact absurd (congrArg Fin.val h) (by norm_num)

/-! ## The module `T_8` on `Fin 3 → F` -/

/-- `e_1 = diag(1,1,0)` on `Fin 3 → F`. -/
noncomputable def e0op : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
  unitOp 3 0 0 + unitOp 3 1 1

/-- `e_2 = diag(0,0,1)` on `Fin 3 → F`. -/
noncomputable def e1op : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := unitOp 3 2 2

/-- `x : v₁ ↦ v₀`, `x v₀ = x v₂ = 0`. -/
noncomputable def xop : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := unitOp 3 0 1

/-- `a : v₂ ↦ v₀`, `a v₀ = a v₁ = 0`. -/
noncomputable def aop : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := unitOp 3 0 2

@[simp] lemma e0op_apply (v : Fin 3 → F) :
    e0op v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by
  simp only [e0op, LinearMap.add_apply, unitOp_apply]

lemma e0op_coord0 (v : Fin 3 → F) : e0op v 0 = v 0 := by
  simp only [e0op_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (i := 1) (i' := 0) fin3_01, add_zero]

lemma e0op_coord1 (v : Fin 3 → F) : e0op v 1 = v 1 := by
  simp only [e0op_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10, zero_add]

lemma e0op_coord2 (v : Fin 3 → F) : e0op v 2 = 0 := by
  simp only [e0op_apply, Pi.add_apply, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20,
    Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21, add_zero]

lemma e1op_coord0 (v : Fin 3 → F) : e1op v 0 = 0 := by
  simp only [e1op, unitOp_apply, Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02]

lemma e1op_coord1 (v : Fin 3 → F) : e1op v 1 = 0 := by
  simp only [e1op, unitOp_apply, Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12]

lemma e1op_coord2 (v : Fin 3 → F) : e1op v 2 = v 2 := by
  simp only [e1op, unitOp_apply, Pi.single_eq_same]

lemma xop_coord0 (v : Fin 3 → F) : xop v 0 = v 1 := by
  simp only [xop, unitOp_apply, Pi.single_eq_same]

lemma xop_coord1 (v : Fin 3 → F) : xop v 1 = 0 := by
  simp only [xop, unitOp_apply, Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10]

lemma xop_coord2 (v : Fin 3 → F) : xop v 2 = 0 := by
  simp only [xop, unitOp_apply, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

lemma aop_coord0 (v : Fin 3 → F) : aop v 0 = v 2 := by
  simp only [aop, unitOp_apply, Pi.single_eq_same]

lemma aop_coord1 (v : Fin 3 → F) : aop v 1 = 0 := by
  simp only [aop, unitOp_apply, Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10]

lemma aop_coord2 (v : Fin 3 → F) : aop v 2 = 0 := by
  simp only [aop, unitOp_apply, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

/-- The vertex idempotent family of `T_8`: `e_1 = diag(1,1,0)`, `e_2 = diag(0,0,1)`. -/
noncomputable def eFam : Fin (1 + 1) → (Fin 3 → F) →ₗ[F] (Fin 3 → F) := ![e0op, e1op]

@[simp] lemma eFam_zero : eFam (F := F) 0 = e0op := by
  simp only [eFam, Matrix.cons_val_zero]

@[simp] lemma eFam_one : eFam (F := F) 1 = e1op := by
  simp only [eFam, Matrix.cons_val_one, Matrix.cons_val_zero]

lemma e0op_sq : (e0op (F := F)).comp e0op = e0op := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change e0op (e0op v) 0 = e0op v 0
    rw [e0op_coord0 (v := e0op v), e0op_coord0]
  · simp only [LinearMap.comp_apply]
    change e0op (e0op v) 1 = e0op v 1
    rw [e0op_coord1 (v := e0op v), e0op_coord1]
  · simp only [LinearMap.comp_apply]
    change e0op (e0op v) 2 = e0op v 2
    rw [e0op_coord2 (v := e0op v), e0op_coord2]

lemma e1op_sq : (e1op (F := F)).comp e1op = e1op := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change e1op (e1op v) 0 = e1op v 0
    simp only [e1op_coord0]
  · simp only [LinearMap.comp_apply]
    change e1op (e1op v) 1 = e1op v 1
    simp only [e1op_coord1]
  · simp only [LinearMap.comp_apply]
    change e1op (e1op v) 2 = e1op v 2
    rw [e1op_coord2 (v := e1op v), e1op_coord2]

lemma e0op_e1op : (e0op (F := F)).comp e1op = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e0op (e1op v) 0 = 0
    rw [e0op_coord0, e1op_coord0]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e0op (e1op v) 1 = 0
    rw [e0op_coord1, e1op_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e0op (e1op v) 2 = 0
    rw [e0op_coord2]

lemma e1op_e0op : (e1op (F := F)).comp e0op = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e1op (e0op v) 0 = 0
    rw [e1op_coord0]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e1op (e0op v) 1 = 0
    rw [e1op_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change e1op (e0op v) 2 = 0
    rw [e1op_coord2, e0op_coord2]

lemma xop_e0op : (xop (F := F)).comp e0op = xop := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change xop (e0op v) 0 = xop v 0
    rw [xop_coord0, e0op_coord1, xop_coord0]
  · simp only [LinearMap.comp_apply]
    change xop (e0op v) 1 = xop v 1
    simp only [xop_coord1]
  · simp only [LinearMap.comp_apply]
    change xop (e0op v) 2 = xop v 2
    simp only [xop_coord2]

lemma e0op_xop : (e0op (F := F)).comp xop = xop := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change e0op (xop v) 0 = xop v 0
    rw [e0op_coord0, xop_coord0]
  · simp only [LinearMap.comp_apply]
    change e0op (xop v) 1 = xop v 1
    rw [e0op_coord1, xop_coord1]
  · simp only [LinearMap.comp_apply]
    change e0op (xop v) 2 = xop v 2
    rw [e0op_coord2, xop_coord2]

lemma xop_sq : (xop (F := F)).comp xop = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (xop v) 0 = 0
    simp only [xop_coord0, xop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (xop v) 1 = 0
    simp only [xop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (xop v) 2 = 0
    simp only [xop_coord2]

lemma aop_e1op : (aop (F := F)).comp e1op = aop := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change aop (e1op v) 0 = aop v 0
    simp only [aop_coord0, e1op_coord2]
  · simp only [LinearMap.comp_apply]
    change aop (e1op v) 1 = aop v 1
    simp only [aop_coord1]
  · simp only [LinearMap.comp_apply]
    change aop (e1op v) 2 = aop v 2
    simp only [aop_coord2]

lemma e0op_aop : (e0op (F := F)).comp aop = aop := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply]
    change e0op (aop v) 0 = aop v 0
    simp only [e0op_coord0, aop_coord0]
  · simp only [LinearMap.comp_apply]
    change e0op (aop v) 1 = aop v 1
    simp only [e0op_coord1, aop_coord1]
  · simp only [LinearMap.comp_apply]
    change e0op (aop v) 2 = aop v 2
    simp only [e0op_coord2, aop_coord2]

lemma xop_aop : (xop (F := F)).comp aop = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (aop v) 0 = 0
    simp only [xop_coord0, aop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (aop v) 1 = 0
    simp only [xop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change xop (aop v) 2 = 0
    simp only [xop_coord2]

lemma aop_xop : (aop (F := F)).comp xop = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (xop v) 0 = 0
    simp only [aop_coord0, xop_coord2]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (xop v) 1 = 0
    simp only [aop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (xop v) 2 = 0
    simp only [aop_coord2]

lemma aop_sq : (aop (F := F)).comp aop = 0 := by
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (aop v) 0 = 0
    simp only [aop_coord0, aop_coord2]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (aop v) 1 = 0
    simp only [aop_coord1]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change aop (aop v) 2 = 0
    simp only [aop_coord2]

/-- The sum of the two vertex idempotents of `T_8` is the identity. -/
lemma eFam_sum :
    (∑ i : Fin (1 + 1), eFam (F := F) i) = LinearMap.id := by
  rw [Fin.sum_univ_two]
  simp only [eFam_zero, eFam_one]
  apply LinearMap.ext; intro v; funext k; fin_cases k
  · simp only [LinearMap.add_apply, LinearMap.id_apply]
    change e0op v 0 + e1op v 0 = v 0
    rw [e0op_coord0, e1op_coord0, add_zero]
  · simp only [LinearMap.add_apply, LinearMap.id_apply]
    change e0op v 1 + e1op v 1 = v 1
    rw [e0op_coord1, e1op_coord1, add_zero]
  · simp only [LinearMap.add_apply, LinearMap.id_apply]
    change e0op v 2 + e1op v 2 = v 2
    rw [e0op_coord2, e1op_coord2, zero_add]

/-- The regular-ish `A_4`-module `T_8` of dimension three: basis `v₀,v₁,v₂` with
`e₁ v₀ = v₀`, `e₁ v₁ = v₁`, `e₂ v₂ = v₂`, `x v₁ = v₀`, `a v₂ = v₀` and all
other basis actions zero. -/
noncomputable def T8 : LoopModule 1 F (Fin 3 → F) where
  e := eFam
  x := xop
  a := fun _ => aop
  e_idem := by
    intro i
    fin_cases i
    · change (e0op (F := F)).comp e0op = e0op; exact e0op_sq
    · change (e1op (F := F)).comp e1op = e1op; exact e1op_sq
  e_orth := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (e0op (F := F)).comp e1op = 0; exact e0op_e1op
    · change (e1op (F := F)).comp e0op = 0; exact e1op_e0op
    · exact absurd rfl hij
  e_sum := eFam_sum
  x_e0 := xop_e0op
  e0_x := e0op_xop
  x_sq := xop_sq
  a_e := by
    intro j
    fin_cases j
    change (aop (F := F)).comp e1op = aop
    exact aop_e1op
  e0_a := by
    intro j
    fin_cases j
    change (e0op (F := F)).comp aop = aop
    exact e0op_aop
  x_a := by
    intro j
    fin_cases j
    change (xop (F := F)).comp aop = 0
    exact xop_aop
  a_x := by
    intro j
    fin_cases j
    change (aop (F := F)).comp xop = 0
    exact aop_xop
  a_a := by
    intro i j
    fin_cases i
    fin_cases j
    change (aop (F := F)).comp aop = 0
    exact aop_sq

@[simp] lemma T8_e_zero : (T8 (F := F)).e (LoopModule.zeroIdx 1) = e0op := by
  change eFam (F := F) 0 = e0op
  exact eFam_zero

@[simp] lemma T8_e_one : (T8 (F := F)).e 1 = e1op := eFam_one

@[simp] lemma T8_x : (T8 (F := F)).x = xop := rfl

@[simp] lemma T8_a_zero : (T8 (F := F)).a 0 = aop := rfl


/-! ## The subspaces `V_0`, `W`, `x_0`, `Θ` of `T_8` -/

/-- Membership in `V_0` for `T_8`: the last coordinate vanishes. -/
lemma T8_mem_V0_iff (v : Fin 3 → F) : v ∈ (T8 (F := F)).V0 ↔ v 2 = 0 := by
  rw [LoopModule.mem_V0_iff, T8_e_zero]
  constructor
  · intro h
    have h2 := congrArg (fun w : Fin 3 → F => w 2) h
    simp only [e0op_coord2] at h2
    exact h2.symm
  · intro h
    funext k
    fin_cases k
    · change e0op v 0 = v 0
      rw [e0op_coord0]
    · change e0op v 1 = v 1
      rw [e0op_coord1]
    · change e0op v 2 = v 2
      rw [e0op_coord2, h]

/-- Membership in `W = ker e_0` for `T_8`: the first two coordinates vanish. -/
lemma T8_mem_W_iff (v : Fin 3 → F) :
    v ∈ (T8 (F := F)).W ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [LoopModule.mem_W_iff, T8_e_zero]
  constructor
  · intro h
    constructor
    · have h0 := congrArg (fun w : Fin 3 → F => w 0) h
      simp only [e0op_coord0, Pi.zero_apply] at h0
      exact h0
    · have h1 := congrArg (fun w : Fin 3 → F => w 1) h
      simp only [e0op_coord1, Pi.zero_apply] at h1
      exact h1
  · rintro ⟨h0, h1⟩
    funext k
    fin_cases k
    · change e0op v 0 = 0
      rw [e0op_coord0, h0]
    · change e0op v 1 = 0
      rw [e0op_coord1, h1]
    · change e0op v 2 = 0
      rw [e0op_coord2]

/-- Coordinates of `x_0` on `V_0` for `T_8`. -/
lemma T8_x0_coord0 (u : (T8 (F := F)).V0) :
    ((T8 (F := F)).x0 u : Fin 3 → F) 0 = u.1 1 := by
  change xop (F := F) u.1 0 = u.1 1
  rw [xop_coord0]

lemma T8_x0_coord1 (u : (T8 (F := F)).V0) :
    ((T8 (F := F)).x0 u : Fin 3 → F) 1 = 0 := by
  change xop (F := F) u.1 1 = 0
  rw [xop_coord1]

lemma T8_x0_coord2 (u : (T8 (F := F)).V0) :
    ((T8 (F := F)).x0 u : Fin 3 → F) 2 = 0 := by
  change xop (F := F) u.1 2 = 0
  rw [xop_coord2]

/-- `Θ` on `W` for `T_8`: it is the single arrow `a`, mapping `v₂ ↦ v₀`. -/
lemma T8_theta_coe (z : (T8 (F := F)).W) :
    ((T8 (F := F)).theta z : Fin 3 → F) = aop z.1 := by
  rw [LoopModule.theta_apply_coe]
  simp only [Fin.sum_univ_one]
  rfl

/-- `im x ⊆ S` for `T_8`, hence `T_8` is zero action determined. -/
lemma T8_imx_le_S : (T8 (F := F)).imx ≤ (T8 (F := F)).S := by
  intro u hu
  rw [LoopModule.imx, LinearMap.mem_range] at hu
  rcases hu with ⟨w, rfl⟩
  rw [LoopModule.S, LinearMap.mem_range]
  let c : F := w.1 1
  let z : (T8 (F := F)).W :=
    ⟨Pi.single (2 : Fin 3) c, by
      rw [T8_mem_W_iff]
      constructor
      · exact Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02 c
      · exact Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12 c⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  funext k
  fin_cases k
  · change ((T8 (F := F)).theta z : Fin 3 → F) 0 =
      ((T8 (F := F)).x0 w : Fin 3 → F) 0
    rw [T8_theta_coe z, T8_x0_coord0 w]
    change aop (F := F) (Pi.single (2 : Fin 3) c) 0 = w.1 1
    rw [aop_coord0, Pi.single_eq_same]
  · change ((T8 (F := F)).theta z : Fin 3 → F) 1 =
      ((T8 (F := F)).x0 w : Fin 3 → F) 1
    rw [T8_theta_coe z, T8_x0_coord1 w]
    change aop (F := F) (Pi.single (2 : Fin 3) c) 1 = 0
    rw [aop_coord1]
  · change ((T8 (F := F)).theta z : Fin 3 → F) 2 =
      ((T8 (F := F)).x0 w : Fin 3 → F) 2
    rw [T8_theta_coe z, T8_x0_coord2 w]
    change aop (F := F) (Pi.single (2 : Fin 3) c) 2 = 0
    rw [aop_coord2]

/-- `T_8` is zero action determined. -/
theorem T8_isZad : (T8 (F := F)).IsZad :=
  (LoopModule.isZad_iff (T8 (F := F))).mpr T8_imx_le_S

/-- The defect of `T_8` is zero. -/
theorem T8_defect : (T8 (F := F)).defect = 0 :=
  (LoopModule.isZad_iff_defect_eq_zero (T8 (F := F))).mp T8_isZad


/-! ## Invariant subspaces and restriction of a `LoopModule` -/

section Restrict

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

/-- A subspace of a `LoopModule` is invariant if it is stable under the
vertex idempotents `e i`, the loop `x`, and the arrows `a j`. -/
structure Invariant (M : LoopModule k F V) (U : Submodule F V) : Prop where
  e_mem : ∀ (i : Fin (k + 1)) (v : V), v ∈ U → M.e i v ∈ U
  x_mem : ∀ (v : V), v ∈ U → M.x v ∈ U
  a_mem : ∀ (j : Fin k) (v : V), v ∈ U → M.a j v ∈ U

/-- Restriction of an endomorphism of `V` to an invariant subspace. -/
noncomputable def restrictOp {U : Submodule F V} (L : V →ₗ[F] V)
    (h : ∀ v : V, v ∈ U → L v ∈ U) : U →ₗ[F] U :=
  LinearMap.codRestrict U (L.comp U.subtype) (fun u => h u.1 u.2)

@[simp] lemma restrictOp_apply_coe {U : Submodule F V} (L : V →ₗ[F] V)
    (h : ∀ v : V, v ∈ U → L v ∈ U) (u : U) :
    ((restrictOp L h u : U) : V) = L u.1 := rfl

/-- Restriction of a `LoopModule` to an invariant subspace. -/
noncomputable def restrictModule (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) : LoopModule k F U where
  e := fun i => restrictOp (M.e i) (h.e_mem i)
  x := restrictOp M.x h.x_mem
  a := fun j => restrictOp (M.a j) (h.a_mem j)
  e_idem := by
    intro i
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe]
    exact M.e_apply_self i u.1
  e_orth := by
    intro i j hij
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe, LinearMap.zero_apply]
    exact M.e_apply_other hij u.1
  e_sum := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    have hsum := congrArg (fun f : V →ₗ[F] V => f u.1) M.e_sum
    simp only [LinearMap.sum_apply, LinearMap.id_apply] at hsum
    simpa only [LinearMap.sum_apply, restrictOp_apply_coe, Submodule.coe_sum,
      LinearMap.id_apply] using hsum
  x_e0 := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe]
    exact M.x_apply_e0 u.1
  e0_x := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe]
    exact M.e0_apply_x u.1
  x_sq := by
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe, LinearMap.zero_apply]
    exact M.x_apply_x u.1
  a_e := by
    intro j
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe]
    exact M.a_apply_e_succ j u.1
  e0_a := by
    intro j
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe]
    exact M.e0_apply_a j u.1
  x_a := by
    intro j
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe, LinearMap.zero_apply]
    exact M.x_apply_a j u.1
  a_x := by
    intro j
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe, LinearMap.zero_apply]
    exact M.a_apply_x j u.1
  a_a := by
    intro i j
    apply LinearMap.ext; intro u; apply Subtype.ext
    simp only [LinearMap.comp_apply, restrictOp_apply_coe, LinearMap.zero_apply]
    exact M.a_apply_a i j u.1

@[simp] lemma restrictModule_e_coe (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (i : Fin (k + 1)) (u : U) :
    (((restrictModule M h).e i u : U) : V) = M.e i u.1 := rfl

@[simp] lemma restrictModule_x_coe (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (u : U) :
    (((restrictModule M h).x u : U) : V) = M.x u.1 := rfl

@[simp] lemma restrictModule_a_coe (M : LoopModule k F V) {U : Submodule F V}
    (h : Invariant M U) (j : Fin k) (u : U) :
    (((restrictModule M h).a j u : U) : V) = M.a j u.1 := rfl

end Restrict


/-! ## Cyclic submodules of a `LoopModule` -/

section Cyclic

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

/-- The spanning set of the cyclic submodule generated by `w`:
the vectors `e_i w`, `x w` and `a_j w`. -/
def cycSet (M : LoopModule k F V) (w : V) : Set V :=
  (Set.range (fun i : Fin (k + 1) => M.e i w)) ∪ {M.x w} ∪
    (Set.range (fun j : Fin k => M.a j w))

/-- The cyclic `A_{0;k}`-submodule generated by `w`, i.e. the linear span of
`{e_i w} ∪ {x w} ∪ {a_j w}`.  (The identity is the sum of the vertex
idempotents, so `w` itself lies in this span.) -/
noncomputable def cyclicSubmodule (M : LoopModule k F V) (w : V) : Submodule F V :=
  Submodule.span F (cycSet M w)

lemma e_mem_cycSet (M : LoopModule k F V) (w : V) (i : Fin (k + 1)) :
    M.e i w ∈ cycSet M w :=
  Or.inl (Or.inl ⟨i, rfl⟩)

lemma x_mem_cycSet (M : LoopModule k F V) (w : V) :
    M.x w ∈ cycSet M w :=
  Or.inl (Or.inr rfl)

lemma a_mem_cycSet (M : LoopModule k F V) (w : V) (j : Fin k) :
    M.a j w ∈ cycSet M w :=
  Or.inr ⟨j, rfl⟩

lemma e_mem_cyclicSubmodule (M : LoopModule k F V) (w : V) (i : Fin (k + 1)) :
    M.e i w ∈ cyclicSubmodule M w :=
  Submodule.subset_span (e_mem_cycSet M w i)

lemma x_mem_cyclicSubmodule (M : LoopModule k F V) (w : V) :
    M.x w ∈ cyclicSubmodule M w :=
  Submodule.subset_span (x_mem_cycSet M w)

lemma a_mem_cyclicSubmodule (M : LoopModule k F V) (w : V) (j : Fin k) :
    M.a j w ∈ cyclicSubmodule M w :=
  Submodule.subset_span (a_mem_cycSet M w j)

/-- The cyclic submodule is stable under every `e i`. -/
lemma e_mem_cyclicSubmodule_of_mem (M : LoopModule k F V) (w : V)
    (i : Fin (k + 1)) {v : V} (hv : v ∈ cyclicSubmodule M w) :
    M.e i v ∈ cyclicSubmodule M w := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with (⟨j, rfl⟩ | rfl) | ⟨j, rfl⟩
    · by_cases h : i = j
      · rw [h, M.e_apply_self]
        exact e_mem_cyclicSubmodule M w j
      · rw [M.e_apply_other h]
        exact Submodule.zero_mem _
    · by_cases h : i = LoopModule.zeroIdx k
      · rw [h, M.e0_apply_x]
        exact x_mem_cyclicSubmodule M w
      · have hz : M.e i (M.x w) = 0 := by
          rw [← M.e0_apply_x w]
          exact M.e_apply_other h (M.x w)
        rw [hz]
        exact Submodule.zero_mem _
    · by_cases h : i = LoopModule.zeroIdx k
      · rw [h, M.e0_apply_a j w]
        exact a_mem_cyclicSubmodule M w j
      · rw [M.e_apply_a_of_ne_zero h j w]
        exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- The cyclic submodule is stable under the loop `x`. -/
lemma x_mem_cyclicSubmodule_of_mem (M : LoopModule k F V) (w : V) {v : V}
    (hv : v ∈ cyclicSubmodule M w) : M.x v ∈ cyclicSubmodule M w := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with (⟨j, rfl⟩ | rfl) | ⟨j, rfl⟩
    · by_cases h : j = LoopModule.zeroIdx k
      · rw [h, M.x_apply_e0]
        exact x_mem_cyclicSubmodule M w
      · have hz : M.x (M.e j w) = 0 := by
          rw [← M.x_apply_e0 (M.e j w)]
          have h0 : M.e (LoopModule.zeroIdx k) (M.e j w) = 0 :=
            M.e_apply_other (Ne.symm h) w
          rw [h0, map_zero]
        rw [hz]
        exact Submodule.zero_mem _
    · rw [M.x_apply_x]
      exact Submodule.zero_mem _
    · rw [M.x_apply_a j w]
      exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- The cyclic submodule is stable under every arrow `a j`. -/
lemma a_mem_cyclicSubmodule_of_mem (M : LoopModule k F V) (w : V)
    (j : Fin k) {v : V} (hv : v ∈ cyclicSubmodule M w) :
    M.a j v ∈ cyclicSubmodule M w := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with (⟨i, rfl⟩ | rfl) | ⟨i, rfl⟩
    · by_cases h : i = j.succ
      · rw [h, M.a_apply_e_succ j w]
        exact a_mem_cyclicSubmodule M w j
      · rw [M.a_apply_e_of_ne_succ h w]
        exact Submodule.zero_mem _
    · rw [M.a_apply_x j w]
      exact Submodule.zero_mem _
    · rw [M.a_apply_a j i w]
      exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- The cyclic submodule generated by `w` is an invariant subspace. -/
theorem cyclicSubmoduleInvariant (M : LoopModule k F V) (w : V) :
    Invariant M (cyclicSubmodule M w) where
  e_mem := fun i v hv => e_mem_cyclicSubmodule_of_mem M w i hv
  x_mem := fun v hv => x_mem_cyclicSubmodule_of_mem M w hv
  a_mem := fun j v hv => a_mem_cyclicSubmodule_of_mem M w j hv

/-- A `LoopModule` is cyclic if some vector generates it. -/
def IsCyclic (M : LoopModule k F V) : Prop :=
  ∃ w : V, cyclicSubmodule M w = ⊤

/-- The generator `w` of a cyclic module belongs to its own cyclic submodule. -/
lemma self_mem_cyclicSubmodule (M : LoopModule k F V) (w : V) :
    w ∈ cyclicSubmodule M w := by
  have hsum : (∑ i : Fin (k + 1), M.e i w) = w := by
    have h := congrArg (fun f : V →ₗ[F] V => f w) M.e_sum
    simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h
  have hmem : (∑ i : Fin (k + 1), M.e i w) ∈ cyclicSubmodule M w :=
    Submodule.sum_mem _ (fun i _ => e_mem_cyclicSubmodule M w i)
  rwa [hsum] at hmem

end Cyclic


/-! ## The three basis vectors of `T_8`, its cyclicity and its faithfulness -/

section T8Vectors

/-- The basis vector `v₀` of `T_8`. -/
def vec0 : Fin 3 → F := Pi.single 0 1

/-- The basis vector `v₁` of `T_8`. -/
def vec1 : Fin 3 → F := Pi.single 1 1

/-- The basis vector `v₂` of `T_8`. -/
def vec2 : Fin 3 → F := Pi.single 2 1

@[simp] lemma e0op_vec0 : e0op (F := F) vec0 = vec0 := by
  funext k; fin_cases k
  · change (e0op (F := F)) vec0 0 = vec0 0; rw [e0op_coord0]
  · change (e0op (F := F)) vec0 1 = vec0 1; rw [e0op_coord1]
  · change (e0op (F := F)) vec0 2 = vec0 2
    rw [e0op_coord2, vec0, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

@[simp] lemma e0op_vec1 : e0op (F := F) vec1 = vec1 := by
  funext k; fin_cases k
  · change (e0op (F := F)) vec1 0 = vec1 0; rw [e0op_coord0]
  · change (e0op (F := F)) vec1 1 = vec1 1; rw [e0op_coord1]
  · change (e0op (F := F)) vec1 2 = vec1 2
    rw [e0op_coord2, vec1, Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21]

@[simp] lemma e0op_vec2 : e0op (F := F) vec2 = 0 := by
  funext k; fin_cases k
  · change (e0op (F := F)) vec2 0 = 0; rw [e0op_coord0, vec2,
      Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02]
  · change (e0op (F := F)) vec2 1 = 0; rw [e0op_coord1, vec2,
      Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12]
  · change (e0op (F := F)) vec2 2 = 0; rw [e0op_coord2]

@[simp] lemma e1op_vec0 : e1op (F := F) vec0 = 0 := by
  funext k; fin_cases k
  · change (e1op (F := F)) vec0 0 = 0; rw [e1op_coord0]
  · change (e1op (F := F)) vec0 1 = 0; rw [e1op_coord1]
  · change (e1op (F := F)) vec0 2 = 0; rw [e1op_coord2, vec0,
      Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

@[simp] lemma e1op_vec1 : e1op (F := F) vec1 = 0 := by
  funext k; fin_cases k
  · change (e1op (F := F)) vec1 0 = 0; rw [e1op_coord0]
  · change (e1op (F := F)) vec1 1 = 0; rw [e1op_coord1]
  · change (e1op (F := F)) vec1 2 = 0; rw [e1op_coord2, vec1,
      Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21]

@[simp] lemma e1op_vec2 : e1op (F := F) vec2 = vec2 := by
  funext k; fin_cases k
  · change (e1op (F := F)) vec2 0 = vec2 0
    rw [e1op_coord0, vec2, Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02]
  · change (e1op (F := F)) vec2 1 = vec2 1
    rw [e1op_coord1, vec2, Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12]
  · change (e1op (F := F)) vec2 2 = vec2 2; rw [e1op_coord2]

@[simp] lemma xop_vec0 : xop (F := F) vec0 = 0 := by
  funext k; fin_cases k
  · change (xop (F := F)) vec0 0 = 0; rw [xop_coord0, vec0,
      Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10]
  · change (xop (F := F)) vec0 1 = 0; rw [xop_coord1]
  · change (xop (F := F)) vec0 2 = 0; rw [xop_coord2]

@[simp] lemma xop_vec1 : xop (F := F) vec1 = vec0 := by
  funext k; fin_cases k
  · change (xop (F := F)) vec1 0 = vec0 0; rw [xop_coord0]; rfl
  · change (xop (F := F)) vec1 1 = vec0 1
    rw [xop_coord1, vec0, Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10]
  · change (xop (F := F)) vec1 2 = vec0 2
    rw [xop_coord2, vec0, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

@[simp] lemma xop_vec2 : xop (F := F) vec2 = 0 := by
  funext k; fin_cases k
  · change (xop (F := F)) vec2 0 = 0; rw [xop_coord0, vec2,
      Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12]
  · change (xop (F := F)) vec2 1 = 0; rw [xop_coord1]
  · change (xop (F := F)) vec2 2 = 0; rw [xop_coord2]

@[simp] lemma aop_vec0 : aop (F := F) vec0 = 0 := by
  funext k; fin_cases k
  · change (aop (F := F)) vec0 0 = 0; rw [aop_coord0, vec0,
      Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]
  · change (aop (F := F)) vec0 1 = 0; rw [aop_coord1]
  · change (aop (F := F)) vec0 2 = 0; rw [aop_coord2]

@[simp] lemma aop_vec1 : aop (F := F) vec1 = 0 := by
  funext k; fin_cases k
  · change (aop (F := F)) vec1 0 = 0; rw [aop_coord0, vec1,
      Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21]
  · change (aop (F := F)) vec1 1 = 0; rw [aop_coord1]
  · change (aop (F := F)) vec1 2 = 0; rw [aop_coord2]

@[simp] lemma aop_vec2 : aop (F := F) vec2 = vec0 := by
  funext k; fin_cases k
  · change (aop (F := F)) vec2 0 = vec0 0; rw [aop_coord0]; rfl
  · change (aop (F := F)) vec2 1 = vec0 1
    rw [aop_coord1, vec0, Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10]
  · change (aop (F := F)) vec2 2 = vec0 2
    rw [aop_coord2, vec0, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20]

/-- A convenient form of the `e_0`-projection for `T_8`. -/
@[simp] lemma T8_e_idx0 : (T8 (F := F)).e 0 = e0op := by
  change eFam (F := F) 0 = e0op
  exact eFam_zero

@[simp] lemma T8_a_idx0 : (T8 (F := F)).a 0 = aop := rfl

/-- `T_8` is cyclic: `v₁ + v₂` generates it. -/
theorem T8_isCyclic : IsCyclic (T8 (F := F)) := by
  refine ⟨vec1 + vec2, ?_⟩
  rw [Submodule.eq_top_iff']
  intro x
  have hx : x = x 0 • vec0 + x 1 • vec1 + x 2 • vec2 := by
    funext k
    fin_cases k
    · change x 0 = ((x 0 • vec0 + x 1 • vec1 + x 2 • vec2 : Fin 3 → F)) 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
        Pi.single_eq_same, Pi.single_eq_of_ne (i := 1) (i' := 0) fin3_01,
        Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02, mul_one, mul_zero, add_zero]
    · change x 1 = ((x 0 • vec0 + x 1 • vec1 + x 2 • vec2 : Fin 3 → F)) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
        Pi.single_eq_same, Pi.single_eq_of_ne (i := 0) (i' := 1) fin3_10,
        Pi.single_eq_of_ne (i := 2) (i' := 1) fin3_12, mul_one, mul_zero, add_zero,
        zero_add]
    · change x 2 = ((x 0 • vec0 + x 1 • vec1 + x 2 • vec2 : Fin 3 → F)) 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec0, vec1, vec2,
        Pi.single_eq_same, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20,
        Pi.single_eq_of_ne (i := 1) (i' := 2) fin3_21, mul_one, mul_zero, add_zero,
        zero_add]
  rw [hx]
  have hew0 : (T8 (F := F)).x (vec1 + vec2) = vec0 := by
    rw [T8_x, map_add, xop_vec1, xop_vec2, add_zero]
  have hew1 : (T8 (F := F)).e (LoopModule.zeroIdx 1) (vec1 + vec2) = vec1 := by
    rw [T8_e_zero, map_add, e0op_vec1, e0op_vec2, add_zero]
  have hew2 : (T8 (F := F)).e 1 (vec1 + vec2) = vec2 := by
    rw [T8_e_one, map_add, e1op_vec1, e1op_vec2, zero_add]
  have hmem0 : vec0 ∈ cyclicSubmodule (T8 (F := F)) (vec1 + vec2) := by
    rw [← hew0]; exact x_mem_cyclicSubmodule _ _
  have hmem1 : vec1 ∈ cyclicSubmodule (T8 (F := F)) (vec1 + vec2) := by
    have h := e_mem_cyclicSubmodule (T8 (F := F)) (vec1 + vec2) (LoopModule.zeroIdx 1)
    rw [hew1] at h
    exact h
  have hmem2 : vec2 ∈ cyclicSubmodule (T8 (F := F)) (vec1 + vec2) := by
    have h := e_mem_cyclicSubmodule (T8 (F := F)) (vec1 + vec2) (1 : Fin (1 + 1))
    rw [hew2] at h
    exact h
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ (x 0) hmem0)
      (Submodule.smul_mem _ (x 1) hmem1))
    (Submodule.smul_mem _ (x 2) hmem2)

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

/-- Faithfulness of a `LoopModule`: the operators `e_i`, `x`, `a_j` are linearly
independent, i.e. the algebra map from the path algebra is injective. -/
def IsFaithful (M : LoopModule k F V) : Prop :=
  ∀ (ce : Fin (k + 1) → F) (cx : F) (ca : Fin k → F),
    (∑ i : Fin (k + 1), ce i • M.e i) + cx • M.x + (∑ j : Fin k, ca j • M.a j) = 0 →
      (∀ i, ce i = 0) ∧ cx = 0 ∧ (∀ j, ca j = 0)

/-- `T_8` is faithful: the four operators `e₁, e₂, x, a` are linearly independent. -/
theorem T8_isFaithful : IsFaithful (T8 (F := F)) := by
  intro ce cx ca h
  have hsumCe : (∑ i : Fin (1 + 1), ce i • (T8 (F := F)).e i) =
      ce 0 • e0op + ce 1 • e1op := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.succ_zero_eq_one, T8_e_idx0, T8_e_one, add_zero]
  have hsumCa : (∑ j : Fin 1, ca j • (T8 (F := F)).a j) = ca 0 • aop := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [T8_a_idx0, add_zero]
  have hsplit : ∀ v : Fin 3 → F,
      (((∑ i : Fin (1 + 1), ce i • (T8 (F := F)).e i) +
          cx • (T8 (F := F)).x +
        (∑ j : Fin 1, ca j • (T8 (F := F)).a j)) v) =
        (ce 0 • e0op v + ce 1 • e1op v) + cx • xop v + ca 0 • aop v := by
    intro v
    rw [hsumCe, hsumCa, T8_x]
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
  have e0 : (ce 0 • (e0op (F := F)) vec0 + ce 1 • (e1op (F := F)) vec0) + cx • (xop (F := F)) vec0 + ca 0 • (aop (F := F)) vec0 = 0 := by
    have hh := congrArg (fun L : (Fin 3 → F) →ₗ[F] (Fin 3 → F) => L vec0) h
    rw [hsplit vec0] at hh
    exact hh
  simp only [e0op_vec0, e1op_vec0, xop_vec0, aop_vec0, smul_zero, add_zero] at e0
  have hce0 : ce 0 = 0 := by
    have h0 := congrArg (fun w : Fin 3 → F => w 0) e0
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec0, Pi.single_eq_same, mul_one] using h0
  have e1 : (ce 0 • (e0op (F := F)) vec1 + ce 1 • (e1op (F := F)) vec1) + cx • (xop (F := F)) vec1 + ca 0 • (aop (F := F)) vec1 = 0 := by
    have hh := congrArg (fun L : (Fin 3 → F) →ₗ[F] (Fin 3 → F) => L vec1) h
    rw [hsplit vec1] at hh
    exact hh
  simp only [e0op_vec1, e1op_vec1, xop_vec1, aop_vec1, hce0, zero_smul, zero_add] at e1
  have hcx : cx = 0 := by
    have h0 := congrArg (fun w : Fin 3 → F => w 0) e1
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec0,
      Pi.single_eq_same, mul_one, mul_zero, add_zero, zero_add] using h0
  have e2 : (ce 0 • (e0op (F := F)) vec2 + ce 1 • (e1op (F := F)) vec2) + cx • (xop (F := F)) vec2 + ca 0 • (aop (F := F)) vec2 = 0 := by
    have hh := congrArg (fun L : (Fin 3 → F) →ₗ[F] (Fin 3 → F) => L vec2) h
    rw [hsplit vec2] at hh
    exact hh
  simp only [e0op_vec2, e1op_vec2, xop_vec2, aop_vec2, hce0, hcx, zero_smul,
    zero_add] at e2
  have hce1 : ce 1 = 0 := by
    have h2 := congrArg (fun w : Fin 3 → F => w 2) e2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec0, vec2,
      Pi.single_eq_same, Pi.single_eq_of_ne (i := 0) (i' := 2) fin3_20, mul_one,
      mul_zero, add_zero, zero_add] at h2
    exact h2
  have hca0 : ca 0 = 0 := by
    have h0 := congrArg (fun w : Fin 3 → F => w 0) e2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec0, vec2,
      Pi.single_eq_same, Pi.single_eq_of_ne (i := 2) (i' := 0) fin3_02, mul_one,
      mul_zero, add_zero] at h0
    simpa only [zero_add] using h0
  refine ⟨?_, hcx, ?_⟩
  · intro i; fin_cases i
    · exact hce0
    · exact hce1
  · intro j; fin_cases j
    exact hca0

end T8Vectors

end Sub
end LoopArrow
end Zpd
