import Research.Zpd.Dim7GenNonnilBase


/-!
# The dimension bound (3.6) for the square of the corner `C`

For an idempotent `e` in `AlgCarrier A`, multiplication on `C = e⟂ A e⟂`
factors through `(C / L_C) ⊗ (C / R_C)`, hence
`dim C² ≤ (dim C - dim L_C) * (dim C - dim R_C)`.
-/

open LinearMap
open scoped TensorProduct
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

section C2Bound

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- `LC` regarded as a submodule of the Peirce corner `C`. -/
noncomputable def LCsub : Submodule K (ZpdPeirce.C (K := K) e) :=
  Submodule.comap (ZpdPeirce.C (K := K) e).subtype (ZpdPeirce.LC (K := K) e)

/-- `RC` regarded as a submodule of the Peirce corner `C`. -/
noncomputable def RCsub : Submodule K (ZpdPeirce.C (K := K) e) :=
  Submodule.comap (ZpdPeirce.C (K := K) e).subtype (ZpdPeirce.RC (K := K) e)

lemma mem_LCsub {c : ZpdPeirce.C (K := K) e} :
    c ∈ LCsub (K := K) A e ↔ (c : AlgCarrier A) ∈ ZpdPeirce.LC (K := K) e := Iff.rfl

lemma mem_RCsub {c : ZpdPeirce.C (K := K) e} :
    c ∈ RCsub (K := K) A e ↔ (c : AlgCarrier A) ∈ ZpdPeirce.RC (K := K) e := Iff.rfl

lemma finrank_LCsub :
    Module.finrank K (LCsub (K := K) A e) =
      Module.finrank K (ZpdPeirce.LC (K := K) e) := by
  apply LinearEquiv.finrank_eq
  refine
    { toFun := fun x : LCsub (K := K) A e =>
        ⟨(x.1 : AlgCarrier A), x.2⟩
      invFun := fun y : ZpdPeirce.LC (K := K) e =>
        ⟨⟨(y.1 : AlgCarrier A), y.2.1⟩, y.2⟩
      map_add' := by intro x y; ext; rfl
      map_smul' := by intro c x; ext; rfl
      left_inv := by intro x; ext; rfl
      right_inv := by intro y; ext; rfl }

lemma finrank_RCsub :
    Module.finrank K (RCsub (K := K) A e) =
      Module.finrank K (ZpdPeirce.RC (K := K) e) := by
  apply LinearEquiv.finrank_eq
  refine
    { toFun := fun x : RCsub (K := K) A e =>
        ⟨(x.1 : AlgCarrier A), x.2⟩
      invFun := fun y : ZpdPeirce.RC (K := K) e =>
        ⟨⟨(y.1 : AlgCarrier A), y.2.1⟩, y.2⟩
      map_add' := by intro x y; ext; rfl
      map_smul' := by intro c x; ext; rfl
      left_inv := by intro x; ext; rfl
      right_inv := by intro y; ext; rfl }

/-- The restricted multiplication `C × C → A` as a bilinear map. -/
noncomputable def mulCC :
    ZpdPeirce.C (K := K) e →ₗ[K] ZpdPeirce.C (K := K) e →ₗ[K] AlgCarrier A :=
  LinearMap.mk₂ K
    (fun x y : ZpdPeirce.C (K := K) e => (x : AlgCarrier A) * (y : AlgCarrier A))
    (by
      intro x x' y
      change (((x + x' : ZpdPeirce.C (K := K) e) : AlgCarrier A) * (y : AlgCarrier A)) =
        (x : AlgCarrier A) * (y : AlgCarrier A) + (x' : AlgCarrier A) * (y : AlgCarrier A)
      simp only [Submodule.coe_add, add_mul])
    (by
      intro c x y
      change (((c • x : ZpdPeirce.C (K := K) e) : AlgCarrier A) * (y : AlgCarrier A)) =
        c • ((x : AlgCarrier A) * (y : AlgCarrier A))
      simp only [Submodule.coe_smul, smul_mul_assoc])
    (by
      intro x y y'
      change ((x : AlgCarrier A) * ((y + y' : ZpdPeirce.C (K := K) e) : AlgCarrier A)) =
        (x : AlgCarrier A) * (y : AlgCarrier A) + (x : AlgCarrier A) * (y' : AlgCarrier A)
      simp only [Submodule.coe_add, mul_add])
    (by
      intro c x y
      change ((x : AlgCarrier A) * ((c • y : ZpdPeirce.C (K := K) e) : AlgCarrier A)) =
        c • ((x : AlgCarrier A) * (y : AlgCarrier A))
      simp only [Submodule.coe_smul, mul_smul_comm])

@[simp] lemma mulCC_apply (x y : ZpdPeirce.C (K := K) e) :
    mulCC (K := K) (A := A) e x y = (x : AlgCarrier A) * (y : AlgCarrier A) := rfl

lemma LCsub_le_mulCC_ker :
    LCsub (K := K) A e ≤ (mulCC (K := K) (A := A) e).ker := by
  intro c hc
  rw [LinearMap.mem_ker]
  ext d
  have hcLC : (c : AlgCarrier A) ∈ ZpdPeirce.LC (K := K) e := hc
  have hc' : (c : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e ∧
      ∀ u ∈ ZpdPeirce.C (K := K) e, (c : AlgCarrier A) * u = 0 := by
    rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin] at hcLC
    exact hcLC
  exact hc'.2 (d : AlgCarrier A) d.2

lemma RCsub_le_mulCC_flip_ker :
    RCsub (K := K) A e ≤ (mulCC (K := K) (A := A) e).flip.ker := by
  intro c hc
  rw [LinearMap.mem_ker]
  ext d
  rw [LinearMap.flip_apply]
  change ((d : AlgCarrier A) * (c : AlgCarrier A)) = 0
  have hcRC : (c : AlgCarrier A) ∈ ZpdPeirce.RC (K := K) e := hc
  have hc' : (c : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e ∧
      ∀ u ∈ ZpdPeirce.C (K := K) e, u * (c : AlgCarrier A) = 0 := by
    rw [ZpdPeirce.RC, Submodule.mem_inf, ZpdPeirce.annRWithin] at hcRC
    exact hcRC
  exact hc'.2 (d : AlgCarrier A) d.2

/-- The induced bilinear map `(C / L_C) × (C / R_C) → A`. -/
noncomputable def mulCQ :
    (ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) →ₗ[K]
      (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e) →ₗ[K] AlgCarrier A :=
  LinearMap.liftQ₂ (LCsub (K := K) A e) (RCsub (K := K) A e)
    (mulCC (K := K) (A := A) e) (LCsub_le_mulCC_ker A e) (RCsub_le_mulCC_flip_ker A e)

/-- The associated tensor map `(C / L_C) ⊗ (C / R_C) → A`. -/
noncomputable def mulCTensor :
    (ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e) →ₗ[K] AlgCarrier A :=
  TensorProduct.lift (mulCQ A e)

@[simp] lemma mulCTensor_tmul (u v : ZpdPeirce.C (K := K) e) :
    mulCTensor (K := K) (A := A) e
        (Submodule.Quotient.mk u ⊗ₜ[K] Submodule.Quotient.mk v) =
      (u : AlgCarrier A) * (v : AlgCarrier A) := by
  rw [mulCTensor, TensorProduct.lift.tmul, mulCQ, LinearMap.liftQ₂_mk]
  rfl

lemma C2_eq_range_mulCTensor :
    ZpdPeirce.C2 (K := K) e = (mulCTensor (K := K) (A := A) e).range := by
  apply le_antisymm
  · change ZpdPeirce.mulSpan (ZpdPeirce.C (K := K) e) (ZpdPeirce.C (K := K) e) ≤ _
    rw [ZpdPeirce.mulSpan]
    apply Submodule.span_le.mpr
    rintro z ⟨u, hu, v, hv, rfl⟩
    refine ⟨Submodule.Quotient.mk (⟨u, hu⟩ : ZpdPeirce.C (K := K) e) ⊗ₜ[K]
      Submodule.Quotient.mk (⟨v, hv⟩ : ZpdPeirce.C (K := K) e), ?_⟩
    rw [mulCTensor_tmul]
  · rintro z ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | tmul m n =>
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (LCsub (K := K) A e) m
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (RCsub (K := K) A e) n
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, mulCTensor_tmul]
        exact Submodule.subset_span ⟨u, u.2, v, v.2, rfl⟩
    | zero =>
        exact Submodule.zero_mem _
    | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy

lemma finrank_C2_le_product :
    Module.finrank K (ZpdPeirce.C2 (K := K) e) ≤
      (Module.finrank K (ZpdPeirce.C (K := K) e) -
          Module.finrank K (ZpdPeirce.LC (K := K) e)) *
        (Module.finrank K (ZpdPeirce.C (K := K) e) -
          Module.finrank K (ZpdPeirce.RC (K := K) e)) := by
  rw [C2_eq_range_mulCTensor A e]
  have h1 : Module.finrank K ((mulCTensor (K := K) (A := A) e).range) ≤
      Module.finrank K ((ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) ⊗[K]
        (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e)) :=
    LinearMap.finrank_range_le (mulCTensor (K := K) (A := A) e)
  have h2 : Module.finrank K ((ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) ⊗[K]
        (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e)) =
      Module.finrank K (ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) *
        Module.finrank K (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e) :=
    Module.finrank_tensorProduct
  have hqL : Module.finrank K (ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) =
      Module.finrank K (ZpdPeirce.C (K := K) e) -
        Module.finrank K (ZpdPeirce.LC (K := K) e) := by
    have h := Nat.eq_sub_of_add_eq
      (Submodule.finrank_quotient_add_finrank (LCsub (K := K) A e))
    rw [finrank_LCsub] at h
    exact h
  have hqR : Module.finrank K (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e) =
      Module.finrank K (ZpdPeirce.C (K := K) e) -
        Module.finrank K (ZpdPeirce.RC (K := K) e) := by
    have h := Nat.eq_sub_of_add_eq
      (Submodule.finrank_quotient_add_finrank (RCsub (K := K) A e))
    rw [finrank_RCsub] at h
    exact h
  calc Module.finrank K (mulCTensor (K := K) (A := A) e).range
      ≤ Module.finrank K ((ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) ⊗[K]
          (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e)) := h1
    _ = Module.finrank K (ZpdPeirce.C (K := K) e ⧸ LCsub (K := K) A e) *
          Module.finrank K (ZpdPeirce.C (K := K) e ⧸ RCsub (K := K) A e) := h2
    _ = _ := by rw [hqL, hqR]

end C2Bound

end ZpdGenNonnil
