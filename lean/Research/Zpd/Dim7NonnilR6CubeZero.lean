import Research.Zpd.Dim7NonnilR6Dims
import Research.Zpd.Dim7NonnilR3Common
import Research.Zpd.Dim7ModelProducts
import Research.Zpd.Dim7RadicalLift
import Research.Zpd.Dim7Classification

/-!
Single-file verification of the corrected R6 basis proof and all downstream
classification, kernel, main-value, and paper-wrapper assembly.
-/

/-!
# The corrected `r = 6` corner with vanishing cube

The quotient-tensor map already constructed in `Dim7NonnilBound` is used to
show that, when all triple products in the corner vanish, two quotient
representatives and their four products form a basis of the corner.
-/

open LinearMap
open FiniteDimensional
open Zpd.Dim7
open scoped TensorProduct

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZpdNonnilR6

variable {K : Type*} [Field K]

/-- All triple products in the Peirce corner vanish. -/
def CubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) : Prop :=
  ∀ x y z : ZpdPeirce.C (K := K) e,
    ((x : ZpdNonnil.AlgCarrier A) * (y : ZpdNonnil.AlgCarrier A)) *
      (z : ZpdNonnil.AlgCarrier A) = 0

/-- `C²` regarded as a submodule of the corner subtype `C`. -/
noncomputable def C2sub (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) :
    Submodule K (ZpdPeirce.C (K := K) e) :=
  Submodule.comap (ZpdPeirce.C (K := K) e).subtype (ZpdPeirce.C2 (K := K) e)

lemma finrank_C2sub (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) :
    Module.finrank K (C2sub (K := K) A e) =
      Module.finrank K (ZpdPeirce.C2 (K := K) e) :=
  LinearEquiv.finrank_eq
    (Submodule.comapSubtypeEquivOfLe (ZpdPeirce.C2_le_C e he))

lemma C2_le_LC_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e) :
    ZpdPeirce.C2 (K := K) e ≤ ZpdPeirce.LC (K := K) e := by
  rw [ZpdPeirce.C2, ZpdPeirce.mulSpan, Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [ZpdPeirce.LC]
  change (u * v ∈ ZpdPeirce.C (K := K) e) ∧
    ∀ w ∈ ZpdPeirce.C (K := K) e, (u * v) * w = 0
  refine ⟨ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hu hv, ?_⟩
  intro w hw
  exact hcube ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩

lemma C2_le_RC_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e) :
    ZpdPeirce.C2 (K := K) e ≤ ZpdPeirce.RC (K := K) e := by
  rw [ZpdPeirce.C2, ZpdPeirce.mulSpan, Submodule.span_le]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [ZpdPeirce.RC]
  change (u * v ∈ ZpdPeirce.C (K := K) e) ∧
    ∀ w ∈ ZpdPeirce.C (K := K) e, w * (u * v) = 0
  refine ⟨ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hu hv, ?_⟩
  intro w hw
  rw [← mul_assoc]
  exact hcube ⟨w, hw⟩ ⟨u, hu⟩ ⟨v, hv⟩

lemma C2sub_eq_LCsub_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro z hz
    exact C2_le_LC_of_cubeZero A e he hcube hz
  · rw [finrank_C2sub A e he, ZpdNonnil.finrank_LCsub, hC2, hLC]

lemma C2sub_eq_RCsub_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hRC : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4) :
    C2sub (K := K) A e = ZpdNonnil.RCsub (K := K) A e := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro z hz
    exact C2_le_RC_of_cubeZero A e he hcube hz
  · rw [finrank_C2sub A e he, ZpdNonnil.finrank_RCsub, hC2, hRC]

lemma LCsub_eq_RCsub_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hRC : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4) :
    ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e :=
  (C2sub_eq_LCsub_of_cubeZero A e he hcube hC2 hLC).symm.trans
    (C2sub_eq_RCsub_of_cubeZero A e he hcube hC2 hRC)

/-! ## Transport the quotient-tensor map to one quotient -/

noncomputable def r6QuotTensorEquiv (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e) :
    (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ≃ₗ[K]
    (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.RCsub (K := K) A e) :=
  TensorProduct.congr (LinearEquiv.refl K _)
    (Submodule.quotEquivOfEq _ _ hLR)

noncomputable def r6TensorMap (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e) :
    (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) →ₗ[K]
    ZpdNonnil.AlgCarrier A :=
  (ZpdNonnil.mulCTensor A e).comp (r6QuotTensorEquiv A e hLR).toLinearMap

lemma r6TensorMap_tmul (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (x y : ZpdPeirce.C (K := K) e) :
    r6TensorMap (K := K) A e hLR
        (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) =
      (x : ZpdNonnil.AlgCarrier A) * (y : ZpdNonnil.AlgCarrier A) := by
  simp [r6TensorMap, r6QuotTensorEquiv]

lemma r6TensorMap_mem_C2 (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (t : (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e)) :
    r6TensorMap (K := K) A e hLR t ∈ ZpdPeirce.C2 (K := K) e := by
  change ZpdNonnil.mulCTensor (K := K) A e
    (r6QuotTensorEquiv (K := K) A e hLR t) ∈ ZpdPeirce.C2 (K := K) e
  rw [ZpdNonnil.C2_eq_range_mulCTensor]
  exact LinearMap.mem_range_self _ _

noncomputable def r6TensorCod (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e) :
    (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) →ₗ[K]
    ZpdPeirce.C2 (K := K) e :=
  (r6TensorMap A e hLR).codRestrict _ (r6TensorMap_mem_C2 A e hLR)

lemma r6FinrankQuotient (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Module.finrank K
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) = 2 := by
  have h := Submodule.finrank_quotient_add_finrank
    (ZpdNonnil.LCsub (K := K) A e)
  rw [ZpdNonnil.finrank_LCsub, hLC, hr] at h
  linarith

lemma r6FinrankTensorDomain (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Module.finrank K
      ((ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
        (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e)) = 4 := by
  rw [Module.finrank_tensorProduct, r6FinrankQuotient A e hr hLC]

lemma r6TensorCod_surjective (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e) :
    Function.Surjective (r6TensorCod (K := K) A e hLR) := by
  intro z
  have hz : (z : ZpdNonnil.AlgCarrier A) ∈
      (ZpdNonnil.mulCTensor (K := K) A e).range := by
    rw [← ZpdNonnil.C2_eq_range_mulCTensor A e]
    exact z.2
  obtain ⟨t, ht⟩ := hz
  obtain ⟨u, hu⟩ := (r6QuotTensorEquiv (K := K) A e hLR).surjective t
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change ZpdNonnil.mulCTensor (K := K) A e
    (r6QuotTensorEquiv (K := K) A e hLR u) = (z : ZpdNonnil.AlgCarrier A)
  rw [hu]
  exact ht

lemma r6TensorCod_injective (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Function.Injective (r6TensorCod (K := K) A e hLR) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
  · exact r6TensorCod_surjective A e hLR
  · rw [r6FinrankTensorDomain A e hr hLC, hC2]

noncomputable def r6TensorEquivC2 (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ⊗[K]
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) ≃ₗ[K]
    ZpdPeirce.C2 (K := K) e :=
  LinearEquiv.ofBijective (r6TensorCod A e hLR)
    ⟨r6TensorCod_injective A e hLR hr hC2 hLC, r6TensorCod_surjective A e hLR⟩

lemma r6TensorEquivC2_tmul (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (x y : ZpdPeirce.C (K := K) e) :
    ((r6TensorEquivC2 (K := K) A e hLR hr hC2 hLC
      (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) :
      ZpdPeirce.C2 (K := K) e) : ZpdNonnil.AlgCarrier A) =
    (x : ZpdNonnil.AlgCarrier A) * (y : ZpdNonnil.AlgCarrier A) := by
  change (r6TensorCod A e hLR
    (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) :
    ZpdNonnil.AlgCarrier A) = _
  exact r6TensorMap_tmul A e hLR x y

/-! ## Bases of the quotient and of `C²` -/

noncomputable def r6QuotientBasis (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Module.Basis (Fin 2) K
      (ZpdPeirce.C (K := K) e ⧸ ZpdNonnil.LCsub (K := K) A e) :=
  Module.finBasisOfFinrankEq K _ (r6FinrankQuotient A e hr hLC)

noncomputable def r6Rep (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) (i : Fin 2) :
    ZpdPeirce.C (K := K) e :=
  Classical.choose (Submodule.mkQ_surjective (ZpdNonnil.LCsub (K := K) A e)
    (r6QuotientBasis A e hr hLC i))

lemma r6mkRep (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) (i : Fin 2) :
    (ZpdNonnil.LCsub (K := K) A e).mkQ (r6Rep A e hr hLC i) =
      r6QuotientBasis A e hr hLC i :=
  Classical.choose_spec (Submodule.mkQ_surjective (ZpdNonnil.LCsub (K := K) A e)
    (r6QuotientBasis A e hr hLC i))

noncomputable def r6C2Basis (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Module.Basis (Fin 2 × Fin 2) K (ZpdPeirce.C2 (K := K) e) :=
  ((r6QuotientBasis A e hr hLC).tensorProduct
    (r6QuotientBasis A e hr hLC)).map (r6TensorEquivC2 A e hLR hr hC2 hLC)

lemma r6C2Basis_apply (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) (i j : Fin 2) :
    ((r6C2Basis A e hLR hr hC2 hLC (i, j) : ZpdPeirce.C2 (K := K) e) :
      ZpdNonnil.AlgCarrier A) =
    (r6Rep A e hr hLC i : ZpdNonnil.AlgCarrier A) *
      (r6Rep A e hr hLC j : ZpdNonnil.AlgCarrier A) := by
  rw [r6C2Basis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
  rw [← r6mkRep A e hr hLC i, ← r6mkRep A e hr hLC j]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
  exact r6TensorEquivC2_tmul A e hLR hr hC2 hLC _ _

/-! ## The six-element corner basis -/

noncomputable def r6C2subEquiv (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) :
    C2sub (K := K) A e ≃ₗ[K] ZpdPeirce.C2 (K := K) e :=
  Submodule.comapSubtypeEquivOfLe (ZpdPeirce.C2_le_C e he)

noncomputable def r6C2subBasis (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    Module.Basis (Fin 2 × Fin 2) K (C2sub (K := K) A e) :=
  (r6C2Basis A e hLR hr hC2 hLC).map (r6C2subEquiv A e he).symm

lemma r6C2subBasis_apply (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) (i j : Fin 2) :
    ((r6C2subBasis A e he hLR hr hC2 hLC (i, j) : ZpdPeirce.C (K := K) e) :
      ZpdNonnil.AlgCarrier A) =
    (r6Rep A e hr hLC i : ZpdNonnil.AlgCarrier A) *
      (r6Rep A e hr hLC j : ZpdNonnil.AlgCarrier A) := by
  have hmap := Module.Basis.map_apply (r6C2Basis A e hLR hr hC2 hLC)
    (r6C2subEquiv A e he).symm (i, j)
  have hmap' := congrArg (fun z : C2sub (K := K) A e =>
    ((z : ZpdPeirce.C (K := K) e) : ZpdNonnil.AlgCarrier A)) hmap
  refine hmap'.trans ?_
  exact r6C2Basis_apply A e hLR hr hC2 hLC i j

noncomputable def r6CornerFamily (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    (Fin 2 ⊕ (Fin 2 × Fin 2)) → ZpdPeirce.C (K := K) e :=
  Sum.elim (r6Rep A e hr hLC)
    (fun ij => (r6C2subBasis A e he hLR hr hC2 hLC ij : ZpdPeirce.C (K := K) e))

lemma r6CornerFamily_linearIndependent (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    LinearIndependent K (r6CornerFamily A e he hLR hr hC2 hLC) := by
  let L := ZpdNonnil.LCsub (K := K) A e
  let bQ := r6QuotientBasis A e hr hLC
  let x := r6Rep A e hr hLC
  let b2 := r6C2subBasis A e he hLR hr hC2 hLC
  have hxQ : LinearIndependent K (L.mkQ ∘ x) := by
    have hfun : L.mkQ ∘ x = bQ := by
      funext i
      exact r6mkRep A e hr hLC i
    rw [hfun]
    exact bQ.linearIndependent
  have hx : LinearIndependent K x := LinearIndependent.of_comp L.mkQ hxQ
  have hd : Disjoint (Submodule.span K (Set.range x)) L := by
    have h := Submodule.range_ker_disjoint (R := K) (v := x) (f := L.mkQ) hxQ
    rwa [Submodule.ker_mkQ] at h
  have hb2 : LinearIndependent K
      (fun ij => (b2 ij : ZpdPeirce.C (K := K) e)) := by
    convert b2.linearIndependent.map' (C2sub (K := K) A e).subtype
      (Submodule.ker_subtype _) using 1
    ext ij
    rfl
  have hspan : Submodule.span K (Set.range
      (fun ij => (b2 ij : ZpdPeirce.C (K := K) e))) = C2sub (K := K) A e := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨ij, rfl⟩
      exact (b2 ij).2
    · intro z hz
      let z' : C2sub (K := K) A e := ⟨z, hz⟩
      have hsum := congrArg (fun t : C2sub (K := K) A e =>
        (t : ZpdPeirce.C (K := K) e)) (b2.sum_repr z')
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
      change (∑ ij, (b2.repr z' ij) • (b2 ij : ZpdPeirce.C (K := K) e)) = z at hsum
      rw [← hsum]
      exact Submodule.sum_mem _ (fun ij _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨ij, rfl⟩))
  rw [linearIndependent_sum]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [r6CornerFamily, Function.comp_def, Sum.elim_inl, x] using hx
  · simpa only [r6CornerFamily, Function.comp_def, Sum.elim_inr, b2] using hb2
  · rw [show Submodule.span K (Set.range
        (r6CornerFamily A e he hLR hr hC2 hLC ∘ Sum.inr)) =
        C2sub (K := K) A e by
      simpa only [r6CornerFamily, Function.comp_def, Sum.elim_inr, b2] using hspan]
    dsimp only [L] at hd
    rw [← hC2L] at hd
    simpa only [r6CornerFamily, Function.comp_def, Sum.elim_inl, x, L] using hd

noncomputable def r6CornerBasis (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    Module.Basis (Fin 2 ⊕ (Fin 2 × Fin 2)) K (ZpdPeirce.C (K := K) e) :=
  basisOfLinearIndependentOfCardEqFinrank
    (r6CornerFamily_linearIndependent A e he hLR hr hC2 hLC hC2L)
    (by simp [hr])

def r6CornerIndexEquiv : (Fin 2 ⊕ (Fin 2 × Fin 2)) ≃ Fin 6 :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

noncomputable def r6CornerBasisFin (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e) :=
  (r6CornerBasis A e he hLR hr hC2 hLC hC2L).reindex r6CornerIndexEquiv

lemma r6CornerBasisFin_apply (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) (j : Fin 6) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L j =
      r6CornerFamily A e he hLR hr hC2 hLC (r6CornerIndexEquiv.symm j) := by
  simp only [r6CornerBasisFin, r6CornerBasis, Module.Basis.reindex_apply,
    coe_basisOfLinearIndependentOfCardEqFinrank]

lemma r6CornerBasisFin_zero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 0 = r6Rep A e hr hLC 0 := by
  have hidx : r6CornerIndexEquiv.symm (0 : Fin 6) = Sum.inl (0 : Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

lemma r6CornerBasisFin_one (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 1 = r6Rep A e hr hLC 1 := by
  have hidx : r6CornerIndexEquiv.symm (1 : Fin 6) = Sum.inl (1 : Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

lemma r6CornerBasisFin_two (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 2 =
      (r6C2subBasis A e he hLR hr hC2 hLC (0, 0) : ZpdPeirce.C (K := K) e) := by
  have hidx : r6CornerIndexEquiv.symm (2 : Fin 6) = Sum.inr ((0, 0) : Fin 2 × Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

lemma r6CornerBasisFin_three (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 3 =
      (r6C2subBasis A e he hLR hr hC2 hLC (0, 1) : ZpdPeirce.C (K := K) e) := by
  have hidx : r6CornerIndexEquiv.symm (3 : Fin 6) = Sum.inr ((0, 1) : Fin 2 × Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

lemma r6CornerBasisFin_four (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 4 =
      (r6C2subBasis A e he hLR hr hC2 hLC (1, 0) : ZpdPeirce.C (K := K) e) := by
  have hidx : r6CornerIndexEquiv.symm (4 : Fin 6) = Sum.inr ((1, 0) : Fin 2 × Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

lemma r6CornerBasisFin_five (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (hLR : ZpdNonnil.LCsub (K := K) A e = ZpdNonnil.RCsub (K := K) A e)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4)
    (hC2L : C2sub (K := K) A e = ZpdNonnil.LCsub (K := K) A e) :
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L 5 =
      (r6C2subBasis A e he hLR hr hC2 hLC (1, 1) : ZpdPeirce.C (K := K) e) := by
  have hidx : r6CornerIndexEquiv.symm (5 : Fin 6) = Sum.inr ((1, 1) : Fin 2 × Fin 2) := by
    apply (r6CornerIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6CornerBasisFin_apply, hidx]
  rfl

/-! ## Peirce assembly -/

def r6PeirceIndexEquiv : (Fin 1 ⊕ (Fin 0 ⊕ (Fin 0 ⊕ Fin 6))) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.sumCongr (Equiv.refl (Fin 0)) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

noncomputable def r6PeirceBasis (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    Module.Basis (Fin 7) K (ZpdNonnil.AlgCarrier A) :=
  (ZpdNonnil.peirceBasisGen (K := K) e he bS bX bY bC).reindex r6PeirceIndexEquiv

lemma r6PeirceBasis_zero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 0 = (bS 0 : ZpdNonnil.AlgCarrier A) := by
  have hidx : r6PeirceIndexEquiv.symm (0 : Fin 7) = Sum.inl (0 : Fin 1) := by
    apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
    apply Fin.ext
    rfl
  rw [r6PeirceBasis, Module.Basis.reindex_apply, hidx]
  exact ZpdNonnil.peirceBasisGen_apply_S (K := K) e he bS bX bY bC 0

lemma r6PeirceBasis_C (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e))
    (j : Fin 7) (i : Fin 6)
    (hidx : r6PeirceIndexEquiv.symm j = Sum.inr (Sum.inr (Sum.inr i))) :
    r6PeirceBasis A e he bS bX bY bC j = (bC i : ZpdNonnil.AlgCarrier A) := by
  rw [r6PeirceBasis, Module.Basis.reindex_apply, hidx]
  exact ZpdNonnil.peirceBasisGen_apply_C (K := K) e he bS bX bY bC i

lemma r6PeirceBasis_one (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 1 = (bC 0 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 1 0
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma r6PeirceBasis_two (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 2 = (bC 1 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 2 1
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma r6PeirceBasis_three (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 3 = (bC 2 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 3 2
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma r6PeirceBasis_four (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 4 = (bC 3 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 4 3
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma r6PeirceBasis_five (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 5 = (bC 4 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 5 4
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma r6PeirceBasis_six (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e)
    (bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e)) :
    r6PeirceBasis A e he bS bX bY bC 6 = (bC 5 : ZpdNonnil.AlgCarrier A) := by
  apply r6PeirceBasis_C A e he bS bX bY bC 6 5
  apply (r6PeirceIndexEquiv.symm_apply_eq).mpr
  apply Fin.ext
  rfl

lemma toV_mul_idempotent (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) :
    A.mul (ZpdNonnil.toV A e) (ZpdNonnil.toV A e) = ZpdNonnil.toV A e := by
  rw [← ZpdNonnil.toV_mul, he]

lemma toV_mul_eq_zero_left_C (A : Alg7 K) (e c : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
    A.mul (ZpdNonnil.toV A e) (ZpdNonnil.toV A c) = 0 := by
  rw [← ZpdNonnil.toV_zero A, ← ZpdNonnil.toV_mul]
  exact congrArg (ZpdNonnil.toV A) ((ZpdPeirce.mem_C_iff he c).mp hc).1

lemma toV_mul_eq_zero_right_C (A : Alg7 K) (e c : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
    A.mul (ZpdNonnil.toV A c) (ZpdNonnil.toV A e) = 0 := by
  rw [← ZpdNonnil.toV_zero A, ← ZpdNonnil.toV_mul]
  exact congrArg (ZpdNonnil.toV A) ((ZpdPeirce.mem_C_iff he c).mp hc).2

lemma toV_mul_eq_zero_left_C2 (A : Alg7 K) (e z c : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e)
    (hz : z ∈ ZpdPeirce.C2 (K := K) e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
    A.mul (ZpdNonnil.toV A z) (ZpdNonnil.toV A c) = 0 := by
  rw [← ZpdNonnil.toV_zero A, ← ZpdNonnil.toV_mul]
  apply congrArg (ZpdNonnil.toV A)
  have hz' := C2_le_LC_of_cubeZero A e he hcube hz
  rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin] at hz'
  exact hz'.2 c hc

lemma toV_mul_eq_zero_right_C2 (A : Alg7 K) (e z c : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hcube : CubeZero (K := K) A e)
    (hz : z ∈ ZpdPeirce.C2 (K := K) e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
    A.mul (ZpdNonnil.toV A c) (ZpdNonnil.toV A z) = 0 := by
  rw [← ZpdNonnil.toV_zero A, ← ZpdNonnil.toV_mul]
  apply congrArg (ZpdNonnil.toV A)
  have hz' := C2_le_RC_of_cubeZero A e he hcube hz
  rw [ZpdPeirce.RC, Submodule.mem_inf, ZpdPeirce.annRWithin] at hz'
  exact hz'.2 c hc

/-! ## The corrected positive `r = 6` branch -/

theorem isIso_R6_of_cubeZero (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hcube : CubeZero (K := K) A e) : IsIso A (R6 (K := K)) := by
  obtain ⟨hS, hX, hY, hC2, hLC, hRC⟩ :=
    ZpdNonnil.dimC_eq_six_corner_dims A e he hne hA hr
  have hC2L := C2sub_eq_LCsub_of_cubeZero A e he hcube hC2 hLC
  have hLR := LCsub_eq_RCsub_of_cubeZero A e he hcube hC2 hLC hRC
  have heS : e ∈ ZpdPeirce.S (K := K) e :=
    (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have heS_ne : (⟨e, heS⟩ : ZpdPeirce.S (K := K) e) ≠ 0 := by
    intro h
    exact hne (congrArg Subtype.val h)
  let bS : Module.Basis (Fin 1) K (ZpdPeirce.S (K := K) e) :=
    basisSingleton (Fin 1) (K := K) hS ⟨e, heS⟩ heS_ne
  let bX : Module.Basis (Fin 0) K (ZpdPeirce.X (K := K) e) :=
    Module.finBasisOfFinrankEq K _ hX
  let bY : Module.Basis (Fin 0) K (ZpdPeirce.Y (K := K) e) :=
    Module.finBasisOfFinrankEq K _ hY
  let bC : Module.Basis (Fin 6) K (ZpdPeirce.C (K := K) e) :=
    r6CornerBasisFin A e he hLR hr hC2 hLC hC2L
  let bA : Module.Basis (Fin 7) K (ZpdNonnil.AlgCarrier A) :=
    r6PeirceBasis A e he bS bX bY bC
  let x0 : ZpdNonnil.AlgCarrier A := (r6Rep A e hr hLC 0 : ZpdPeirce.C (K := K) e)
  let x1 : ZpdNonnil.AlgCarrier A := (r6Rep A e hr hLC 1 : ZpdPeirce.C (K := K) e)
  have hbS0 : (bS 0 : ZpdNonnil.AlgCarrier A) = e := by
    simp [bS]
  have hbC0 : (bC 0 : ZpdNonnil.AlgCarrier A) = x0 := by
    dsimp [bC]
    exact congrArg Subtype.val (r6CornerBasisFin_zero A e he hLR hr hC2 hLC hC2L)
  have hbC1 : (bC 1 : ZpdNonnil.AlgCarrier A) = x1 := by
    dsimp [bC]
    exact congrArg Subtype.val (r6CornerBasisFin_one A e he hLR hr hC2 hLC hC2L)
  have hbC2 : (bC 2 : ZpdNonnil.AlgCarrier A) = x0 * x0 := by
    dsimp [bC]
    refine (congrArg Subtype.val
      (r6CornerBasisFin_two A e he hLR hr hC2 hLC hC2L)).trans ?_
    exact r6C2subBasis_apply A e he hLR hr hC2 hLC 0 0
  have hbC3 : (bC 3 : ZpdNonnil.AlgCarrier A) = x0 * x1 := by
    dsimp [bC]
    refine (congrArg Subtype.val
      (r6CornerBasisFin_three A e he hLR hr hC2 hLC hC2L)).trans ?_
    exact r6C2subBasis_apply A e he hLR hr hC2 hLC 0 1
  have hbC4 : (bC 4 : ZpdNonnil.AlgCarrier A) = x1 * x0 := by
    dsimp [bC]
    refine (congrArg Subtype.val
      (r6CornerBasisFin_four A e he hLR hr hC2 hLC hC2L)).trans ?_
    exact r6C2subBasis_apply A e he hLR hr hC2 hLC 1 0
  have hbC5 : (bC 5 : ZpdNonnil.AlgCarrier A) = x1 * x1 := by
    dsimp [bC]
    refine (congrArg Subtype.val
      (r6CornerBasisFin_five A e he hLR hr hC2 hLC hC2L)).trans ?_
    exact r6C2subBasis_apply A e he hLR hr hC2 hLC 1 1
  let wc : Fin 7 → ZpdNonnil.AlgCarrier A :=
    ![e, x0, x1, x0 * x0, x0 * x1, x1 * x0, x1 * x1]
  have hwc (i : Fin 7) : wc i = bA i := by
    fin_cases i
    · change e = bA 0
      rw [show bA 0 = (bS 0 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_zero A e he bS bX bY bC]
      exact hbS0.symm
    · change x0 = bA 1
      rw [show bA 1 = (bC 0 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_one A e he bS bX bY bC]
      exact hbC0.symm
    · change x1 = bA 2
      rw [show bA 2 = (bC 1 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_two A e he bS bX bY bC]
      exact hbC1.symm
    · change x0 * x0 = bA 3
      rw [show bA 3 = (bC 2 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_three A e he bS bX bY bC]
      exact hbC2.symm
    · change x0 * x1 = bA 4
      rw [show bA 4 = (bC 3 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_four A e he bS bX bY bC]
      exact hbC3.symm
    · change x1 * x0 = bA 5
      rw [show bA 5 = (bC 4 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_five A e he bS bX bY bC]
      exact hbC4.symm
    · change x1 * x1 = bA 6
      rw [show bA 6 = (bC 5 : ZpdNonnil.AlgCarrier A) from
        r6PeirceBasis_six A e he bS bX bY bC]
      exact hbC5.symm
  have hwc_fun : wc = bA := funext hwc
  have hw_carrier : LinearIndependent K wc := by
    rw [hwc_fun]
    exact bA.linearIndependent
  let w : Fin 7 → V7 K := fun i => ZpdNonnil.toV A (wc i)
  have hw : LinearIndependent K w := by
    have hmap := hw_carrier.map' (ZpdNonnil.carrierEquiv A).toLinearMap
      (LinearMap.ker_eq_bot.mpr (ZpdNonnil.carrierEquiv A).injective)
    convert hmap using 1
    funext i
    rfl
  have hx0C : x0 ∈ ZpdPeirce.C (K := K) e := (r6Rep A e hr hLC 0).2
  have hx1C : x1 ∈ ZpdPeirce.C (K := K) e := (r6Rep A e hr hLC 1).2
  have hx00C : x0 * x0 ∈ ZpdPeirce.C (K := K) e :=
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hx0C hx0C
  have hx01C : x0 * x1 ∈ ZpdPeirce.C (K := K) e :=
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hx0C hx1C
  have hx10C : x1 * x0 ∈ ZpdPeirce.C (K := K) e :=
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hx1C hx0C
  have hx11C : x1 * x1 ∈ ZpdPeirce.C (K := K) e :=
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he hx1C hx1C
  have hx00C2 : x0 * x0 ∈ ZpdPeirce.C2 (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan hx0C hx0C
  have hx01C2 : x0 * x1 ∈ ZpdPeirce.C2 (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan hx0C hx1C
  have hx10C2 : x1 * x0 ∈ ZpdPeirce.C2 (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan hx1C hx0C
  have hx11C2 : x1 * x1 ∈ ZpdPeirce.C2 (K := K) e :=
    ZpdPeirce.mul_mem_mulSpan hx1C hx1C
  have heL (c : ZpdNonnil.AlgCarrier A) (hc : c ∈ ZpdPeirce.C (K := K) e) :
      A.mul (ZpdNonnil.toV A e) (ZpdNonnil.toV A c) = 0 :=
    toV_mul_eq_zero_left_C A e c he hc
  have heR (c : ZpdNonnil.AlgCarrier A) (hc : c ∈ ZpdPeirce.C (K := K) e) :
      A.mul (ZpdNonnil.toV A c) (ZpdNonnil.toV A e) = 0 :=
    toV_mul_eq_zero_right_C A e c he hc
  have hzeroL (z c : ZpdNonnil.AlgCarrier A)
      (hz : z ∈ ZpdPeirce.C2 (K := K) e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
      A.mul (ZpdNonnil.toV A z) (ZpdNonnil.toV A c) = 0 :=
    toV_mul_eq_zero_left_C2 A e z c he hcube hz hc
  have hzeroR (z c : ZpdNonnil.AlgCarrier A)
      (hz : z ∈ ZpdPeirce.C2 (K := K) e) (hc : c ∈ ZpdPeirce.C (K := K) e) :
      A.mul (ZpdNonnil.toV A c) (ZpdNonnil.toV A z) = 0 :=
    toV_mul_eq_zero_right_C2 A e z c he hcube hz hc
  have hwc0 : wc 0 = e := rfl
  have hwc1 : wc 1 = x0 := rfl
  have hwc2 : wc 2 = x1 := rfl
  have hwc3 : wc 3 = x0 * x0 := rfl
  have hwc4 : wc 4 = x0 * x1 := rfl
  have hwc5 : wc 5 = x1 * x0 := rfl
  have hwc6 : wc 6 = x1 * x1 := rfl
  have h00 : A.mul (ZpdNonnil.toV A e) (ZpdNonnil.toV A e) =
      ZpdNonnil.toV A e :=
    toV_mul_idempotent A e he
  have h11 : A.mul (ZpdNonnil.toV A x0) (ZpdNonnil.toV A x0) =
      ZpdNonnil.toV A (x0 * x0) :=
    (ZpdNonnil.toV_mul A x0 x0).symm
  have h12 : A.mul (ZpdNonnil.toV A x0) (ZpdNonnil.toV A x1) =
      ZpdNonnil.toV A (x0 * x1) :=
    (ZpdNonnil.toV_mul A x0 x1).symm
  have h21 : A.mul (ZpdNonnil.toV A x1) (ZpdNonnil.toV A x0) =
      ZpdNonnil.toV A (x1 * x0) :=
    (ZpdNonnil.toV_mul A x1 x0).symm
  have h22 : A.mul (ZpdNonnil.toV A x1) (ZpdNonnil.toV A x1) =
      ZpdNonnil.toV A (x1 * x1) :=
    (ZpdNonnil.toV_mul A x1 x1).symm
  have hprod : ∀ i j : Fin 7,
      A.mul (w i) (w j) = ∑ l : Fin 7, ((R6 (K := K)).n i j l : K) • w l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [w, R6, Alg7.ofTable, nR6, Fin.sum_univ_seven,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        hwc0, hwc1, hwc2, hwc3, hwc4, hwc5, hwc6,
        h00, h11, h12, h21, h22, heL, heR, hzeroL, hzeroR,
        hx0C, hx1C, hx00C, hx01C, hx10C, hx11C,
        hx00C2, hx01C2, hx10C2, hx11C2]
  exact ZpdNonnil.isIso_of_basis_table A (R6 (K := K)) w hw hprod

end ZpdNonnilR6


/-!
# Full coordinate assembly from the corrected nilpotent-corner `r = 6` step

The false arbitrary-idempotent branch is never used.  The radical-lift theorem
chooses an idempotent with nilpotent Peirce corner.  The positive table step
`C³ = 0 → IsIso A R6` is proved in `Dim7R6Basis`; this module discharges every
other classification, kernel, and main-value step.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7
open ZpdNonnilFinal
open ZpdDim7RadicalLift

namespace ZpdDim7CorrectedAssembly

variable {K : Type*} [Field K]

/-- The sole remaining mathematical input: the paper's tensor/nilpotency
argument in the `r = 6` corner. -/
def R6CubeZeroStatement (K : Type*) [Field K] : Prop :=
  ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) (he : e * e = e),
    e ≠ 0 → InDecompClass A →
    Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
    IsNilpotentPeirceCorner (K := K) e he →
    peirceCornerPow (K := K) e 2 = ⊥

/-- The positive multiplication-table input, already proved by the vendored
basis construction. -/
def R6BasisStatement (K : Type*) [Field K] : Prop :=
  ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) (he : e * e = e),
    e ≠ 0 → InDecompClass A →
    Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
    peirceCornerPow (K := K) e 2 = ⊥ → IsIso A (R6 (K := K))

/-- Corrected `r = 6` implication for the radical-lift idempotent. -/
def R6NilpotentCornerStatement (K : Type*) [Field K] : Prop :=
  ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A) (he : e * e = e),
    e ≠ 0 → InDecompClass A →
    Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
    IsNilpotentPeirceCorner (K := K) e he → IsIso A (R6 (K := K))

/-- Ambient `C³ = 0` is equivalent to vanishing of every triple product. -/
theorem peirceCornerPow_two_eq_bot_iff_cubeZero {A : Alg7 K}
    (e : ZpdNonnil.AlgCarrier A) (he : e * e = e) :
    peirceCornerPow (K := K) e 2 = ⊥ ↔ ZpdNonnilR6.CubeZero (K := K) A e := by
  constructor
  · intro h x y z
    exact triple_mul_eq_zero_of_peirceCornerPow_two_eq_bot h x.2 y.2 z.2
  · intro hcube
    apply le_antisymm
    · rw [peirceCornerPow_two, ZpdPeirce.mulSpan, Submodule.span_le]
      rintro t ⟨u, hu, v, hv, rfl⟩
      have huLC := ZpdNonnilR6.C2_le_LC_of_cubeZero A e he hcube hu
      have hzero : u * v = 0 := by
        rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin] at huLC
        exact huLC.2 v hv
      exact (Submodule.mem_bot _).mpr hzero
    · exact bot_le

/-- Unconditional positive basis-table half of the corrected `r = 6` branch. -/
theorem r6_basis : R6BasisStatement K := by
  intro A e he hne hA hr hcube
  exact ZpdNonnilR6.isIso_R6_of_cubeZero A e he hne hA hr
    ((peirceCornerPow_two_eq_bot_iff_cubeZero e he).mp hcube)

/-- Combine nilpotence-to-cube-zero with the proved table construction. -/
theorem r6_nilpotentCorner_of_cubeZero
    (hcube : R6CubeZeroStatement K) : R6NilpotentCornerStatement K := by
  intro A e he hne hA hr hnil
  exact r6_basis A e he hne hA hr (hcube A e he hne hA hr hnil)

/-- Eight-way non-nilpotent classification from the corrected `r = 6` branch. -/
theorem thm_nonnilpotent_disjunction_of_nilpotentCorner_R6
    (hR6 : R6NilpotentCornerStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) := by
  obtain ⟨e, hne, he, m, hm⟩ :=
    exists_nonzero_idempotent_nilpotent_peirceCorner_alg7 A hnon
  have hnil : IsNilpotentPeirceCorner (K := K) e he := ⟨m, hm⟩
  have h5 := ZpdNonnil.finrank_C_ne_five A e he hne hA
  rcases ZpdNonnil.dimC_cases A e he hne hA with h2 | h3 | h4 | h5' | h6
  · exact Or.inl (ZpdNonnil.isIso_R2_of_finrank_C_two A e he hne hA h2)
  · rcases ZpdNonnil.r3_classification A e he hne hA h3 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases ZpdNonnil.r4_isIso_trichotomy A e he hne hA h4 with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inl h)
  · exact absurd h5' h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hR6 A e he hne hA h6 hnil)))))))

/-- Exact-one non-nilpotent classification from the corrected branch. -/
theorem nonNilpotent_classification_of_nilpotentCorner_R6
    (hR6 : R6NilpotentCornerStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  rcases thm_nonnilpotent_disjunction_of_nilpotentCorner_R6 hR6 A hnon hA with
    h | h | h | h | h | h | h | h
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 0)
      (by simpa only [nonnilModel8_zero] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 1)
      (by simpa only [nonnilModel8_one] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 2)
      (by simpa only [nonnilModel8_two] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 3)
      (by simpa only [nonnilModel8_three] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 4)
      (by simpa only [nonnilModel8_four] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 5)
      (by simpa only [nonnilModel8_five] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 6)
      (by simpa only [nonnilModel8_six] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 7)
      (by simpa only [nonnilModel8_seven] using h)

/-- Full thirteen-model disjunction from the corrected branch. -/
theorem isModel13_of_nilpotentCorner_R6
    (hR6 : R6NilpotentCornerStatement K)
    (A : Alg7 K) (hA : InDecompClass A) :
    ZpdDim7Assembly.IsModel13 (K := K) A := by
  by_cases hnilA : IsNilpotentAlg A
  · rcases ZpdDim7Classification.thm_nilpotent A hnilA hA with h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · have hnon : IsNonNilpotentAlg A := hnilA
    rcases thm_nonnilpotent_disjunction_of_nilpotentCorner_R6 hR6 A hnon hA with
      h | h | h | h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)

/-- Classwise values and the `41 ∨ 40` conclusion of `thm:main`. -/
theorem thm_main_of_nilpotentCorner_R6
    (hR6 : R6NilpotentCornerStatement K)
    {A : Alg7 K} (hA : InDecompClass A) :
    ((IsIso A (R2 (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3b (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3c (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3d (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nall (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nmn (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nml (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nnl (K := K)) → mAlg A = 41) ∧
      (IsIso A (Ndist (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3a (K := K)) → mAlg A = 40) ∧
      (IsIso A (R4i (K := K)) → mAlg A = 40) ∧
      (IsIso A (R4p (K := K)) → mAlg A = 40) ∧
      (IsIso A (R6 (K := K)) → mAlg A = 40)) ∧
      (mAlg A = 41 ∨ mAlg A = 40) :=
  ZpdDim7Assembly.thm_main_of_classification
    (isModel13_of_nilpotentCorner_R6 hR6) hA

/-- Every-decomposition normal forms of `thm:kernels`. -/
theorem thm_kernels_of_nilpotentCorner_R6
    (hR6 : R6NilpotentCornerStatement K)
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  ZpdDim7Assembly.thm_kernels_of_classification
    (isModel13_of_nilpotentCorner_R6 hR6) hA D bX bY

/-! One-argument forms: only nilpotence-to-cube-zero remains. -/

theorem thm_nonnilpotent_disjunction_of_cubeZero
    (hcube : R6CubeZeroStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) :=
  thm_nonnilpotent_disjunction_of_nilpotentCorner_R6
    (r6_nilpotentCorner_of_cubeZero hcube) A hnon hA

theorem nonNilpotent_classification_of_cubeZero
    (hcube : R6CubeZeroStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) :=
  nonNilpotent_classification_of_nilpotentCorner_R6
    (r6_nilpotentCorner_of_cubeZero hcube) A hnon hA

theorem isModel13_of_cubeZero (hcube : R6CubeZeroStatement K)
    (A : Alg7 K) (hA : InDecompClass A) :
    ZpdDim7Assembly.IsModel13 (K := K) A :=
  isModel13_of_nilpotentCorner_R6 (r6_nilpotentCorner_of_cubeZero hcube) A hA

theorem thm_main_of_cubeZero (hcube : R6CubeZeroStatement K)
    {A : Alg7 K} (hA : InDecompClass A) : mAlg A = 41 ∨ mAlg A = 40 :=
  (thm_main_of_nilpotentCorner_R6 (r6_nilpotentCorner_of_cubeZero hcube) hA).2

theorem thm_kernels_of_cubeZero (hcube : R6CubeZeroStatement K)
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  thm_kernels_of_nilpotentCorner_R6 (r6_nilpotentCorner_of_cubeZero hcube) hA D bX bY

end ZpdDim7CorrectedAssembly

namespace Zpd.PaperAffineRankDim7

open ZpdDim7CorrectedAssembly

variable {K : Type*} [Field K]

/-- Paper-level corrected non-nilpotent classification, conditional only on
nilpotence-to-cube-zero in the `r = 6` corner. -/
theorem paper_thm_nonnilpotent_of_cubeZero (hcube : R6CubeZeroStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) :=
  thm_nonnilpotent_disjunction_of_cubeZero hcube A hnon hA

/-- Paper-level exact-one corrected non-nilpotent classification. -/
theorem paper_thm_nonnilpotent_exact_one_of_cubeZero
    (hcube : R6CubeZeroStatement K)
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) :=
  nonNilpotent_classification_of_cubeZero hcube A hnon hA

/-- Paper-level `thm:main`, with only the corrected tensor step as input. -/
theorem paper_thm_main_of_cubeZero (hcube : R6CubeZeroStatement K)
    {A : Alg7 K} (hA : InDecompClass A) : mAlg A = 41 ∨ mAlg A = 40 :=
  thm_main_of_cubeZero hcube hA

/-- Paper-level `thm:kernels`, for every decomposition and all bases. -/
theorem paper_thm_kernels_of_cubeZero (hcube : R6CubeZeroStatement K)
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  thm_kernels_of_cubeZero hcube hA D bX bY

end Zpd.PaperAffineRankDim7
