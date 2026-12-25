import Research.Zpd.Dim8SplitExtension
import Research.Zpd.Dim8BlockModelsExtra
import Research.Zpd.Dim8BlocksMain
import Research.Zpd.Dim8BlocksHigh
import Research.Zpd.Dim8BlockRelabel
import Research.Zpd.Dim8LoopSupport

/-!
# The `t = 2` field-field branches of Proposition `prop:blocks`

This module proves the two remaining exact model isomorphisms of the `t = 2`
stratum:

* a radical concentrated in one `(some i, some j)`, `i ≠ j`, field corner of
  dimension two gives `A ≃ₐ M₂(F) × B_parallel(F)`;
* a radical equal to the sum of the two opposite corners `(some i, some j)` and
  `(some j, some i)`, each of dimension one, gives `A ≃ₐ M₂(F) × A₄(F)`.

Both use the split square-zero extension toolkit `splitExtensionAlgEquiv` and
the coordinate relabeling `blockPermEquiv`.
-/

open scoped RightActions
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

universe u v

namespace Zpd
namespace Dim8T2Field

open Dim8BlocksFwd Dim8BlocksMain Dim8BlocksHigh Dim8BlockModels Dim8BlockInvariants
open Dim8BlockRelabel Dim8SplitExtension Dim8LoopSupport

noncomputable section

variable {F : Type u} [Field F]

/-! ## Global module instances for the `B_parallel` and `A₄` models -/

section BParallelInstances

instance bParLeftSMulGlobal : SMul (F × F) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst F F)

instance bParRightSMulGlobal : SMul (F × F)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (bParRightHom F)

instance bParLeftModuleGlobal : Module (F × F) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (RingHom.fst F F)

instance bParRightModuleGlobal : Module (F × F)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (bParRightHom F)

instance bParLeftDistribMulActionGlobal : DistribMulAction (F × F) (Fin 2 → F) :=
  DistribMulAction.compHom (Fin 2 → F) (RingHom.fst F F).toMonoidHom

instance bParRightDistribMulActionGlobal : DistribMulAction (F × F)ᵐᵒᵖ (Fin 2 → F) :=
  DistribMulAction.compHom (Fin 2 → F) (bParRightHom F).toMonoidHom

instance bParSMulCommClassGlobal : SMulCommClass (F × F) (F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_comm r s m := by
    change r.1 • (s.unop.2 • m) = s.unop.2 • (r.1 • m)
    exact smul_comm r.1 s.unop.2 m

instance bParLeftScalarTowerGlobal : IsScalarTower F (F × F) (Fin 2 → F) where
  smul_assoc c r m := by
    rcases r with ⟨r₁, r₂⟩
    change (c * r₁) • m = c • (r₁ • m)
    exact smul_assoc c r₁ m

instance bParRightScalarTowerGlobal : IsScalarTower F (F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc c s m := by
    rcases s with ⟨s₁, s₂⟩
    change (c * s₂) • m = c • (s₂ • m)
    exact smul_assoc c s₂ m

instance bParFiniteDimensionalGlobal : FiniteDimensional F (BParallel F) :=
  Module.finite_of_finrank_pos (by rw [finrank_BParallel]; norm_num)

end BParallelInstances

section A4Instances

instance a4RightSMulGlobal : SMul (F × F)ᵐᵒᵖ (F × F) :=
  SMul.comp (F × F) (a4RightHom F)

instance a4RightModuleGlobal : Module (F × F)ᵐᵒᵖ (F × F) :=
  Module.compHom (F × F) (a4RightHom F)

instance a4RightDistribMulActionGlobal : DistribMulAction (F × F)ᵐᵒᵖ (F × F) :=
  DistribMulAction.compHom (F × F) (a4RightHom F).toMonoidHom

instance a4SMulCommClassGlobal : SMulCommClass (F × F) (F × F)ᵐᵒᵖ (F × F) where
  smul_comm r s m := by
    change r * (a4RightHom F s * m) = a4RightHom F s * (r * m)
    ring

instance a4ScalarTowerGlobal : IsScalarTower F (F × F)ᵐᵒᵖ (F × F) where
  smul_assoc c s m := by
    change a4RightHom F (c • s) * m = c • (a4RightHom F s * m)
    have hmap : a4RightHom F (c • s) = c • a4RightHom F s := by
      apply Prod.ext <;> rfl
    rw [hmap, smul_mul_assoc]

instance a4FiniteDimensionalGlobal : FiniteDimensional F (A4 F) :=
  Module.finite_of_finrank_pos (by rw [finrank_A4]; norm_num)

end A4Instances

/-! ## Coordinate identification `Fin 2 → F ≃ₐ[F] F × F` -/

/-- Evaluation at the two coordinates, as an `F`-algebra equivalence. -/
def fin2CoordsAlgEquiv : (Fin 2 → F) ≃ₐ[F] F × F where
  toFun f := (f 0, f 1)
  invFun p := fun i => if i = 0 then p.1 else p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext <;> rfl
  map_add' f g := by
    apply Prod.ext <;> rfl
  map_mul' f g := by
    apply Prod.ext <;> rfl
  map_smul' c f := by
    apply Prod.ext <;> rfl

@[simp] lemma fin2CoordsAlgEquiv_apply (f : Fin 2 → F) :
    fin2CoordsAlgEquiv (F := F) f = (f 0, f 1) := rfl

/-! ## General block-quotient identities and scalar corner actions -/

/-- Right multiplication of a block-quotient element by a field idempotent
extracts the corresponding field coordinate as a scalar. -/
lemma blockQuot_mul_blockComp_some (t : ℕ) (i : Fin t) (b : BlockQuot F t) :
    b * blockComp (F := F) t (some i) =
      b.2 i • blockComp (F := F) t (some i) := by
  apply Prod.ext
  · change b.1 * (0 : Matrix (Fin 2) (Fin 2) F) =
      b.2 i • (0 : Matrix (Fin 2) (Fin 2) F)
    rw [mul_zero, smul_zero]
  · funext c
    change (b.2 * fieldOne (F := F) t i) c =
      (b.2 i • fieldOne (F := F) t i) c
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hc : c = i
    · subst hc
      simp only [fieldOne_apply, if_true, mul_one]
    · simp only [fieldOne_apply, if_neg hc, mul_zero]

/-- Left multiplication of a block-quotient element by a field idempotent
extracts the corresponding field coordinate as a scalar. -/
lemma blockQuot_blockComp_some_mul (t : ℕ) (i : Fin t) (b : BlockQuot F t) :
    blockComp (F := F) t (some i) * b =
      b.2 i • blockComp (F := F) t (some i) := by
  apply Prod.ext
  · change (0 : Matrix (Fin 2) (Fin 2) F) * b.1 =
      b.2 i • (0 : Matrix (Fin 2) (Fin 2) F)
    rw [zero_mul, smul_zero]
  · funext c
    change (fieldOne (F := F) t i * b.2) c =
      (b.2 i • fieldOne (F := F) t i) c
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hc : c = i
    · subst hc
      simp only [fieldOne_apply, if_true, one_mul, mul_one]
    · simp only [fieldOne_apply, if_neg hc, zero_mul, mul_zero]

/-- If `z` lies in the `(some i, some j)` corner of an ideal, left multiplication
by a lifted block element is scalar multiplication by the `i`-th field
coordinate. -/
lemma sigma_mul_of_field_corner {A : Type v} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) {i j : Fin t} {z : A}
    (hz : σ (blockComp (F := F) t (some i)) * z *
      σ (blockComp (F := F) t (some j)) = z) (b : BlockQuot F t) :
    σ b * z = b.2 i • z := by
  have hbe : σ b * σ (blockComp (F := F) t (some i)) =
      b.2 i • σ (blockComp (F := F) t (some i)) := by
    rw [← map_mul, blockQuot_mul_blockComp_some]
    exact map_smul σ _ _
  calc
    σ b * z = σ b * (σ (blockComp (F := F) t (some i)) * z *
        σ (blockComp (F := F) t (some j))) := by rw [hz]
    _ = (σ b * σ (blockComp (F := F) t (some i))) * z *
        σ (blockComp (F := F) t (some j)) := by noncomm_ring
    _ = (b.2 i • σ (blockComp (F := F) t (some i))) * z *
        σ (blockComp (F := F) t (some j)) := by rw [hbe]
    _ = b.2 i • (σ (blockComp (F := F) t (some i)) * z *
        σ (blockComp (F := F) t (some j))) := by
          rw [smul_mul_assoc, smul_mul_assoc]
    _ = b.2 i • z := by rw [hz]

/-- If `z` lies in the `(some i, some j)` corner of an ideal, right
multiplication by a lifted block element is scalar multiplication by the
`j`-th field coordinate. -/
lemma mul_sigma_of_field_corner {A : Type v} [Ring A] [Algebra F A] {t : ℕ}
    (σ : BlockQuot F t →ₐ[F] A) {i j : Fin t} {z : A}
    (hz : σ (blockComp (F := F) t (some i)) * z *
      σ (blockComp (F := F) t (some j)) = z) (b : BlockQuot F t) :
    z * σ b = b.2 j • z := by
  have hbe : σ (blockComp (F := F) t (some j)) * σ b =
      b.2 j • σ (blockComp (F := F) t (some j)) := by
    rw [← map_mul, blockQuot_blockComp_some_mul]
    exact map_smul σ _ _
  calc
    z * σ b = (σ (blockComp (F := F) t (some i)) * z *
        σ (blockComp (F := F) t (some j))) * σ b := by rw [hz]
    _ = σ (blockComp (F := F) t (some i)) * z *
        (σ (blockComp (F := F) t (some j)) * σ b) := by noncomm_ring
    _ = σ (blockComp (F := F) t (some i)) * z *
        (b.2 j • σ (blockComp (F := F) t (some j))) := by rw [hbe]
    _ = b.2 j • (σ (blockComp (F := F) t (some i)) * z *
        σ (blockComp (F := F) t (some j))) := by
          rw [mul_smul_comm]
    _ = b.2 j • z := by rw [hz]

/-! ## The `B_parallel` target quotient map and section -/

/-- The quotient map `M₂(F) × B_parallel(F) →ₐ M₂(F) × F²`. -/
def bParTargetQuot : (Matrix (Fin 2) (Fin 2) F × BParallel F) →ₐ[F] BlockQuot F 2 :=
  AlgHom.prod
    (AlgHom.fst F (Matrix (Fin 2) (Fin 2) F) (BParallel F))
    ((fin2CoordsAlgEquiv (F := F)).symm.toAlgHom.comp
      ((TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F)).comp
        (AlgHom.snd F (Matrix (Fin 2) (Fin 2) F) (BParallel F))))

/-- The section of `bParTargetQuot` induced by the diagonal embedding
`F² → B_parallel(F)`. -/
def bParTargetSect : BlockQuot F 2 →ₐ[F] (Matrix (Fin 2) (Fin 2) F × BParallel F) :=
  AlgHom.prod
    (AlgHom.fst F (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F))
    (((TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := Fin 2 → F)).comp
        (fin2CoordsAlgEquiv (F := F)).toAlgHom).comp
      (AlgHom.snd F (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F)))

lemma bParTargetQuot_sect (b : BlockQuot F 2) :
    bParTargetQuot (F := F) (bParTargetSect (F := F) b) = b := by
  apply Prod.ext
  · simp only [bParTargetQuot, bParTargetSect, AlgHom.prod_apply,
      AlgHom.fst_apply, AlgHom.comp_apply, AlgHom.snd_apply]
  · simp only [bParTargetQuot, bParTargetSect, AlgHom.prod_apply,
      AlgHom.comp_apply, AlgHom.snd_apply]
    change fin2CoordsAlgEquiv.symm
      (TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F)
        (TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := Fin 2 → F)
          (fin2CoordsAlgEquiv b.2))) = b.2
    rw [show TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F)
        (TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := Fin 2 → F)
          (fin2CoordsAlgEquiv b.2)) = fin2CoordsAlgEquiv b.2 from rfl]
    exact fin2CoordsAlgEquiv.symm_apply_apply b.2

/-- Membership in the kernel of the `B_parallel` target quotient. -/
lemma mem_bParTargetK_iff (z : Matrix (Fin 2) (Fin 2) F × BParallel F) :
    z ∈ RingHom.ker (bParTargetQuot (F := F)).toRingHom ↔
      z.1 = 0 ∧ z.2.fst = 0 := by
  constructor
  · intro hz
    have h0 : bParTargetQuot (F := F) z = 0 := by
      have hz' := (RingHom.mem_ker.mp hz)
      exact hz' 
    have h1 : z.1 = 0 := congrArg Prod.fst h0
    have h2 : fin2CoordsAlgEquiv.symm (TrivSqZeroExt.fstHom
        (S := F) (R := F × F) (M := Fin 2 → F) z.2) = 0 := congrArg Prod.snd h0
    have h3 : TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F) z.2 = 0 := by
      have hh : fin2CoordsAlgEquiv (fin2CoordsAlgEquiv.symm
          (TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F) z.2)) =
          fin2CoordsAlgEquiv 0 := by rw [h2]
      simpa only [AlgEquiv.apply_symm_apply, map_zero] using hh
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · exact h1
    · change fin2CoordsAlgEquiv.symm (TrivSqZeroExt.fstHom
        (S := F) (R := F × F) (M := Fin 2 → F) z.2) = 0
      rw [show TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := Fin 2 → F) z.2 =
          z.2.fst from rfl, h2]
      exact map_zero _

/-- The kernel of the `B_parallel` target quotient has square zero. -/
lemma bParTargetK_sq : RingHom.ker (bParTargetQuot (F := F)).toRingHom *
    RingHom.ker (bParTargetQuot (F := F)).toRingHom = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  obtain ⟨hx1, hx2⟩ := (mem_bParTargetK_iff (F := F) x).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_bParTargetK_iff (F := F) y).mp hy
  have hxval : x = (0, TrivSqZeroExt.inr x.2.snd) := by
    apply Prod.ext
    · exact hx1
    · apply TrivSqZeroExt.ext
      · exact hx2
      · rfl
  have hyval : y = (0, TrivSqZeroExt.inr y.2.snd) := by
    apply Prod.ext
    · exact hy1
    · apply TrivSqZeroExt.ext
      · exact hy2
      · rfl
  rw [hxval, hyval]
  apply Prod.ext
  · rw [Prod.fst_mul]
    change (0 : Matrix (Fin 2) (Fin 2) F) * 0 = 0
    rw [zero_mul]
  · change (TrivSqZeroExt.inr x.2.snd : BParallel F) *
      (TrivSqZeroExt.inr y.2.snd) = 0
    rw [TrivSqZeroExt.inr_mul_inr]

/-- Linear equivalence between the kernel of the `B_parallel` target quotient
and the two-dimensional radical layer `Fin 2 → F`. -/
def bParTargetKEquiv :
    idealSubmoduleF (F := F)
        (RingHom.ker (bParTargetQuot (F := F)).toRingHom) ≃ₗ[F]
      (Fin 2 → F) where
  toFun z := z.1.2.snd
  invFun v :=
    ⟨(0, TrivSqZeroExt.inr v), by
      change (0, TrivSqZeroExt.inr v) ∈
        RingHom.ker (bParTargetQuot (F := F)).toRingHom
      rw [mem_bParTargetK_iff]
      exact ⟨rfl, rfl⟩⟩
  map_add' z w := rfl
  map_smul' c z := rfl
  left_inv z := by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_bParTargetK_iff (F := F) z.1).mp z.2
    change (0, TrivSqZeroExt.inr (TrivSqZeroExt.snd z.1.2)) = z.1
    apply Prod.ext
    · exact h1.symm
    · apply TrivSqZeroExt.ext
      · exact h2.symm
      · rfl
  right_inv v := rfl

/-- The radical of the `B_parallel` target has `F`-dimension two. -/
lemma finrank_bParTargetK :
    Module.finrank F (idealSubmoduleF (F := F)
        (RingHom.ker (bParTargetQuot (F := F)).toRingHom)) = 2 := by
  have h := (bParTargetKEquiv (F := F)).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

/-! ## Canonical `B_parallel` branch at the `(some 0, some 1)` corner -/

/-- If the two-dimensional radical is the `(some 0, some 1)` corner, then
`A ≃ₐ M₂(F) × B_parallel(F)`. -/
theorem t2_bpar_canonical_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    (hsupport : idealSubmoduleF (F := F) (Ring.jacobson A) =
      peirceSub (F := F) (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        (Ring.jacobson A) (some 0) (some 1)) :
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × BParallel F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  let B : Type _ := Matrix (Fin 2) (Fin 2) F × BParallel F
  let q : B →ₐ[F] BlockQuot F 2 := bParTargetQuot (F := F)
  let τ : BlockQuot F 2 →ₐ[F] B := bParTargetSect (F := F)
  have hqτ : ∀ b, q (τ b) = b := bParTargetQuot_sect (F := F)
  let K : Ideal B := RingHom.ker q.toRingHom
  have hK : RingHom.ker q.toRingHom = K := rfl
  have hK2 : K * K = ⊥ := bParTargetK_sq (F := F)
  have hKdim : Module.finrank F (idealSubmoduleF (F := F) K) = 2 :=
    finrank_bParTargetK (F := F)
  have hJKdim : Module.finrank F (idealSubmoduleF (F := F) J) =
      Module.finrank F (idealSubmoduleF (F := F) K) := by
    rw [hJdim, hKdim]
  let φ : idealSubmoduleF (F := F) J ≃ₗ[F] idealSubmoduleF (F := F) K :=
    LinearEquiv.ofFinrankEq (R := F)
      (idealSubmoduleF (F := F) J) (idealSubmoduleF (F := F) K) hJKdim
  have hcorner : ∀ z : idealSubmoduleF (F := F) J,
      σ (blockComp (F := F) 2 (some 0)) * (z : A) *
        σ (blockComp (F := F) 2 (some 1)) = (z : A) := by
    intro z
    have hz : z.1 ∈ peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
        J (some 0) (some 1) := by
      rw [← hsupport]
      exact z.2
    exact hz.2
  have hleft_source : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      idealLeftMul (F := F) J (σ b) z = b.2 0 • z := by
    intro b z
    apply Subtype.ext
    change σ b * (z : A) = b.2 0 • (z : A)
    exact sigma_mul_of_field_corner (F := F) σ (hcorner z) b
  have hright_source : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      idealRightMul (F := F) J (σ b) z = b.2 1 • z := by
    intro b z
    apply Subtype.ext
    change (z : A) * σ b = b.2 1 • (z : A)
    exact mul_sigma_of_field_corner (F := F) σ (hcorner z) b
  have htarget_left : ∀ (b : BlockQuot F 2) (w : idealSubmoduleF (F := F) K),
      idealLeftMul (F := F) K (τ b) w = b.2 0 • w := by
    intro b w
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_bParTargetK_iff (F := F) w.1).mp w.2
    have hwval : (w : B) = (0, TrivSqZeroExt.inr w.1.2.snd) := by
      apply Prod.ext
      · exact h1
      · apply TrivSqZeroExt.ext
        · exact h2
        · rfl
    change τ b * (w : B) = b.2 0 • (w : B)
    rw [hwval]
    apply Prod.ext
    · rw [Prod.fst_mul, Prod.smul_fst]
      change (b.1) * 0 = (b.2 0 • (0 : Matrix (Fin 2) (Fin 2) F))
      rw [mul_zero, smul_zero]
    · rw [Prod.snd_mul, Prod.smul_snd]
      change (TrivSqZeroExt.inl (fin2CoordsAlgEquiv b.2) : BParallel F) *
          TrivSqZeroExt.inr w.1.2.snd =
        (b.2 0 • TrivSqZeroExt.inr w.1.2.snd : BParallel F)
      rw [TrivSqZeroExt.inl_mul_inr (R := F × F) (M := Fin 2 → F)]
      change TrivSqZeroExt.inr (fin2CoordsAlgEquiv b.2 • w.1.2.snd) =
        b.2 0 • TrivSqZeroExt.inr w.1.2.snd
      rw [← TrivSqZeroExt.inr_smul (R := F × F) (M := Fin 2 → F) (r := b.2 0)]
      apply congrArg TrivSqZeroExt.inr
      rfl
  have htarget_right : ∀ (b : BlockQuot F 2) (w : idealSubmoduleF (F := F) K),
      idealRightMul (F := F) K (τ b) w = b.2 1 • w := by
    intro b w
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_bParTargetK_iff (F := F) w.1).mp w.2
    have hwval : (w : B) = (0, TrivSqZeroExt.inr w.1.2.snd) := by
      apply Prod.ext
      · exact h1
      · apply TrivSqZeroExt.ext
        · exact h2
        · rfl
    change (w : B) * τ b = b.2 1 • (w : B)
    rw [hwval]
    apply Prod.ext
    · rw [Prod.fst_mul, Prod.smul_fst]
      change (0 : Matrix (Fin 2) (Fin 2) F) * b.1 = b.2 1 • 0
      rw [zero_mul, smul_zero]
    · rw [Prod.snd_mul, Prod.smul_snd]
      change (TrivSqZeroExt.inr w.1.2.snd : BParallel F) *
          TrivSqZeroExt.inl (fin2CoordsAlgEquiv b.2) =
        (b.2 1 • TrivSqZeroExt.inr w.1.2.snd : BParallel F)
      rw [TrivSqZeroExt.inr_mul_inl (R := F × F) (M := Fin 2 → F)]
      change TrivSqZeroExt.inr
          (MulOpposite.op (fin2CoordsAlgEquiv b.2) • w.1.2.snd) =
        b.2 1 • TrivSqZeroExt.inr w.1.2.snd
      rw [← TrivSqZeroExt.inr_smul (R := F × F) (M := Fin 2 → F) (r := b.2 1)]
      apply congrArg TrivSqZeroExt.inr
      rfl
  have hφ_left : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealLeftMul (F := F) J (σ b) z) =
        idealLeftMul (F := F) K (τ b) (φ z) := by
    intro b z
    rw [hleft_source b z, map_smul, htarget_left b (φ z)]
  have hφ_right : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealRightMul (F := F) J (σ b) z) =
        idealRightMul (F := F) K (τ b) (φ z) := by
    intro b z
    rw [hright_source b z, map_smul, htarget_right b (φ z)]
  exact ⟨splitExtensionAlgEquiv π σ hπσ hker q τ hqτ hK φ hJ2 hK2 hφ_left hφ_right⟩


/-! ## The `A₄` target quotient map and section -/

/-- The quotient map `M₂(F) × A₄(F) →ₐ M₂(F) × F²`. -/
def a4TargetQuot : (Matrix (Fin 2) (Fin 2) F × A4 F) →ₐ[F] BlockQuot F 2 :=
  AlgHom.prod
    (AlgHom.fst F (Matrix (Fin 2) (Fin 2) F) (A4 F))
    ((fin2CoordsAlgEquiv (F := F)).symm.toAlgHom.comp
      ((TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F)).comp
        (AlgHom.snd F (Matrix (Fin 2) (Fin 2) F) (A4 F))))

/-- The section of `a4TargetQuot`. -/
def a4TargetSect : BlockQuot F 2 →ₐ[F] (Matrix (Fin 2) (Fin 2) F × A4 F) :=
  AlgHom.prod
    (AlgHom.fst F (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F))
    (((TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := F × F)).comp
        (fin2CoordsAlgEquiv (F := F)).toAlgHom).comp
      (AlgHom.snd F (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F)))

lemma a4TargetQuot_sect (b : BlockQuot F 2) :
    a4TargetQuot (F := F) (a4TargetSect (F := F) b) = b := by
  apply Prod.ext
  · simp only [a4TargetQuot, a4TargetSect, AlgHom.prod_apply,
      AlgHom.fst_apply, AlgHom.comp_apply, AlgHom.snd_apply]
  · simp only [a4TargetQuot, a4TargetSect, AlgHom.prod_apply,
      AlgHom.comp_apply, AlgHom.snd_apply]
    change fin2CoordsAlgEquiv.symm
      (TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F)
        (TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := F × F)
          (fin2CoordsAlgEquiv b.2))) = b.2
    rw [show TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F)
        (TrivSqZeroExt.inlAlgHom (S := F) (R := F × F) (M := F × F)
          (fin2CoordsAlgEquiv b.2)) = fin2CoordsAlgEquiv b.2 from rfl]
    exact fin2CoordsAlgEquiv.symm_apply_apply b.2

lemma mem_a4TargetK_iff (z : Matrix (Fin 2) (Fin 2) F × A4 F) :
    z ∈ RingHom.ker (a4TargetQuot (F := F)).toRingHom ↔
      z.1 = 0 ∧ z.2.fst = 0 := by
  constructor
  · intro hz
    have h0 : a4TargetQuot (F := F) z = 0 := RingHom.mem_ker.mp hz
    have h1 : z.1 = 0 := congrArg Prod.fst h0
    have h2 : fin2CoordsAlgEquiv.symm (TrivSqZeroExt.fstHom
        (S := F) (R := F × F) (M := F × F) z.2) = 0 := congrArg Prod.snd h0
    have h3 : TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F) z.2 = 0 := by
      have hh : fin2CoordsAlgEquiv (fin2CoordsAlgEquiv.symm
          (TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F) z.2)) =
          fin2CoordsAlgEquiv 0 := by rw [h2]
      simpa only [AlgEquiv.apply_symm_apply, map_zero] using hh
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · exact h1
    · change fin2CoordsAlgEquiv.symm (TrivSqZeroExt.fstHom
        (S := F) (R := F × F) (M := F × F) z.2) = 0
      rw [show TrivSqZeroExt.fstHom (S := F) (R := F × F) (M := F × F) z.2 =
          z.2.fst from rfl, h2]
      exact map_zero _

lemma a4TargetK_sq : RingHom.ker (a4TargetQuot (F := F)).toRingHom *
    RingHom.ker (a4TargetQuot (F := F)).toRingHom = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  obtain ⟨hx1, hx2⟩ := (mem_a4TargetK_iff (F := F) x).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_a4TargetK_iff (F := F) y).mp hy
  have hxval : x = (0, TrivSqZeroExt.inr x.2.snd) := by
    apply Prod.ext
    · exact hx1
    · apply TrivSqZeroExt.ext
      · exact hx2
      · rfl
  have hyval : y = (0, TrivSqZeroExt.inr y.2.snd) := by
    apply Prod.ext
    · exact hy1
    · apply TrivSqZeroExt.ext
      · exact hy2
      · rfl
  rw [hxval, hyval]
  apply Prod.ext
  · rw [Prod.fst_mul]
    change (0 : Matrix (Fin 2) (Fin 2) F) * 0 = 0
    rw [zero_mul]
  · change (TrivSqZeroExt.inr x.2.snd : A4 F) *
      (TrivSqZeroExt.inr y.2.snd) = 0
    rw [TrivSqZeroExt.inr_mul_inr]

/-- Linear equivalence between the kernel of the `A₄` target quotient and
`F × F`. -/
def a4TargetKEquiv :
    idealSubmoduleF (F := F)
        (RingHom.ker (a4TargetQuot (F := F)).toRingHom) ≃ₗ[F] (F × F) where
  toFun z := z.1.2.snd
  invFun p :=
    ⟨(0, TrivSqZeroExt.inr p), by
      change (0, TrivSqZeroExt.inr p) ∈
        RingHom.ker (a4TargetQuot (F := F)).toRingHom
      rw [mem_a4TargetK_iff]
      exact ⟨rfl, rfl⟩⟩
  map_add' z w := rfl
  map_smul' c z := rfl
  left_inv z := by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_a4TargetK_iff (F := F) z.1).mp z.2
    change (0, TrivSqZeroExt.inr (TrivSqZeroExt.snd z.1.2)) = z.1
    apply Prod.ext
    · exact h1.symm
    · apply TrivSqZeroExt.ext
      · exact h2.symm
      · rfl
  right_inv p := rfl

lemma finrank_a4TargetK :
    Module.finrank F (idealSubmoduleF (F := F)
        (RingHom.ker (a4TargetQuot (F := F)).toRingHom)) = 2 := by
  have h := (a4TargetKEquiv (F := F)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  norm_num at h
  exact h

/-- Scalar compatibility helper in an `F`-algebra. -/
lemma mul_smul_eq_smul_mul_A {A : Type v} [Ring A] [Algebra F A]
    (a : A) (c : F) (x : A) : a * (c • x) = c • (a * x) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  calc a * (algebraMap F A c * x)
      = (a * algebraMap F A c) * x := (mul_assoc a _ x).symm
    _ = (algebraMap F A c * a) * x := by rw [Algebra.commutes c a]
    _ = algebraMap F A c * (a * x) := mul_assoc _ _ _

/-- The `(some 0, some 1)` corner projection of the radical, and the
coefficient functional used to identify it with `F`. -/
lemma a4_corner_coeff_setup
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A)
    (J : Ideal A) [J.IsTwoSided]
    (h01 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J
      (some 0) (some 1)) = 1)
    (h10 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J
      (some 1) (some 0)) = 1)
    (hsupp : ∀ z ∈ J,
      σ (blockComp (F := F) 2 (some 0)) * z * σ (blockComp (F := F) 2 (some 1)) +
        σ (blockComp (F := F) 2 (some 1)) * z * σ (blockComp (F := F) 2 (some 0)) = z) :
    ∃ (uJ vJ : idealSubmoduleF (F := F) J)
      (c01 c10 : idealSubmoduleF (F := F) J →ₗ[F] F),
      uJ.1 ∈ peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J
        (some 0) (some 1) ∧ uJ.1 ≠ 0 ∧
      vJ.1 ∈ peirceSub (F := F)
        (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o)) J
        (some 1) (some 0) ∧ vJ.1 ≠ 0 ∧
      (∀ z : idealSubmoduleF (F := F) J,
        (z : A) = c01 z • uJ.1 + c10 z • vJ.1) ∧
      c01 uJ = 1 ∧ c01 vJ = 0 ∧ c10 uJ = 0 ∧ c10 vJ = 1 := by
  classical
  let e : Option (Fin 2) → A := fun o => σ (blockComp (F := F) 2 o)
  let W01 := peirceSub (F := F) e J (some 0) (some 1)
  let W10 := peirceSub (F := F) e J (some 1) (some 0)
  have he_mul : ∀ p q : Option (Fin 2), e p * e q = if p = q then e p else 0 := by
    intro p q
    dsimp only [e]
    rw [← map_mul, blockComp_mul]
    split_ifs with h
    · rfl
    · exact map_zero σ
  have hnontriv01 : Nontrivial (peirceSub (F := F) e J (some 0) (some 1)) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := peirceSub (F := F) e J (some 0) (some 1)) (by rw [h01]; norm_num)
  have hnontriv10 : Nontrivial (peirceSub (F := F) e J (some 1) (some 0)) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := peirceSub (F := F) e J (some 1) (some 0)) (by rw [h10]; norm_num)
  obtain ⟨uW0, huW0ne⟩ := exists_ne
    (0 : peirceSub (F := F) e J (some 0) (some 1))
  obtain ⟨vW0, hvW0ne⟩ := exists_ne
    (0 : peirceSub (F := F) e J (some 1) (some 0))
  let u : A := uW0.1
  let v : A := vW0.1
  have huW : u ∈ peirceSub (F := F) e J (some 0) (some 1) := uW0.2
  have hvW : v ∈ peirceSub (F := F) e J (some 1) (some 0) := vW0.2
  have hu0 : u ≠ 0 := by
    intro h
    apply huW0ne
    apply Subtype.ext
    exact h
  have hv0 : v ≠ 0 := by
    intro h
    apply hvW0ne
    apply Subtype.ext
    exact h
  let uJ : idealSubmoduleF (F := F) J := ⟨u, huW.1⟩
  let vJ : idealSubmoduleF (F := F) J := ⟨v, hvW.1⟩
  have h01' : Module.finrank F W01 = 1 := h01
  have h10' : Module.finrank F W10 = 1 := h10
  -- coefficient functionals
  let uW : W01 := ⟨u, huW⟩
  let vW : W10 := ⟨v, hvW⟩
  have huWne : uW ≠ 0 := by
    intro h
    apply hu0
    exact congrArg Subtype.val h
  have hvWne : vW ≠ 0 := by
    intro h
    apply hv0
    exact congrArg Subtype.val h
  have hli01 : LinearIndepOn F (fun _ : Unit => uW) Set.univ := by
    rw [linearIndepOn_univ_iff]
    simpa using (linearIndependent_unique_iff (R := F)
      (v := fun _ : Unit => uW)).mpr huWne
  have hli10 : LinearIndepOn F (fun _ : Unit => vW) Set.univ := by
    rw [linearIndepOn_univ_iff]
    simpa using (linearIndependent_unique_iff (R := F)
      (v := fun _ : Unit => vW)).mpr hvWne
  obtain ⟨lam01, hlam01⟩ := Module.exists_dual_forall_apply_eq_one
    (K := F) (V := W01) (s := Set.univ) (v := fun _ : Unit => uW) hli01
  obtain ⟨lam10, hlam10⟩ := Module.exists_dual_forall_apply_eq_one
    (K := F) (V := W10) (s := Set.univ) (v := fun _ : Unit => vW) hli10
  have hlam01u : lam01 uW = 1 := hlam01 () (Set.mem_univ ())
  have hlam10v : lam10 vW = 1 := hlam10 () (Set.mem_univ ())
  let e0 : A := e (some 0)
  let e1 : A := e (some 1)
  have he0e0 : e0 * e0 = e0 := by
    dsimp only [e0, e]
    rw [← map_mul, blockComp_mul]
    simp only [Option.some.injEq, if_true]
  have he1e1 : e1 * e1 = e1 := by
    dsimp only [e1, e]
    rw [← map_mul, blockComp_mul]
    simp only [Option.some.injEq, if_true]
  let P01 : idealSubmoduleF (F := F) J →ₗ[F] W01 :=
    { toFun := fun z =>
        ⟨e0 * (z : A) * e1, by
          refine ⟨?_, ?_⟩
          · exact J.mul_mem_right e1 (J.mul_mem_left e0 z.2)
          · change e0 * (e0 * (z : A) * e1) * e1 = e0 * (z : A) * e1
            calc e0 * (e0 * (z : A) * e1) * e1 =
                (e0 * e0) * (z : A) * (e1 * e1) := by noncomm_ring
              _ = e0 * (z : A) * e1 := by rw [he0e0, he1e1]⟩
      map_add' := by
        intro z w
        apply Subtype.ext
        change e0 * ((z : A) + (w : A)) * e1 =
          e0 * (z : A) * e1 + e0 * (w : A) * e1
        rw [mul_add, add_mul]
      map_smul' := by
        intro c z
        apply Subtype.ext
        change e0 * (c • (z : A)) * e1 = c • (e0 * (z : A) * e1)
        rw [mul_smul_eq_smul_mul_A (F := F) e0 c (z : A), smul_mul_assoc] }
  let P10 : idealSubmoduleF (F := F) J →ₗ[F] W10 :=
    { toFun := fun z =>
        ⟨e1 * (z : A) * e0, by
          refine ⟨?_, ?_⟩
          · exact J.mul_mem_right e0 (J.mul_mem_left e1 z.2)
          · change e1 * (e1 * (z : A) * e0) * e0 = e1 * (z : A) * e0
            calc e1 * (e1 * (z : A) * e0) * e0 =
                (e1 * e1) * (z : A) * (e0 * e0) := by noncomm_ring
              _ = e1 * (z : A) * e0 := by rw [he0e0, he1e1]⟩
      map_add' := by
        intro z w
        apply Subtype.ext
        change e1 * ((z : A) + (w : A)) * e0 =
          e1 * (z : A) * e0 + e1 * (w : A) * e0
        rw [mul_add, add_mul]
      map_smul' := by
        intro c z
        apply Subtype.ext
        change e1 * (c • (z : A)) * e0 = c • (e1 * (z : A) * e0)
        rw [mul_smul_eq_smul_mul_A (F := F) e1 c (z : A), smul_mul_assoc] }
  let c01 : idealSubmoduleF (F := F) J →ₗ[F] F := lam01.comp P01
  let c10 : idealSubmoduleF (F := F) J →ₗ[F] F := lam10.comp P10
  have hdeg : ∀ z : idealSubmoduleF (F := F) J,
      (z : A) = c01 z • uJ.1 + c10 z • vJ.1 := by
    intro z
    have hP01 : P01 z = c01 z • uW := by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
        (W := W01) h01' huW hu0 (P01 z).2
      have hd' : (P01 z : W01) = d • uW := by
        apply Subtype.ext
        exact hd.symm
      have hc : c01 z = d := by
        dsimp only [c01]
        change lam01 (P01 z) = d
        rw [hd', map_smul, hlam01u, smul_eq_mul, mul_one]
      rw [hc, hd']
    have hP10 : P10 z = c10 z • vW := by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one (F := F)
        (W := W10) h10' hvW hv0 (P10 z).2
      have hd' : (P10 z : W10) = d • vW := by
        apply Subtype.ext
        exact hd.symm
      have hc : c10 z = d := by
        dsimp only [c10]
        change lam10 (P10 z) = d
        rw [hd', map_smul, hlam10v, smul_eq_mul, mul_one]
      rw [hc, hd']
    calc
      (z : A) = e0 * (z : A) * e1 + e1 * (z : A) * e0 :=
        (hsupp (z : A) z.2).symm
      _ = (P01 z : A) + (P10 z : A) := rfl
      _ = (c01 z • uW : W01).1 + (c10 z • vW : W10).1 := by rw [hP01, hP10]
      _ = c01 z • uJ.1 + c10 z • vJ.1 := rfl
  have he01 : e0 * e1 = 0 := by
    change e (some 0) * e (some 1) = 0
    rw [he_mul (some 0) (some 1), if_neg]
    intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    norm_num at hv
  have he10 : e1 * e0 = 0 := by
    change e (some 1) * e (some 0) = 0
    rw [he_mul (some 1) (some 0), if_neg]
    intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    norm_num at hv
  refine ⟨uJ, vJ, c01, c10, huW, hu0, hvW, hv0, hdeg, ?_, ?_, ?_, ?_⟩
  · change lam01 (P01 uJ) = 1
    have h : P01 uJ = uW := by
      apply Subtype.ext
      change e0 * u * e1 = u
      exact huW.2
    rw [h]
    exact hlam01u
  · change lam01 (P01 vJ) = 0
    have h : P01 vJ = 0 := by
      apply Subtype.ext
      change e0 * v * e1 = 0
      calc e0 * v * e1 = e0 * (e1 * v * e0) * e1 := by rw [hvW.2]
        _ = (e0 * e1) * v * (e0 * e1) := by noncomm_ring
        _ = 0 := by rw [he01, zero_mul, zero_mul]
    rw [h]
    exact map_zero lam01
  · change lam10 (P10 uJ) = 0
    have h : P10 uJ = 0 := by
      apply Subtype.ext
      change e1 * u * e0 = 0
      calc e1 * u * e0 = e1 * (e0 * u * e1) * e0 := by rw [huW.2]
        _ = (e1 * e0) * u * (e1 * e0) := by noncomm_ring
        _ = 0 := by rw [he10, zero_mul, zero_mul]
    rw [h]
    exact map_zero lam10
  · change lam10 (P10 vJ) = 1
    have h : P10 vJ = vW := by
      apply Subtype.ext
      change e1 * v * e0 = v
      exact hvW.2
    rw [h]
    exact hlam10v


/-- Canonical `A₄` branch at the two opposite `(some 0, some 1)` and
`(some 1, some 0)` corners. -/
theorem t2_a4_canonical_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8)
    (hJ2 : Ring.jacobson A * Ring.jacobson A = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2)
    (h01 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some 0) (some 1)) = 1)
    (h10 : Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin 2) => σ (blockComp (F := F) 2 o))
      (Ring.jacobson A) (some 1) (some 0)) = 1)
    (hsupp : ∀ z ∈ Ring.jacobson A,
      σ (blockComp (F := F) 2 (some 0)) * z * σ (blockComp (F := F) 2 (some 1)) +
        σ (blockComp (F := F) 2 (some 1)) * z * σ (blockComp (F := F) 2 (some 0)) = z) :
    Nonempty (A ≃ₐ[F] (Matrix (Fin 2) (Fin 2) F × A4 F)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  obtain ⟨uJ, vJ, c01, c10, huW, hu0, hvW, hv0, hdeg,
      hcu1, hcv0, hcu0, hcv1⟩ :=
    a4_corner_coeff_setup (F := F) σ J h01 h10 hsupp
  let B : Type _ := Matrix (Fin 2) (Fin 2) F × A4 F
  let q : B →ₐ[F] BlockQuot F 2 := a4TargetQuot (F := F)
  let τ : BlockQuot F 2 →ₐ[F] B := a4TargetSect (F := F)
  have hqτ : ∀ b, q (τ b) = b := a4TargetQuot_sect (F := F)
  let K : Ideal B := RingHom.ker q.toRingHom
  have hK : RingHom.ker q.toRingHom = K := rfl
  have hK2 : K * K = ⊥ := a4TargetK_sq (F := F)
  let kcoord : idealSubmoduleF (F := F) K ≃ₗ[F] (F × F) :=
    a4TargetKEquiv (F := F)
  let ψ : idealSubmoduleF (F := F) J →ₗ[F] (F × F) :=
    { toFun := fun z => (c01 z, c10 z)
      map_add' := by
        intro z w
        apply Prod.ext
        · change c01 (z + w) = c01 z + c01 w
          rw [map_add]
        · change c10 (z + w) = c10 z + c10 w
          rw [map_add]
      map_smul' := by
        intro c z
        apply Prod.ext
        · change c01 (c • z) = c * c01 z
          rw [map_smul, smul_eq_mul]
        · change c10 (c • z) = c * c10 z
          rw [map_smul, smul_eq_mul] }
  let φlin : idealSubmoduleF (F := F) J →ₗ[F] idealSubmoduleF (F := F) K :=
    kcoord.symm.toLinearMap.comp ψ
  have hcoords : ∀ z : idealSubmoduleF (F := F) J,
      kcoord (φlin z) = (c01 z, c10 z) := by
    intro z
    exact kcoord.apply_symm_apply (c01 z, c10 z)
  have hlinj : Function.Injective φlin := by
    intro z w hzw
    have hcoord := congrArg kcoord hzw
    rw [hcoords z, hcoords w] at hcoord
    have h1 : c01 z = c01 w := congrArg Prod.fst hcoord
    have h2 : c10 z = c10 w := congrArg Prod.snd hcoord
    apply Subtype.ext
    rw [hdeg z, hdeg w, h1, h2]
  have hlsurj : Function.Surjective φlin := by
    intro w
    let p : F × F := kcoord w
    let z : idealSubmoduleF (F := F) J := p.1 • uJ + p.2 • vJ
    refine ⟨z, ?_⟩
    apply kcoord.injective
    rw [hcoords z]
    have hp : kcoord w = p := rfl
    rw [hp]
    apply Prod.ext
    · change c01 z = p.1
      dsimp only [z]
      rw [map_add, map_smul, map_smul, hcu1, hcv0]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    · change c10 z = p.2
      dsimp only [z]
      rw [map_add, map_smul, map_smul, hcu0, hcv1]
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
  let φ : idealSubmoduleF (F := F) J ≃ₗ[F] idealSubmoduleF (F := F) K :=
    LinearEquiv.ofBijective φlin ⟨hlinj, hlsurj⟩
  have hφ_coords : ∀ z : idealSubmoduleF (F := F) J,
      kcoord (φ z) = (c01 z, c10 z) := by
    intro z
    exact hcoords z
  have hu_left : ∀ b : BlockQuot F 2, σ b * uJ.1 = b.2 0 • uJ.1 := by
    intro b
    exact sigma_mul_of_field_corner (F := F) σ huW.2 b
  have hv_left : ∀ b : BlockQuot F 2, σ b * vJ.1 = b.2 1 • vJ.1 := by
    intro b
    exact sigma_mul_of_field_corner (F := F) σ hvW.2 b
  have hu_right : ∀ b : BlockQuot F 2, uJ.1 * σ b = b.2 1 • uJ.1 := by
    intro b
    exact mul_sigma_of_field_corner (F := F) σ huW.2 b
  have hv_right : ∀ b : BlockQuot F 2, vJ.1 * σ b = b.2 0 • vJ.1 := by
    intro b
    exact mul_sigma_of_field_corner (F := F) σ hvW.2 b
  have hleft_coords : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      kcoord (φ (idealLeftMul (F := F) J (σ b) z)) =
        (b.2 0 * c01 z, b.2 1 * c10 z) := by
    intro b z
    rw [hφ_coords]
    have hformula : idealLeftMul (F := F) J (σ b) z =
        (c01 z * b.2 0) • uJ + (c10 z * b.2 1) • vJ := by
      apply Subtype.ext
      change σ b * (z : A) = (c01 z * b.2 0) • uJ.1 + (c10 z * b.2 1) • vJ.1
      have hz := hdeg z
      calc
        σ b * (z : A) = σ b * (c01 z • uJ.1 + c10 z • vJ.1) := by rw [hz]
        _ = c01 z • (σ b * uJ.1) + c10 z • (σ b * vJ.1) := by
              rw [mul_add, mul_smul_eq_smul_mul_A, mul_smul_eq_smul_mul_A]
        _ = c01 z • (b.2 0 • uJ.1) + c10 z • (b.2 1 • vJ.1) := by
              rw [hu_left, hv_left]
        _ = (c01 z * b.2 0) • uJ.1 + (c10 z * b.2 1) • vJ.1 := by
              rw [smul_smul, smul_smul]
    rw [hformula]
    apply Prod.ext
    · change c01 ((c01 z * b.2 0) • uJ + (c10 z * b.2 1) • vJ) =
        b.2 0 * c01 z
      rw [map_add, map_smul, map_smul, hcu1, hcv0]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
      exact mul_comm (c01 z) (b.2 0)
    · change c10 ((c01 z * b.2 0) • uJ + (c10 z * b.2 1) • vJ) =
        b.2 1 * c10 z
      rw [map_add, map_smul, map_smul, hcu0, hcv1]
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
      exact mul_comm (c10 z) (b.2 1)
  have hright_coords : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      kcoord (φ (idealRightMul (F := F) J (σ b) z)) =
        (c01 z * b.2 1, c10 z * b.2 0) := by
    intro b z
    rw [hφ_coords]
    have hformula : idealRightMul (F := F) J (σ b) z =
        (c01 z * b.2 1) • uJ + (c10 z * b.2 0) • vJ := by
      apply Subtype.ext
      change (z : A) * σ b = (c01 z * b.2 1) • uJ.1 + (c10 z * b.2 0) • vJ.1
      have hz := hdeg z
      calc
        (z : A) * σ b = (c01 z • uJ.1 + c10 z • vJ.1) * σ b := by rw [hz]
        _ = c01 z • (uJ.1 * σ b) + c10 z • (vJ.1 * σ b) := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc]
        _ = c01 z • (b.2 1 • uJ.1) + c10 z • (b.2 0 • vJ.1) := by
              rw [hu_right, hv_right]
        _ = (c01 z * b.2 1) • uJ.1 + (c10 z * b.2 0) • vJ.1 := by
              rw [smul_smul, smul_smul]
    rw [hformula]
    apply Prod.ext
    · change c01 ((c01 z * b.2 1) • uJ + (c10 z * b.2 0) • vJ) =
        c01 z * b.2 1
      rw [map_add, map_smul, map_smul, hcu1, hcv0]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    · change c10 ((c01 z * b.2 1) • uJ + (c10 z * b.2 0) • vJ) =
        c10 z * b.2 0
      rw [map_add, map_smul, map_smul, hcu0, hcv1]
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
  have hτval : ∀ b : BlockQuot F 2,
      τ b = (b.1, TrivSqZeroExt.inl (fin2CoordsAlgEquiv (F := F) b.2)) := by
    intro b
    rfl
  have htarget_left_coords : ∀ (b : BlockQuot F 2)
      (w : idealSubmoduleF (F := F) K),
      kcoord (idealLeftMul (F := F) K (τ b) w) =
        (b.2 0 * (kcoord w).1, b.2 1 * (kcoord w).2) := by
    intro b w
    obtain ⟨h1, h2⟩ := (mem_a4TargetK_iff (F := F) w.1).mp w.2
    let p : F × F := w.1.2.snd
    have hkw : kcoord w = p := rfl
    have hwval : (w : B) = (0, TrivSqZeroExt.inr p) := by
      apply Prod.ext
      · exact h1
      · apply TrivSqZeroExt.ext
        · exact h2
        · rfl
    rw [hkw]
    change (idealLeftMul (F := F) K (τ b) w).1.2.snd =
      (b.2 0 * p.1, b.2 1 * p.2)
    rw [idealLeftMul_val]
    change (τ b * (w : B)).2.snd = (b.2 0 * p.1, b.2 1 * p.2)
    rw [hwval, hτval]
    change ((b.1, TrivSqZeroExt.inl (fin2CoordsAlgEquiv (F := F) b.2)) *
      (0, TrivSqZeroExt.inr p)).2.snd = (b.2 0 * p.1, b.2 1 * p.2)
    simp only [Prod.snd_mul]
    change ((TrivSqZeroExt.inl (fin2CoordsAlgEquiv (F := F) b.2) : A4 F) *
      TrivSqZeroExt.inr p).snd = (b.2 0 * p.1, b.2 1 * p.2)
    rw [TrivSqZeroExt.snd_mul]
    simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, smul_eq_mul]
    have h0right : (0 : F × F) <• (0 : F × F) = 0 := by
      change (a4RightHom F (MulOpposite.op (0 : F × F)) * (0 : F × F) : F × F) = 0
      rw [a4RightHom_apply]
      change ((0 : F × F) * (0 : F × F) : F × F) = 0
      rw [zero_mul]
    rw [h0right, add_zero]
    change (b.2 0, b.2 1) * p = (b.2 0 * p.1, b.2 1 * p.2)
    rfl
  have htarget_right_coords : ∀ (b : BlockQuot F 2)
      (w : idealSubmoduleF (F := F) K),
      kcoord (idealRightMul (F := F) K (τ b) w) =
        ((kcoord w).1 * b.2 1, (kcoord w).2 * b.2 0) := by
    intro b w
    obtain ⟨h1, h2⟩ := (mem_a4TargetK_iff (F := F) w.1).mp w.2
    let p : F × F := w.1.2.snd
    have hkw : kcoord w = p := rfl
    have hwval : (w : B) = (0, TrivSqZeroExt.inr p) := by
      apply Prod.ext
      · exact h1
      · apply TrivSqZeroExt.ext
        · exact h2
        · rfl
    rw [hkw]
    change (idealRightMul (F := F) K (τ b) w).1.2.snd =
      (p.1 * b.2 1, p.2 * b.2 0)
    rw [idealRightMul_val]
    change ((w : B) * τ b).2.snd = (p.1 * b.2 1, p.2 * b.2 0)
    rw [hwval, hτval]
    change ((0, TrivSqZeroExt.inr p) *
      (b.1, TrivSqZeroExt.inl (fin2CoordsAlgEquiv (F := F) b.2))).2.snd =
        (p.1 * b.2 1, p.2 * b.2 0)
    simp only [Prod.snd_mul]
    change ((TrivSqZeroExt.inr p : A4 F) *
      TrivSqZeroExt.inl (fin2CoordsAlgEquiv (F := F) b.2)).snd =
        (p.1 * b.2 1, p.2 * b.2 0)
    rw [TrivSqZeroExt.snd_mul]
    simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl]
    have h0left : (0 : F × F) •> (0 : F × F) = 0 := by
      change ((0 : F × F) * (0 : F × F) : F × F) = 0
      rw [zero_mul]
    rw [h0left, zero_add]
    change (MulOpposite.op (fin2CoordsAlgEquiv (F := F) b.2) • p : F × F) =
      (p.1 * b.2 1, p.2 * b.2 0)
    change (a4RightHom F (MulOpposite.op (fin2CoordsAlgEquiv (F := F) b.2)) * p :
      F × F) = (p.1 * b.2 1, p.2 * b.2 0)
    rw [a4RightHom_apply]
    change ((b.2 1, b.2 0) * p : F × F) = (p.1 * b.2 1, p.2 * b.2 0)
    apply Prod.ext
    · exact mul_comm (b.2 1) p.1
    · exact mul_comm (b.2 0) p.2
  have hφ_left : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealLeftMul (F := F) J (σ b) z) =
        idealLeftMul (F := F) K (τ b) (φ z) := by
    intro b z
    apply kcoord.injective
    rw [hleft_coords b z, htarget_left_coords b (φ z), hφ_coords z]
  have hφ_right : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealRightMul (F := F) J (σ b) z) =
        idealRightMul (F := F) K (τ b) (φ z) := by
    intro b z
    apply kcoord.injective
    rw [hright_coords b z, htarget_right_coords b (φ z), hφ_coords z]
  exact ⟨splitExtensionAlgEquiv π σ hπσ hker q τ hqτ hK φ hJ2 hK2 hφ_left hφ_right⟩

end
end Dim8T2Field
end Zpd
