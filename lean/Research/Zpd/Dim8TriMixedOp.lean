import Research.Zpd.Dim8TriMixed
import Research.Zpd.Dim8SplitExtension
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# The field-to-`M₂` mixed radical and the opposite triangular model

This is the `Wᵢ` branch of the two-field stratum.  The construction is the
row-vector counterpart of `Dim8TriMixed`; the final identification with the
opposite model transposes the matrix coordinate.
-/

open scoped RightActions Matrix
open LinearMap

universe u v

namespace Zpd
namespace Dim8TriMixedOp

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants Dim8TriMixed

noncomputable section

variable {F : Type u} [Field F]

/-- Bimodule property of a row-vector equivalence with a `some i → none`
radical corner. -/
def IsCrossRightBimoduleEquiv {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided] (i : Fin 2)
    (Φ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J) : Prop :=
  (∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      σ b * (Φ m : A) = (Φ (b.2 i • m) : A)) ∧
    (∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      (Φ m : A) * σ b = (Φ (b.1ᵀ • m) : A))

/-- Expand an embedded matrix in lifted matrix units. -/
lemma sigma_matrix_zero_sum {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (N : Matrix (Fin 2) (Fin 2) F) :
    σ ((N, 0) : BlockQuot F 2) =
      ∑ k : Fin 2, ∑ l : Fin 2, N k l • liftE σ k l := by
  have hBsum : ((N, 0) : BlockQuot F 2) =
      ∑ k : Fin 2, ∑ l : Fin 2,
        N k l • Dim8Blocks.bE (F := F) (ι := Fin 2) k l := by
    apply Prod.ext
    · have hmat : (∑ k : Fin 2, ∑ l : Fin 2,
          (N k l • Dim8Blocks.bE (F := F) (ι := Fin 2) k l).1) = N := by
        calc (∑ k : Fin 2, ∑ l : Fin 2,
              (N k l • Dim8Blocks.bE (F := F) (ι := Fin 2) k l).1)
            = ∑ k : Fin 2, ∑ l : Fin 2, Matrix.single k l (N k l) := by
              refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
              ext a b
              simp only [Dim8Blocks.bE, Prod.smul_fst, Matrix.smul_apply,
                Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          _ = N := (Matrix.matrix_eq_sum_single N).symm
      change N = (∑ k : Fin 2, ∑ l : Fin 2,
        (N k l • Dim8Blocks.bE (F := F) (ι := Fin 2) k l).1)
      rw [hmat]
    · simp only [Prod.snd_sum, Prod.smul_snd, Dim8Blocks.bE,
        smul_zero, Finset.sum_const_zero]
  rw [hBsum]
  simp only [map_sum, map_smul, liftE]

/-- A two-dimensional `some i → none` radical is the expected row-vector
bimodule. -/
lemma exists_crossRight_bimoduleEquiv
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided]
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some i) none) :
    ∃ Φ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J,
      IsCrossRightBimoduleEquiv σ J i Φ := by
  classical
  let eO := blockIdems σ
  have hmulO := blockIdems_mul σ
  let M : Mat2Units A := liftedM2 σ
  have h_e0 : M.e0 = eO none := rfl
  let E : Fin 2 → Fin 2 → A := fun k l => liftE σ k l
  have hE_mul : ∀ k l r s : Fin 2,
      E k l * E r s = if l = r then E k s else 0 :=
    fun k l r s => liftE_mul σ k l r s
  have hWdim : Module.finrank F (peirceSub (F := F) eO J (some i) none) = 2 := by
    rw [← hsupport]
    exact hJdim
  have hWnontriv : Nontrivial (peirceSub (F := F) eO J (some i) none) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := peirceSub (F := F) eO J (some i) none) (by rw [hWdim]; norm_num)
  obtain ⟨zW, hzW0⟩ := exists_ne (0 : peirceSub (F := F) eO J (some i) none)
  let z : A := (zW : A)
  have hzW : z ∈ peirceSub (F := F) eO J (some i) none := zW.2
  have hz0 : z ≠ 0 := by
    intro hz
    exact hzW0 (Subtype.ext hz)
  have hz_left : eO (some i) * z = z := peirce_left_of_mem hmulO hzW
  have hz_right : z * eO none = z := peirce_right_of_mem hmulO hzW
  have hPQ : z * M.P + z * M.Q = z := by
    have h := congrArg (fun a : A => z * a) M.sum_PQ
    rw [mul_add, h_e0, hz_right] at h
    exact h
  let c : Fin 2 := if z * M.P = 0 then 1 else 0
  let x : Fin 2 → A := fun r => z * E c r
  have hE_right_x : ∀ r k l : Fin 2,
      x r * E k l = if r = k then x l else 0 := by
    intro r k l
    dsimp only [x]
    calc (z * E c r) * E k l = z * (E c r * E k l) := by rw [mul_assoc]
      _ = z * (if r = k then E c l else 0) := by rw [hE_mul]
      _ = if r = k then x l else 0 := by
        split_ifs with h
        · rfl
        · rw [mul_zero]
  have hxP0 : x 0 * M.P = x 0 := by
    change x 0 * E 0 0 = x 0
    rw [hE_right_x, if_pos rfl]
  have hxP1 : x 1 * M.P = 0 := by
    change x 1 * E 0 0 = 0
    rw [hE_right_x]
    norm_num
  have hx0 : ∀ r, x r ≠ 0 := by
    by_cases hzP : z * M.P = 0
    · have hzQ : z * M.Q = z := by
        rw [hzP, zero_add] at hPQ
        exact hPQ
      have hc : c = 1 := by simp only [c, if_pos hzP]
      intro r
      fin_cases r
      · change z * E c 0 ≠ 0
        rw [hc]
        change z * M.V ≠ 0
        intro hzero
        have h := congrArg (fun a : A => a * M.U) hzero
        rw [zero_mul, mul_assoc, M.VU, hzQ] at h
        exact hz0 h
      · change z * E c 1 ≠ 0
        rw [hc]
        change z * M.Q ≠ 0
        rw [hzQ]
        exact hz0
    · have hc : c = 0 := by simp only [c, if_neg hzP]
      intro r
      fin_cases r
      · change z * E c 0 ≠ 0
        rw [hc]
        exact hzP
      · change z * E c 1 ≠ 0
        rw [hc]
        change z * M.U ≠ 0
        intro hzero
        have h := congrArg (fun a : A => a * M.V) hzero
        rw [zero_mul, mul_assoc, M.UV] at h
        exact hzP h
  have hxlin : ∀ a b : F, a • x 0 + b • x 1 = 0 → a = 0 ∧ b = 0 :=
    pair_indep_of_right_idem hxP0 hxP1 (hx0 0) (hx0 1)
  have hxW : ∀ r, x r ∈ peirceSub (F := F) eO J (some i) none := by
    intro r
    have he0 : E c r * M.e0 = E c r := by
      change σ (Dim8Blocks.bE (F := F) (ι := Fin 2) c r) *
        σ ((1, 0) : BlockQuot F 2) = _
      rw [← map_mul]
      congr 1
      apply Prod.ext
      · exact mul_one _
      · funext k
        exact zero_mul _
    exact right_mul_mem_cross_right hmulO M h_e0 hzW he0
  let Φ : (Fin 2 → F) →ₗ[F] idealSubmoduleF (F := F) J :=
    { toFun := fun m => ⟨∑ r : Fin 2, m r • x r, by
        rw [mem_idealSubmoduleF]
        exact J.sum_mem (fun r _ => by
          rw [Algebra.smul_def]
          exact J.mul_mem_left (algebraMap F A (m r)) (hxW r).1)⟩
      map_add' := by
        intro m n
        apply Subtype.ext
        change (∑ r : Fin 2, (m r + n r) • x r) =
          (∑ r : Fin 2, m r • x r) + (∑ r : Fin 2, n r • x r)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a m
        apply Subtype.ext
        change (∑ r : Fin 2, (a * m r) • x r) = a • (∑ r : Fin 2, m r • x r)
        simp only [smul_smul, Finset.smul_sum] }
  have hΦ_zero : ∀ m : Fin 2 → F, Φ m = 0 → m = 0 := by
    intro m hm
    have hval := congrArg Subtype.val hm
    change (∑ r : Fin 2, m r • x r) = 0 at hval
    rw [Fin.sum_univ_two] at hval
    obtain ⟨hm0, hm1⟩ := hxlin (m 0) (m 1) hval
    funext r
    fin_cases r
    · exact hm0
    · exact hm1
  have hΦ_inj : Function.Injective Φ := by
    intro m n hmn
    have hz : Φ (m - n) = 0 := by rw [map_sub, hmn, sub_self]
    exact sub_eq_zero.mp (hΦ_zero (m - n) hz)
  have hfin : Module.finrank F (Fin 2 → F) =
      Module.finrank F (idealSubmoduleF (F := F) J) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hJdim]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  let Φe : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hσ_decomp : ∀ b : BlockQuot F 2,
      σ b = σ ((b.1, 0) : BlockQuot F 2) + σ ((0, b.2) : BlockQuot F 2) := by
    intro b
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp only [Prod.fst_add, add_zero])
      (by simp only [Prod.snd_add, zero_add])
  have hx_left_matrix : ∀ (N : Matrix (Fin 2) (Fin 2) F) (r : Fin 2),
      σ ((N, 0) : BlockQuot F 2) * x r = 0 := by
    intro N r
    have hxleft : eO (some i) * x r = x r := peirce_left_of_mem hmulO (hxW r)
    calc σ ((N, 0) : BlockQuot F 2) * x r
        = σ ((N, 0) : BlockQuot F 2) * (eO (some i) * x r) := by rw [hxleft]
      _ = (σ ((N, 0) : BlockQuot F 2) * eO (some i)) * x r := by rw [mul_assoc]
      _ = 0 := by
        have hb : ((N, 0) : BlockQuot F 2) * blockComp (F := F) 2 (some i) = 0 := by
          apply Prod.ext
          · exact mul_zero _
          · funext k
            exact zero_mul _
        dsimp only [eO, blockIdems]
        rw [← map_mul, hb, map_zero, zero_mul]
  have hfield_right_zero : ∀ (v : Fin 2 → F) (r : Fin 2),
      x r * σ ((0, v) : BlockQuot F 2) = 0 := by
    intro v r
    have hxright : x r * eO none = x r := peirce_right_of_mem hmulO (hxW r)
    calc x r * σ ((0, v) : BlockQuot F 2)
        = (x r * eO none) * σ ((0, v) : BlockQuot F 2) := by rw [hxright]
      _ = x r * (eO none * σ ((0, v) : BlockQuot F 2)) := by rw [mul_assoc]
      _ = 0 := by
        have hb : blockComp (F := F) 2 none * ((0, v) : BlockQuot F 2) = 0 := by
          apply Prod.ext
          · exact mul_zero _
          · funext k
            exact zero_mul _
        dsimp only [eO, blockIdems]
        rw [← map_mul, hb, map_zero, mul_zero]
  have hx_left_field : ∀ (v : Fin 2 → F) (r : Fin 2),
      σ ((0, v) : BlockQuot F 2) * x r = v i • x r := by
    intro v r
    have hxleft : eO (some i) * x r = x r := peirce_left_of_mem hmulO (hxW r)
    have hfield : v * fieldOne (F := F) 2 i = v i • fieldOne (F := F) 2 i := by
      funext k
      simp only [Pi.mul_apply, fieldOne_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk
        simp only [if_true, one_mul, mul_one]
      · simp only [if_neg hk, zero_mul, mul_zero]
    calc σ ((0, v) : BlockQuot F 2) * x r
        = σ ((0, v) : BlockQuot F 2) * (eO (some i) * x r) := by rw [hxleft]
      _ = (σ ((0, v) : BlockQuot F 2) * eO (some i)) * x r := by rw [mul_assoc]
      _ = σ ((0, v * fieldOne (F := F) 2 i) : BlockQuot F 2) * x r := by
        dsimp only [eO, blockIdems]
        rw [← map_mul, blockComp_cross_right]
      _ = σ (v i • blockComp (F := F) 2 (some i)) * x r := by
        rw [hfield]
        congr 2
        apply Prod.ext
        · change (0 : Matrix (Fin 2) (Fin 2) F) = v i • (0 : Matrix (Fin 2) (Fin 2) F)
          rw [smul_zero]
        · rfl
      _ = (v i • eO (some i)) * x r := by rw [map_smul]; rfl
      _ = v i • (eO (some i) * x r) := by rw [smul_mul_assoc]
      _ = v i • x r := by rw [hxleft]
  have hΦ_matrix : ∀ (N : Matrix (Fin 2) (Fin 2) F) (m : Fin 2 → F),
      (Φ m : A) * σ ((N, 0) : BlockQuot F 2) = (Φ (Nᵀ • m) : A) := by
    intro N m
    change (∑ r : Fin 2, m r • x r) * σ ((N, 0) : BlockQuot F 2) =
      ∑ l : Fin 2, (Nᵀ • m) l • x l
    rw [sigma_matrix_zero_sum]
    calc (∑ r : Fin 2, m r • x r) * (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l)
        = ∑ r : Fin 2, (m r • x r) * (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l) := by
          rw [Finset.sum_mul]
      _ = ∑ r : Fin 2, ∑ k : Fin 2, (m r • x r) * (∑ l : Fin 2, N k l • E k l) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ r : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            (m r • x r) * (N k l • E k l) := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [Finset.mul_sum]
      _ = ∑ r : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            if r = k then (m r * N k l) • x l else 0 := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun k _ =>
            Finset.sum_congr rfl (fun l _ => ?_)))
          rw [smul_mul_smul_comm, hE_right_x]
          split_ifs with h
          · rfl
          · rw [smul_zero]
      _ = ∑ r : Fin 2, ∑ l : Fin 2, (m r * N r l) • x l := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          calc (∑ k : Fin 2, ∑ l : Fin 2, if r = k then (m r * N k l) • x l else 0)
              = ∑ l : Fin 2, ∑ k : Fin 2, if r = k then (m r * N k l) • x l else 0 :=
                Finset.sum_comm
            _ = ∑ l : Fin 2, (m r * N r l) • x l := by
              refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [Finset.sum_eq_single r]
              · rw [if_pos rfl]
              · intro k _ hkr
                rw [if_neg (Ne.symm hkr)]
              · intro hr
                exact absurd (Finset.mem_univ r) hr
      _ = ∑ l : Fin 2, ∑ r : Fin 2, (m r * N r l) • x l := Finset.sum_comm
      _ = ∑ l : Fin 2, (Nᵀ • m) l • x l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          change (∑ r : Fin 2, (m r * N r l) • x l) = (Nᵀ.mulVec m) l • x l
          rw [Matrix.mulVec_transpose, Matrix.vecMul_apply_eq_sum, Finset.sum_smul]
  have hΦ_left : ∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      σ b * (Φ m : A) = (Φ (b.2 i • m) : A) := by
    intro b m
    rw [hσ_decomp, add_mul]
    have hz : σ ((b.1, 0) : BlockQuot F 2) * (Φ m : A) = 0 := by
      change σ ((b.1, 0) : BlockQuot F 2) * (∑ r : Fin 2, m r • x r) = 0
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [mul_smul_comm, hx_left_matrix, smul_zero]
    rw [hz, zero_add]
    change σ ((0, b.2) : BlockQuot F 2) * (∑ r : Fin 2, m r • x r) =
      ∑ r : Fin 2, (b.2 i * m r) • x r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [mul_smul_comm, hx_left_field, smul_smul, mul_comm (m r) (b.2 i)]
  have hΦ_right : ∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      (Φ m : A) * σ b = (Φ (b.1ᵀ • m) : A) := by
    intro b m
    rw [hσ_decomp, mul_add, hΦ_matrix]
    have hz : (Φ m : A) * σ ((0, b.2) : BlockQuot F 2) = 0 := by
      change (∑ r : Fin 2, m r • x r) * σ ((0, b.2) : BlockQuot F 2) = 0
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro r _
      rw [smul_mul_assoc, hfield_right_zero, smul_zero]
    rw [hz, add_zero]
  refine ⟨Φe, ?_, ?_⟩
  · exact hΦ_left
  · exact hΦ_right

end
end Dim8TriMixedOp
end Zpd


namespace Zpd
namespace Dim8TriMixedOp

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants Dim8TriMixed Dim8SplitExtension

noncomputable section

variable {F : Type u} [Field F]

/-- Full-coefficient row-vector square-zero model. -/
abbrev TriM2OpExt (F : Type u) [Field F] : Type u :=
  TrivSqZeroExt (BlockQuot F 2) (Fin 2 → F)

/-- Projection to the zeroth field coordinate for the left action. -/
def opExtLeftHom : BlockQuot F 2 →+* F where
  toFun b := b.2 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Transpose gives the right matrix action on row vectors. -/
def opExtRightHom : (BlockQuot F 2)ᵐᵒᵖ →+* Matrix (Fin 2) (Fin 2) F where
  toFun b := b.unop.1ᵀ
  map_one' := Matrix.transpose_one
  map_mul' b c := by
    change (c.unop.1 * b.unop.1)ᵀ = b.unop.1ᵀ * c.unop.1ᵀ
    exact Matrix.transpose_mul _ _
  map_zero' := Matrix.transpose_zero
  map_add' _ _ := Matrix.transpose_add _ _

instance opExtLeftSMul : SMul (BlockQuot F 2) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (opExtLeftHom (F := F))

instance opExtRightSMul : SMul (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (opExtRightHom (F := F))

instance opExtLeftModule : Module (BlockQuot F 2) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (opExtLeftHom (F := F))

instance opExtRightModule : Module (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (opExtRightHom (F := F))

lemma opExt_left_smul (b : BlockQuot F 2) (m : Fin 2 → F) :
    b • m = b.2 0 • m := rfl

lemma opExt_right_smul (b : (BlockQuot F 2)ᵐᵒᵖ) (m : Fin 2 → F) :
    b • m = b.unop.1ᵀ • m := rfl

instance opExtSMulCommClass : SMulCommClass (BlockQuot F 2) (BlockQuot F 2)ᵐᵒᵖ
    (Fin 2 → F) where
  smul_comm b c m := by
    simp only [opExt_left_smul, opExt_right_smul]
    exact smul_comm (b.2 0) c.unop.1ᵀ m

instance opExtLeftScalarTower : IsScalarTower F (BlockQuot F 2) (Fin 2 → F) where
  smul_assoc a b m := by
    change (a • (b.2 0)) • m = a • ((b.2 0) • m)
    exact smul_assoc a (b.2 0) m

instance opExtRightScalarTower : IsScalarTower F (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc a b m := by
    change (a • b.unop.1ᵀ) • m = a • (b.unop.1ᵀ • m)
    exact smul_assoc a b.unop.1ᵀ m

lemma finrank_triM2OpExt : Module.finrank F (TriM2OpExt F) = 8 := by
  rw [finrank_trivSqZeroExt, finrank_blockQuot,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

instance opExtFiniteDimensional : FiniteDimensional F (TriM2OpExt F) :=
  Module.finite_of_finrank_pos (by rw [finrank_triM2OpExt]; norm_num)

/-- Use the generic split-extension equivalence with the full-coefficient
row-vector model. -/
lemma algEquiv_triM2OpExt_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥)
    (Ψ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J)
    (hΨ : IsCrossRightBimoduleEquiv σ J 0 Ψ) :
    Nonempty (A ≃ₐ[F] TriM2OpExt F) := by
  classical
  let q : TriM2OpExt F →ₐ[F] BlockQuot F 2 :=
    TrivSqZeroExt.fstHom F (BlockQuot F 2) (Fin 2 → F)
  let τ : BlockQuot F 2 →ₐ[F] TriM2OpExt F :=
    TrivSqZeroExt.inlAlgHom F (BlockQuot F 2) (Fin 2 → F)
  have hqτ : ∀ b, q (τ b) = b := fun _ => rfl
  let K : Ideal (TriM2OpExt F) := RingHom.ker (q : TriM2OpExt F →+* BlockQuot F 2)
  have hK : RingHom.ker (q : TriM2OpExt F →+* BlockQuot F 2) = K := rfl
  have hK2 : K * K = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    have hx0 : x.fst = 0 := by
      have h := RingHom.mem_ker.mp hx
      exact h
    have hy0 : y.fst = 0 := by
      have h := RingHom.mem_ker.mp hy
      exact h
    apply TrivSqZeroExt.ext
    · change x.fst * y.fst = 0
      rw [hx0, zero_mul]
    · change x.fst • y.snd + MulOpposite.op y.fst • x.snd = 0
      rw [hx0, hy0]
      simp only [zero_smul, MulOpposite.op_zero, add_zero]
  let φ : idealSubmoduleF (F := F) J ≃ₗ[F] idealSubmoduleF (F := F) K :=
    { toFun := fun z => ⟨TrivSqZeroExt.inr (Ψ.symm z), by
        rw [mem_idealSubmoduleF, RingHom.mem_ker]
        rfl⟩
      invFun := fun z => Ψ z.1.snd
      map_add' := by
        intro z w
        apply Subtype.ext
        change TrivSqZeroExt.inr (Ψ.symm (z + w)) =
          TrivSqZeroExt.inr (Ψ.symm z) + TrivSqZeroExt.inr (Ψ.symm w)
        rw [map_add, TrivSqZeroExt.inr_add]
      map_smul' := by
        intro c z
        apply Subtype.ext
        change TrivSqZeroExt.inr (Ψ.symm (c • z)) = c • TrivSqZeroExt.inr (Ψ.symm z)
        rw [map_smul, TrivSqZeroExt.inr_smul]
      left_inv := by
        intro z
        exact Ψ.apply_symm_apply z
      right_inv := by
        intro z
        apply Subtype.ext
        change TrivSqZeroExt.inr (Ψ.symm (Ψ z.1.snd)) = z.1
        rw [Ψ.symm_apply_apply]
        have hz0 : z.1.fst = 0 := by
          have h := RingHom.mem_ker.mp z.2
          exact h
        apply TrivSqZeroExt.ext
        · exact hz0.symm
        · rfl }
  have hφ_left : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealLeftMul (F := F) J (σ b) z) = idealLeftMul (F := F) K (τ b) (φ z) := by
    intro b z
    apply Subtype.ext
    change TrivSqZeroExt.inr (Ψ.symm (idealLeftMul (F := F) J (σ b) z)) =
      TrivSqZeroExt.inl b * TrivSqZeroExt.inr (Ψ.symm z)
    rw [TrivSqZeroExt.inl_mul_inr]
    apply TrivSqZeroExt.ext
    · rfl
    · apply Ψ.injective
      simp only [TrivSqZeroExt.snd_inr, Ψ.apply_symm_apply]
      apply Subtype.ext
      change σ b * (z : A) = (Ψ (b • Ψ.symm z) : A)
      rw [opExt_left_smul]
      have h := hΨ.1 b (Ψ.symm z)
      rw [Ψ.apply_symm_apply] at h
      exact h
  have hφ_right : ∀ (b : BlockQuot F 2) (z : idealSubmoduleF (F := F) J),
      φ (idealRightMul (F := F) J (σ b) z) = idealRightMul (F := F) K (τ b) (φ z) := by
    intro b z
    apply Subtype.ext
    change TrivSqZeroExt.inr (Ψ.symm (idealRightMul (F := F) J (σ b) z)) =
      TrivSqZeroExt.inr (Ψ.symm z) * TrivSqZeroExt.inl b
    rw [TrivSqZeroExt.inr_mul_inl]
    apply TrivSqZeroExt.ext
    · rfl
    · apply Ψ.injective
      simp only [TrivSqZeroExt.snd_inr, Ψ.apply_symm_apply]
      apply Subtype.ext
      change (z : A) * σ b = (Ψ (MulOpposite.op b • Ψ.symm z) : A)
      rw [opExt_right_smul, MulOpposite.unop_op]
      have h := hΨ.2 b (Ψ.symm z)
      rw [Ψ.apply_symm_apply] at h
      exact h
  exact ⟨splitExtensionAlgEquiv π σ hπσ hker q τ hqτ hK φ hJ2 hK2 hφ_left hφ_right⟩

/-- Canonical `some 0 → none` support, before reassociation to the opposite
of the paper's triangular model. -/
lemma triM2OpExt_of_section_cross_zero
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some 0) none) :
    Nonempty (A ≃ₐ[F] TriM2OpExt F) := by
  obtain ⟨Ψ, hΨ⟩ := exists_crossRight_bimoduleEquiv σ J hJdim 0 hsupport
  exact algEquiv_triM2OpExt_of_section σ π hπσ J hker hJ2 Ψ hΨ

end
end Dim8TriMixedOp
end Zpd


namespace Zpd
namespace Dim8TriMixedOp

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants Dim8TriMixed

noncomputable section

variable {F : Type u} [Field F]

/-- Reassociate and transpose the full-coefficient row model to obtain the
opposite of `TriM2 F × F`. -/
def triM2OpExtLinearEquiv : TriM2OpExt F ≃ₗ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ where
  toFun x := MulOpposite.op ((((x.fst.1ᵀ, x.fst.2 0), x.snd), x.fst.2 1))
  invFun y := ((y.unop.1.1.1ᵀ, fun k => if k = 0 then y.unop.1.1.2 else y.unop.2),
    y.unop.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply TrivSqZeroExt.ext
    · apply Prod.ext
      · exact Matrix.transpose_transpose _
      · funext k
        fin_cases k <;> rfl
    · rfl
  right_inv y := by
    apply congrArg MulOpposite.op
    apply Prod.ext
    · apply TrivSqZeroExt.ext
      · apply Prod.ext
        · exact Matrix.transpose_transpose _
        · rfl
      · rfl
    · rfl

/-- The transpose/reassociation map is an algebra equivalence. -/
def triM2OpExtAlgEquiv : TriM2OpExt F ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ := by
  let f : TriM2OpExt F →ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ :=
    AlgHom.ofLinearMap triM2OpExtLinearEquiv.toLinearMap (by
      apply congrArg MulOpposite.op
      apply Prod.ext
      · apply TrivSqZeroExt.ext
        · apply Prod.ext
          · exact Matrix.transpose_one
          · rfl
        · rfl
      · rfl) (by
      intro x y
      apply congrArg MulOpposite.op
      apply Prod.ext
      · apply TrivSqZeroExt.ext
        · apply Prod.ext
          · exact Matrix.transpose_mul _ _
          · change x.fst.2 0 * y.fst.2 0 = y.fst.2 0 * x.fst.2 0
            exact mul_comm _ _
        · change x.fst.2 0 • y.snd + y.fst.1ᵀ • x.snd =
            y.fst.1ᵀ • x.snd + x.fst.2 0 • y.snd
          exact add_comm _ _
      · change x.fst.2 1 * y.fst.2 1 = y.fst.2 1 * x.fst.2 1
        exact mul_comm _ _)
  exact AlgEquiv.ofBijective f triM2OpExtLinearEquiv.bijective

/-- The canonical `W₀` branch with the paper's opposite model as target. -/
lemma triM2Op_of_section_cross_zero
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some 0) none) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ) := by
  obtain ⟨e⟩ := triM2OpExt_of_section_cross_zero σ π hπσ J hker hJ2 hJdim hsupport
  exact ⟨e.trans triM2OpExtAlgEquiv⟩

/-- Transport the opposite branch to the `W₁` support. -/
lemma triM2Op_of_section_cross_one
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some 1) none) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ) := by
  let σ' : BlockQuot F 2 →ₐ[F] A := σ.comp (blockSwap (F := F)).symm.toAlgHom
  let π' : A →ₐ[F] BlockQuot F 2 := (blockSwap (F := F)).toAlgHom.comp π
  have hπσ' : ∀ b, π' (σ' b) = b := by
    intro b
    change blockSwap (π (σ (blockSwap.symm b))) = b
    rw [hπσ, AlgEquiv.apply_symm_apply]
  have hker' : RingHom.ker (π' : A →+* BlockQuot F 2) = J := by
    rw [← hker]
    ext a
    simp only [RingHom.mem_ker]
    change blockSwap (π a) = 0 ↔ π a = 0
    constructor
    · intro h
      apply (blockSwap (F := F)).injective
      rw [map_zero]
      exact h
    · intro h
      rw [h, map_zero]
  have hnone : blockIdems σ' none = blockIdems σ none := by
    dsimp only [blockIdems, σ']
    rw [AlgHom.comp_apply]
    change σ ((blockSwap (F := F)).symm (blockComp (F := F) 2 none)) = _
    rw [blockSwap_symm_none]
  have hsome : blockIdems σ' (some 0) = blockIdems σ (some 1) := by
    dsimp only [blockIdems, σ']
    rw [AlgHom.comp_apply]
    change σ ((blockSwap (F := F)).symm (blockComp (F := F) 2 (some 0))) = _
    rw [blockSwap_symm_some_zero]
  have hsupport' : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ') J (some 0) none := by
    rw [hsupport]
    ext x
    change (x ∈ J ∧ blockIdems σ (some 1) * x * blockIdems σ none = x) ↔
      (x ∈ J ∧ blockIdems σ' (some 0) * x * blockIdems σ' none = x)
    rw [hnone, hsome]
  exact triM2Op_of_section_cross_zero σ' π' hπσ' J hker' hJ2 hJdim hsupport'

/-- Opposite mixed-corner branch at either field coordinate. -/
lemma triM2Op_of_section_cross
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some i) none) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ) := by
  fin_cases i
  · exact triM2Op_of_section_cross_zero σ π hπσ J hker hJ2 hJdim hsupport
  · exact triM2Op_of_section_cross_one σ π hπσ J hker hJ2 hJdim hsupport

end
end Dim8TriMixedOp
end Zpd


namespace Zpd
namespace Dim8TriMixedOp

open Dim8BlocksFwd Dim8BlocksMain Dim8TriMixed

noncomputable section

variable {F : Type u} [Field F]

/-- A two-dimensional radical in one `some i → none` corner has square zero. -/
lemma ideal_mul_eq_bot_of_crossRight_support
    {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided] (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J (some i) none) :
    J * J = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hxW : x ∈ peirceSub (F := F) (blockIdems σ) J (some i) none := by
    rw [← hsupport]
    exact hx
  have hyW : y ∈ peirceSub (F := F) (blockIdems σ) J (some i) none := by
    rw [← hsupport]
    exact hy
  exact peirceSub_mul_eq_zero (F := F) (blockIdems σ) (blockIdems_mul σ) hxW hyW (by
    intro h
    cases h)

/-- Fully packaged `Wᵢ` branch with target the opposite triangular model. -/
lemma triM2Op_of_jacobson_cross
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8) (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) (Ring.jacobson A) =
      peirceSub (F := F) (blockIdems σ) (Ring.jacobson A) (some i) none) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)ᵐᵒᵖ) := by
  have hJ2 := ideal_mul_eq_bot_of_crossRight_support σ (Ring.jacobson A) i hsupport
  have hJdim := finrank_radical_two_of_section σ π hπσ hker hdim
  exact triM2Op_of_section_cross σ π hπσ (Ring.jacobson A) hker hJ2 hJdim i hsupport

end
end Dim8TriMixedOp
end Zpd
