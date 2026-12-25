import Research.Zpd.Dim8BlocksMain
import Research.Zpd.Dim8BlockInvariants

/-!
# The mixed `M₂`-to-field radical in dimension two

This file constructs the exact bimodule model used in the `t = 2`,
`Vᵢ` branch of Proposition `prop:blocks`.  No zpd hypothesis is needed for
these structural constructions.
-/

open scoped RightActions
open LinearMap

universe u v

namespace Zpd
namespace Dim8TriMixed

open Dim8BlocksFwd Dim8BlocksMain

noncomputable section

variable {F : Type u} [Field F]

/-- The block idempotents coming from a section of `M₂ × F²`. -/
noncomputable def blockIdems {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) : Option (Fin 2) → A :=
  fun o => σ (blockComp (F := F) 2 o)

lemma blockIdems_mul {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (p q : Option (Fin 2)) :
    blockIdems σ p * blockIdems σ q =
      if p = q then blockIdems σ p else 0 := by
  dsimp only [blockIdems]
  rw [← map_mul, blockComp_mul]
  split_ifs with h
  · rfl
  · exact map_zero σ

lemma blockIdems_sum {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) :
    ∑ o : Option (Fin 2), blockIdems σ o = 1 := by
  dsimp only [blockIdems]
  rw [← map_sum, blockComp_sum, map_one]

/-- The predicate saying that a linear equivalence with the radical
intertwines the two actions of the split quotient.  On the right only the
`i`-th scalar coordinate acts; on the left only the matrix coordinate acts. -/
def IsCrossLeftBimoduleEquiv {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided] (i : Fin 2)
    (Φ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J) : Prop :=
  (∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      σ b * (Φ m : A) = (Φ (b.1 • m) : A)) ∧
    (∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      (Φ m : A) * σ b = (Φ (b.2 i • m) : A))

/-- A two-dimensional radical supported in one `none → some i` corner has
the expected column-vector bimodule equivalence. -/
lemma exists_crossLeft_bimoduleEquiv
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided]
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some i)) :
    ∃ Φ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J,
      IsCrossLeftBimoduleEquiv σ J i Φ := by
  classical
  let eO := blockIdems σ
  have hmulO := blockIdems_mul σ
  let M : Mat2Units A := liftedM2 σ
  have h_e0 : M.e0 = eO none := rfl
  let E : Fin 2 → Fin 2 → A := fun k l => liftE σ k l
  have hE_mul : ∀ k l r s : Fin 2,
      E k l * E r s = if l = r then E k s else 0 :=
    fun k l r s => liftE_mul σ k l r s
  have hWdim : Module.finrank F
      (peirceSub (F := F) eO J none (some i)) = 2 := by
    rw [← hsupport]
    exact hJdim
  have hWnontriv : Nontrivial (peirceSub (F := F) eO J none (some i)) :=
    Module.nontrivial_of_finrank_pos (R := F)
      (M := peirceSub (F := F) eO J none (some i)) (by rw [hWdim]; norm_num)
  obtain ⟨zW, hzW0⟩ := exists_ne (0 : peirceSub (F := F) eO J none (some i))
  let z : A := (zW : A)
  have hzW : z ∈ peirceSub (F := F) eO J none (some i) := zW.2
  have hz0 : z ≠ 0 := by
    intro hz
    exact hzW0 (Subtype.ext hz)
  have hz_left : eO none * z = z := peirce_left_of_mem hmulO hzW
  have hz_right : z * eO (some i) = z := peirce_right_of_mem hmulO hzW
  have hPQ : M.P * z + M.Q * z = z := by
    have h := congrArg (fun a : A => a * z) M.sum_PQ
    rw [add_mul, h_e0, hz_left] at h
    exact h
  -- Pick a column of the matrix block along which `z` has a nonzero entry.
  let c : Fin 2 := if M.P * z = 0 then 1 else 0
  let x : Fin 2 → A := fun r => E r c * z
  have he0_E : ∀ r s : Fin 2, M.e0 * E r s = E r s := by
    intro r s
    change σ ((1, 0) : BlockQuot F 2) *
      σ (Dim8Blocks.bE (F := F) (ι := Fin 2) r s) = _
    rw [← map_mul]
    congr 1
    apply Prod.ext
    · exact one_mul _
    · funext k
      exact zero_mul _
  have hxW : ∀ r, x r ∈ peirceSub (F := F) eO J none (some i) := by
    intro r
    exact left_mul_mem_cross_left hmulO M h_e0 hzW (he0_E r c)
  have hE_left_x : ∀ k l r : Fin 2,
      E k l * x r = if l = r then x k else 0 := by
    intro k l r
    dsimp only [x]
    calc E k l * (E r c * z) = (E k l * E r c) * z := by rw [mul_assoc]
      _ = (if l = r then E k c else 0) * z := by rw [hE_mul]
      _ = if l = r then x k else 0 := by
        split_ifs with h
        · rfl
        · rw [zero_mul]
  have hxP0 : M.P * x 0 = x 0 := by
    change E 0 0 * x 0 = x 0
    rw [hE_left_x, if_pos rfl]
  have hxP1 : M.P * x 1 = 0 := by
    change E 0 0 * x 1 = 0
    rw [hE_left_x]
    norm_num
  have hx0 : ∀ r, x r ≠ 0 := by
    by_cases hPz : M.P * z = 0
    · have hQz : M.Q * z = z := by
        rw [hPz, zero_add] at hPQ
        exact hPQ
      have hc : c = 1 := by simp only [c, if_pos hPz]
      intro r
      fin_cases r
      · change E 0 c * z ≠ 0
        rw [hc]
        change M.U * z ≠ 0
        intro hzero
        have h := congrArg (fun a : A => M.V * a) hzero
        rw [mul_zero, ← mul_assoc, M.VU, hQz] at h
        exact hz0 h
      · change E 1 c * z ≠ 0
        rw [hc]
        change M.Q * z ≠ 0
        rw [hQz]
        exact hz0
    · have hc : c = 0 := by simp only [c, if_neg hPz]
      intro r
      fin_cases r
      · change E 0 c * z ≠ 0
        rw [hc]
        exact hPz
      · change E 1 c * z ≠ 0
        rw [hc]
        change M.V * z ≠ 0
        intro hzero
        have h := congrArg (fun a : A => M.U * a) hzero
        rw [mul_zero, ← mul_assoc, M.UV] at h
        exact hPz h
  have hxlin : ∀ a b : F, a • x 0 + b • x 1 = 0 → a = 0 ∧ b = 0 :=
    pair_indep_of_left_idem hxP0 hxP1 (hx0 0) (hx0 1)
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
        change (∑ r : Fin 2, (a * m r) • x r) =
          a • (∑ r : Fin 2, m r • x r)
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
  -- Every vector in the corner is killed on the left by all field blocks.
  have hfield_left_zero : ∀ (v : Fin 2 → F) (r : Fin 2),
      σ ((0, v) : BlockQuot F 2) * x r = 0 := by
    intro v r
    have hxleft : eO none * x r = x r := peirce_left_of_mem hmulO (hxW r)
    calc σ ((0, v) : BlockQuot F 2) * x r
        = σ ((0, v) : BlockQuot F 2) * (eO none * x r) := by rw [hxleft]
      _ = (σ ((0, v) : BlockQuot F 2) * eO none) * x r := by rw [mul_assoc]
      _ = 0 := by
        have hb : ((0, v) : BlockQuot F 2) * blockComp (F := F) 2 none = 0 := by
          apply Prod.ext
          · exact zero_mul _
          · funext k
            exact mul_zero _
        dsimp only [eO, blockIdems]
        rw [← map_mul, hb, map_zero, zero_mul]
  -- On the right, the complete field coordinate `v` acts through `v i`.
  have hx_right_field : ∀ (v : Fin 2 → F) (r : Fin 2),
      x r * σ ((0, v) : BlockQuot F 2) = v i • x r := by
    intro v r
    have hxright : x r * eO (some i) = x r := peirce_right_of_mem hmulO (hxW r)
    have hfield : fieldOne (F := F) 2 i * v = v i • fieldOne (F := F) 2 i := by
      funext k
      simp only [Pi.mul_apply, fieldOne_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk
        simp only [if_true, one_mul, mul_one]
      · simp only [if_neg hk, zero_mul, mul_zero]
    calc x r * σ ((0, v) : BlockQuot F 2)
        = (x r * eO (some i)) * σ ((0, v) : BlockQuot F 2) := by rw [hxright]
      _ = x r * (eO (some i) * σ ((0, v) : BlockQuot F 2)) := by rw [mul_assoc]
      _ = x r * σ ((0, fieldOne (F := F) 2 i * v) : BlockQuot F 2) := by
        dsimp only [eO, blockIdems]
        rw [← map_mul, blockComp_cross_left]
      _ = x r * σ (v i • blockComp (F := F) 2 (some i)) := by
        rw [hfield]
        congr 2
        apply Prod.ext
        · change (0 : Matrix (Fin 2) (Fin 2) F) = v i • (0 : Matrix (Fin 2) (Fin 2) F)
          rw [smul_zero]
        · rfl
      _ = x r * (v i • eO (some i)) := by
        rw [map_smul]
        rfl
      _ = v i • (x r * eO (some i)) := by rw [mul_smul_comm]
      _ = v i • x r := by rw [hxright]
  -- The matrix block kills the corner on the right.
  have hx_right_matrix : ∀ (N : Matrix (Fin 2) (Fin 2) F) (r : Fin 2),
      x r * σ ((N, 0) : BlockQuot F 2) = 0 := by
    intro N r
    have hxright : x r * eO (some i) = x r := peirce_right_of_mem hmulO (hxW r)
    calc x r * σ ((N, 0) : BlockQuot F 2)
        = (x r * eO (some i)) * σ ((N, 0) : BlockQuot F 2) := by rw [hxright]
      _ = x r * (eO (some i) * σ ((N, 0) : BlockQuot F 2)) := by rw [mul_assoc]
      _ = 0 := by
        have hb : blockComp (F := F) 2 (some i) * ((N, 0) : BlockQuot F 2) = 0 := by
          apply Prod.ext
          · exact zero_mul _
          · funext k
            exact mul_zero _
        dsimp only [eO, blockIdems]
        rw [← map_mul, hb, map_zero, mul_zero]
  have hσ_decomp : ∀ b : BlockQuot F 2,
      σ b = σ ((b.1, 0) : BlockQuot F 2) + σ ((0, b.2) : BlockQuot F 2) := by
    intro b
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp only [Prod.fst_add, add_zero])
      (by simp only [Prod.snd_add, zero_add])
  -- Expand a matrix embedded in the quotient in lifted matrix units.
  have hσM_sum : ∀ N : Matrix (Fin 2) (Fin 2) F,
      σ ((N, 0) : BlockQuot F 2) = ∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l := by
    intro N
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
    simp only [map_sum, map_smul, E, liftE]
  -- The matrix action on the radical basis is the ordinary column action.
  have hΦ_matrix : ∀ (N : Matrix (Fin 2) (Fin 2) F) (m : Fin 2 → F),
      σ ((N, 0) : BlockQuot F 2) * (Φ m : A) = (Φ (N • m) : A) := by
    intro N m
    change σ ((N, 0) : BlockQuot F 2) * (∑ r : Fin 2, m r • x r) =
      ∑ k : Fin 2, (N • m) k • x k
    rw [hσM_sum]
    calc (∑ k : Fin 2, ∑ l : Fin 2, N k l • E k l) *
          (∑ r : Fin 2, m r • x r)
        = ∑ k : Fin 2, (∑ l : Fin 2, N k l • E k l) *
            (∑ r : Fin 2, m r • x r) := by rw [Finset.sum_mul]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, (N k l • E k l) *
            (∑ r : Fin 2, m r • x r) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ r : Fin 2,
            (N k l • E k l) * (m r • x r) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          rw [Finset.mul_sum]
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ r : Fin 2,
            if l = r then (N k l * m r) • x k else 0 := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ =>
            Finset.sum_congr rfl (fun r _ => ?_)))
          rw [smul_mul_smul_comm, hE_left_x]
          split_ifs with h
          · rfl
          · rw [smul_zero]
      _ = ∑ k : Fin 2, ∑ r : Fin 2, (N k r * m r) • x k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          calc (∑ l : Fin 2, ∑ r : Fin 2,
                if l = r then (N k l * m r) • x k else 0)
              = ∑ r : Fin 2, ∑ l : Fin 2,
                if l = r then (N k l * m r) • x k else 0 := Finset.sum_comm
            _ = ∑ r : Fin 2, (N k r * m r) • x k := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [Finset.sum_eq_single r]
              · rw [if_pos rfl]
              · intro l _ hlr
                rw [if_neg hlr]
              · intro hr
                exact absurd (Finset.mem_univ r) hr
      _ = ∑ k : Fin 2, (N • m) k • x k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          change (∑ r : Fin 2, (N k r * m r) • x k) = (N.mulVec m) k • x k
          rw [Matrix.mulVec_apply_eq_sum, Finset.sum_smul]
  have hΦ_left : ∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      σ b * (Φ m : A) = (Φ (b.1 • m) : A) := by
    intro b m
    rw [hσ_decomp, add_mul, hΦ_matrix]
    have hz : σ ((0, b.2) : BlockQuot F 2) * (Φ m : A) = 0 := by
      change σ ((0, b.2) : BlockQuot F 2) * (∑ r : Fin 2, m r • x r) = 0
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [mul_smul_comm, hfield_left_zero, smul_zero]
    rw [hz, add_zero]
  have hΦ_right : ∀ (b : BlockQuot F 2) (m : Fin 2 → F),
      (Φ m : A) * σ b = (Φ (b.2 i • m) : A) := by
    intro b m
    rw [hσ_decomp, mul_add]
    have hz : (Φ m : A) * σ ((b.1, 0) : BlockQuot F 2) = 0 := by
      change (∑ r : Fin 2, m r • x r) * σ ((b.1, 0) : BlockQuot F 2) = 0
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro r _
      rw [smul_mul_assoc, hx_right_matrix, smul_zero]
    rw [hz, zero_add]
    change (∑ r : Fin 2, m r • x r) * σ ((0, b.2) : BlockQuot F 2) =
      ∑ r : Fin 2, (b.2 i * m r) • x r
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [smul_mul_assoc, hx_right_field, smul_smul, mul_comm (m r) (b.2 i)]
  refine ⟨Φe, ?_, ?_⟩
  · intro b m
    exact hΦ_left b m
  · intro b m
    exact hΦ_right b m

end
end Dim8TriMixed
end Zpd


namespace Zpd
namespace Dim8TriMixed

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants

noncomputable section

variable {F : Type u} [Field F]

/-- The full-coefficient square-zero model for the `V₀` radical. -/
abbrev TriM2Ext (F : Type u) [Field F] : Type u :=
  TrivSqZeroExt (BlockQuot F 2) (Fin 2 → F)

/-- The left matrix action in the full-coefficient model. -/
instance extLeftSMul : SMul (BlockQuot F 2) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F))

/-- Projection to the zeroth field coordinate, used for the right action. -/
def extRightHom : (BlockQuot F 2)ᵐᵒᵖ →+* F where
  toFun b := b.unop.2 0
  map_one' := rfl
  map_mul' _ _ := mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The right scalar action in the full-coefficient model. -/
instance extRightSMul : SMul (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (extRightHom (F := F))

instance extLeftModule : Module (BlockQuot F 2) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F)
    (RingHom.fst (Matrix (Fin 2) (Fin 2) F) (Fin 2 → F))

instance extRightModule : Module (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (extRightHom (F := F))

lemma ext_left_smul (b : BlockQuot F 2) (m : Fin 2 → F) :
    b • m = b.1 • m := rfl

lemma ext_right_smul (b : (BlockQuot F 2)ᵐᵒᵖ) (m : Fin 2 → F) :
    b • m = b.unop.2 0 • m := rfl

instance extSMulCommClass : SMulCommClass (BlockQuot F 2) (BlockQuot F 2)ᵐᵒᵖ
    (Fin 2 → F) where
  smul_comm b c m := by
    simp only [ext_left_smul, ext_right_smul]
    exact smul_comm b.1 (c.unop.2 0) m

instance extLeftScalarTower : IsScalarTower F (BlockQuot F 2) (Fin 2 → F) where
  smul_assoc a b m := by
    change (a • b.1) • m = a • (b.1 • m)
    exact smul_assoc a b.1 m

instance extRightScalarTower : IsScalarTower F (BlockQuot F 2)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc a b m := by
    change (a • (b.unop.2 0)) • m = a • ((b.unop.2 0) • m)
    exact smul_assoc a (b.unop.2 0) m

/-- The full-coefficient model has dimension eight. -/
lemma finrank_triM2Ext : Module.finrank F (TriM2Ext F) = 8 := by
  rw [finrank_trivSqZeroExt, finrank_blockQuot,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

instance extFiniteDimensional : FiniteDimensional F (TriM2Ext F) :=
  Module.finite_of_finrank_pos (by rw [finrank_triM2Ext]; norm_num)

/-- Construct the split square-zero extension from a radical bimodule
equivalence.  This is the full-block version of the final part of
`t0_d8_of_section`. -/
lemma algEquiv_triM2Ext_of_section
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥) (hdim : Module.finrank F A = 8)
    (Φ : (Fin 2 → F) ≃ₗ[F] idealSubmoduleF (F := F) J)
    (hΦ : IsCrossLeftBimoduleEquiv σ J 0 Φ) :
    Nonempty (A ≃ₐ[F] TriM2Ext F) := by
  classical
  let jPart : A → idealSubmoduleF (F := F) J := fun a =>
    ⟨a - σ (π a), by
      have hπj : π (a - σ (π a)) = 0 := by rw [map_sub, hπσ, sub_self]
      have hmem : a - σ (π a) ∈ RingHom.ker (π : A →+* BlockQuot F 2) := by
        rw [RingHom.mem_ker]
        exact hπj
      rw [hker] at hmem
      exact hmem⟩
  have jPart_add : ∀ a b : A, jPart (a + b) = jPart a + jPart b := by
    intro a b
    apply Subtype.ext
    change a + b - σ (π (a + b)) = (a - σ (π a)) + (b - σ (π b))
    rw [map_add, map_add]
    abel
  have jPart_smul : ∀ (c : F) (a : A), jPart (c • a) = c • jPart a := by
    intro c a
    apply Subtype.ext
    change c • a - σ (π (c • a)) = c • (a - σ (π a))
    rw [map_smul, map_smul, smul_sub]
  have hmulJ0 : ∀ x y : A, x ∈ J → y ∈ J → x * y = 0 := by
    intro x y hx hy
    have hmem : x * y ∈ J * J := Ideal.mul_mem_mul hx hy
    rw [hJ2] at hmem
    exact Ideal.mem_bot.mp hmem
  have jPart_mul : ∀ a b : A, jPart (a * b) =
      (⟨σ (π a) * (jPart b : A), J.mul_mem_left _ (jPart b).2⟩ :
        idealSubmoduleF (F := F) J) +
      (⟨(jPart a : A) * σ (π b), J.mul_mem_right _ (jPart a).2⟩ :
        idealSubmoduleF (F := F) J) := by
    intro a b
    apply Subtype.ext
    change a * b - σ (π (a * b)) =
      σ (π a) * (jPart b : A) + (jPart a : A) * σ (π b)
    have ha : a = σ (π a) + (jPart a : A) := by
      change a = σ (π a) + (a - σ (π a))
      abel
    have hb : b = σ (π b) + (jPart b : A) := by
      change b = σ (π b) + (b - σ (π b))
      abel
    have hzero : (jPart a : A) * (jPart b : A) = 0 :=
      hmulJ0 _ _ (jPart a).2 (jPart b).2
    rw [map_mul π]
    calc a * b - σ (π a * π b)
        = (σ (π a) + (jPart a : A)) * (σ (π b) + (jPart b : A)) -
            σ (π a) * σ (π b) := by rw [← ha, ← hb, map_mul σ]
      _ = σ (π a) * (jPart b : A) + (jPart a : A) * σ (π b) +
            (jPart a : A) * (jPart b : A) := by noncomm_ring
      _ = σ (π a) * (jPart b : A) + (jPart a : A) * σ (π b) := by
          rw [hzero, add_zero]
  have hΦ_symm : ∀ z : idealSubmoduleF (F := F) J,
      (Φ (Φ.symm z) : A) = (z : A) := by
    intro z
    exact congrArg Subtype.val (Φ.apply_symm_apply z)
  have hcoord : ∀ a b : A,
      Φ.symm (jPart (a * b)) =
        (π a) • Φ.symm (jPart b) + MulOpposite.op (π b) • Φ.symm (jPart a) := by
    intro a b
    let Na := Φ.symm (jPart a)
    let Nb := Φ.symm (jPart b)
    let T : Fin 2 → F := (π a) • Nb + MulOpposite.op (π b) • Na
    have hT : Φ T = jPart (a * b) := by
      apply Subtype.ext
      change (Φ T : A) = (jPart (a * b) : A)
      calc (Φ T : A) = σ (π a) * (Φ Nb : A) + (Φ Na : A) * σ (π b) := by
            change (Φ ((π a) • Nb + MulOpposite.op (π b) • Na) : A) = _
            rw [map_add]
            change (Φ ((π a) • Nb) : A) + (Φ (MulOpposite.op (π b) • Na) : A) = _
            rw [ext_left_smul, ext_right_smul, MulOpposite.unop_op,
              ← hΦ.1, ← hΦ.2]
        _ = σ (π a) * (jPart b : A) + (jPart a : A) * σ (π b) := by
            rw [hΦ_symm, hΦ_symm]
        _ = (jPart (a * b) : A) := by rw [jPart_mul]; rfl
    calc Φ.symm (jPart (a * b)) = Φ.symm (Φ T) := by rw [hT]
      _ = T := Φ.symm_apply_apply T
  let toFun : A → TriM2Ext F := fun a => (π a, Φ.symm (jPart a))
  have htoFun_add : ∀ a b : A, toFun (a + b) = toFun a + toFun b := by
    intro a b
    apply TrivSqZeroExt.ext
    · exact map_add π a b
    · change Φ.symm (jPart (a + b)) = Φ.symm (jPart a) + Φ.symm (jPart b)
      rw [jPart_add, map_add]
  have htoFun_smul : ∀ (c : F) (a : A), toFun (c • a) = c • toFun a := by
    intro c a
    apply TrivSqZeroExt.ext
    · exact map_smul π c a
    · change Φ.symm (jPart (c • a)) = c • Φ.symm (jPart a)
      rw [jPart_smul, map_smul]
  let toLin : A →ₗ[F] TriM2Ext F :=
    { toFun := toFun, map_add' := htoFun_add, map_smul' := htoFun_smul }
  have htoLin_ker : ∀ a : A, toLin a = 0 → a = 0 := by
    intro a ha
    have hπa : π a = 0 := congrArg TrivSqZeroExt.fst ha
    have hsnd : Φ.symm (jPart a) = 0 := congrArg TrivSqZeroExt.snd ha
    have hj : jPart a = 0 := by
      have h := congrArg Φ hsnd
      simpa only [Φ.apply_symm_apply, map_zero] using h
    have hval : a - σ (π a) = 0 := congrArg Subtype.val hj
    rw [hπa, map_zero, sub_zero] at hval
    exact hval
  have htoLin_inj : Function.Injective toLin := by
    intro a b hab
    have hz : toLin (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp (htoLin_ker (a - b) hz)
  have htoLin_surj : Function.Surjective toLin := by
    have hfin : Module.finrank F A = Module.finrank F (TriM2Ext F) := by
      rw [hdim, finrank_triM2Ext]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp htoLin_inj
  have htoFun_one : toFun 1 = 1 := by
    apply TrivSqZeroExt.ext
    · exact map_one π
    · change Φ.symm (jPart 1) = 0
      have hj : jPart 1 = 0 := by
        apply Subtype.ext
        change (1 : A) - σ (π 1) = 0
        rw [map_one, map_one, sub_self]
      rw [hj, map_zero]
  have htoFun_mul : ∀ a b : A, toFun (a * b) = toFun a * toFun b := by
    intro a b
    apply TrivSqZeroExt.ext
    · exact map_mul π a b
    · exact hcoord a b
  let toAlg : A →ₐ[F] TriM2Ext F := AlgHom.ofLinearMap toLin htoFun_one htoFun_mul
  exact ⟨AlgEquiv.ofBijective toAlg ⟨htoLin_inj, htoLin_surj⟩⟩

/-- Package the basis construction and the split-extension construction for
support in the canonical `none → some 0` corner. -/
lemma triM2Ext_of_section_cross_zero
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥) (hdim : Module.finrank F A = 8)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some 0)) :
    Nonempty (A ≃ₐ[F] TriM2Ext F) := by
  obtain ⟨Φ, hΦ⟩ := exists_crossLeft_bimoduleEquiv σ J hJdim 0 hsupport
  exact algEquiv_triM2Ext_of_section σ π hπσ J hker hJ2 hdim Φ hΦ

end
end Dim8TriMixed
end Zpd


namespace Zpd
namespace Dim8TriMixed

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants

noncomputable section

variable {F : Type u} [Field F]

/-- The canonical model's left action, exported here because the corresponding
instances in `Dim8BlockInvariants` are section-local. -/
instance triModelLeftSMul : SMul (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

/-- The canonical model's right scalar action. -/
instance triModelRightSMul : SMul (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  SMul.comp (Fin 2 → F) (Dim8BlockModels.triRightHom F)

instance triModelLeftModule : Module (Matrix (Fin 2) (Fin 2) F × F) (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (RingHom.fst (Matrix (Fin 2) (Fin 2) F) F)

instance triModelRightModule : Module (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) :=
  Module.compHom (Fin 2 → F) (Dim8BlockModels.triRightHom F)

lemma triModel_left_smul (r : Matrix (Fin 2) (Fin 2) F × F) (m : Fin 2 → F) :
    r • m = r.1 • m := rfl

lemma triModel_right_smul (r : (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ) (m : Fin 2 → F) :
    r • m = r.unop.2 • m := rfl

instance triModelSMulCommClass : SMulCommClass (Matrix (Fin 2) (Fin 2) F × F)
    (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_comm r s m := by
    simp only [triModel_left_smul, triModel_right_smul]
    exact smul_comm r.1 s.unop.2 m

instance triModelLeftScalarTower : IsScalarTower F (Matrix (Fin 2) (Fin 2) F × F)
    (Fin 2 → F) where
  smul_assoc c r m := by
    change (c • r.1) • m = c • (r.1 • m)
    exact smul_assoc c r.1 m

instance triModelRightScalarTower : IsScalarTower F
    (Matrix (Fin 2) (Fin 2) F × F)ᵐᵒᵖ (Fin 2 → F) where
  smul_assoc c s m := by
    change (c • s.unop.2) • m = c • (s.unop.2 • m)
    exact smul_assoc c s.unop.2 m

/-- Reassociate the full-coefficient model as `TriM2 F × F`.  The two field
coordinates of `v` become respectively the triangular factor's scalar and the
external field factor. -/
def triM2ExtLinearEquiv : TriM2Ext F ≃ₗ[F] (Dim8BlockModels.TriM2 F × F) where
  toFun x := (((x.fst.1, x.fst.2 0), x.snd), x.fst.2 1)
  invFun y := ((y.1.1.1, fun k => if k = 0 then y.1.1.2 else y.2), y.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply TrivSqZeroExt.ext
    · apply Prod.ext
      · rfl
      · funext k
        fin_cases k <;> rfl
    · rfl
  right_inv _ := rfl

/-- The reassociation is multiplicative and unital, hence an algebra
isomorphism with the paper's existing triangular model. -/
def triM2ExtAlgEquiv : TriM2Ext F ≃ₐ[F] (Dim8BlockModels.TriM2 F × F) := by
  let f : TriM2Ext F →ₐ[F] (Dim8BlockModels.TriM2 F × F) :=
    AlgHom.ofLinearMap triM2ExtLinearEquiv.toLinearMap (by rfl) (by
      intro x y
      rfl)
  exact AlgEquiv.ofBijective f triM2ExtLinearEquiv.bijective

/-- Canonical mixed-corner branch, with the paper's model as target. -/
lemma triM2_of_section_cross_zero
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥) (hdim : Module.finrank F A = 8)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some 0)) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) := by
  obtain ⟨e⟩ := triM2Ext_of_section_cross_zero σ π hπσ J hker hJ2 hdim hJdim hsupport
  exact ⟨e.trans triM2ExtAlgEquiv⟩

/-- Swap the two field coordinates of the split quotient. -/
def fieldSwap : (Fin 2 → F) ≃ₐ[F] (Fin 2 → F) :=
  AlgEquiv.piCongrLeft F (fun _ : Fin 2 => F) (Equiv.swap 0 1)

/-- The lift of `fieldSwap` to `M₂ × F²`. -/
def blockSwap : BlockQuot F 2 ≃ₐ[F] BlockQuot F 2 :=
  AlgEquiv.prodCongr AlgEquiv.refl fieldSwap

lemma blockSwap_none :
    blockSwap (F := F) (blockComp (F := F) 2 none) = blockComp (F := F) 2 none := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

lemma blockSwap_some_zero :
    blockSwap (F := F) (blockComp (F := F) 2 (some 0)) =
      blockComp (F := F) 2 (some 1) := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

lemma blockSwap_symm_none :
    blockSwap (F := F).symm (blockComp (F := F) 2 none) = blockComp (F := F) 2 none := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

lemma blockSwap_symm_some_zero :
    blockSwap (F := F).symm (blockComp (F := F) 2 (some 0)) =
      blockComp (F := F) 2 (some 1) := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

/-- Transport the canonical branch to support at `some 1`. -/
lemma triM2_of_section_cross_one
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥) (hdim : Module.finrank F A = 8)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some 1)) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) := by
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
      peirceSub (F := F) (blockIdems σ') J none (some 0) := by
    rw [hsupport]
    ext x
    change (x ∈ J ∧ blockIdems σ none * x * blockIdems σ (some 1) = x) ↔
      (x ∈ J ∧ blockIdems σ' none * x * blockIdems σ' (some 0) = x)
    rw [hnone, hsome]
  exact triM2_of_section_cross_zero σ' π' hπσ' J hker' hJ2 hdim hJdim hsupport'

/-- Mixed-corner branch at either field coordinate. -/
lemma triM2_of_section_cross
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b) (J : Ideal A) [J.IsTwoSided]
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = J)
    (hJ2 : J * J = ⊥) (hdim : Module.finrank F A = 8)
    (hJdim : Module.finrank F (idealSubmoduleF (F := F) J) = 2)
    (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some i)) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) := by
  fin_cases i
  · exact triM2_of_section_cross_zero σ π hπσ J hker hJ2 hdim hJdim hsupport
  · exact triM2_of_section_cross_one σ π hπσ J hker hJ2 hdim hJdim hsupport

end
end Dim8TriMixed
end Zpd


namespace Zpd
namespace Dim8TriMixed

open Dim8BlocksFwd Dim8BlocksMain Dim8BlockInvariants

noncomputable section

variable {F : Type u} [Field F]

/-- A two-dimensional radical in one `none → some i` corner has square zero. -/
lemma ideal_mul_eq_bot_of_crossLeft_support
    {A : Type v} [Ring A] [Algebra F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (J : Ideal A) [J.IsTwoSided] (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) J =
      peirceSub (F := F) (blockIdems σ) J none (some i)) :
    J * J = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hxW : x ∈ peirceSub (F := F) (blockIdems σ) J none (some i) := by
    rw [← hsupport]
    exact hx
  have hyW : y ∈ peirceSub (F := F) (blockIdems σ) J none (some i) := by
    rw [← hsupport]
    exact hy
  exact peirceSub_mul_eq_zero (F := F) (blockIdems σ) (blockIdems_mul σ) hxW hyW (by
    intro h
    cases h)

/-- The quotient and total-dimension formulas give `dim J = 2` in the
`BlockQuot F 2` stratum. -/
lemma finrank_radical_two_of_section
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8) :
    Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 2 := by
  let J : Ideal A := Ring.jacobson A
  have hπsurj : Function.Surjective π := fun b => ⟨σ b, hπσ b⟩
  have hS : Nonempty ((A ⧸ J) ≃ₐ[F] BlockQuot F 2) := by
    let e1 : (A ⧸ RingHom.ker (π : A →+* BlockQuot F 2)) ≃ₐ[F] BlockQuot F 2 :=
      Ideal.quotientKerAlgEquivOfSurjective (f := π) hπsurj
    let e2 : (A ⧸ J) ≃ₐ[F] (A ⧸ RingHom.ker (π : A →+* BlockQuot F 2)) :=
      Ideal.quotientEquivAlgOfEq F hker.symm
    exact ⟨e2.trans e1⟩
  have hsum := finrank_jacobson_eq_of_blockQuot (F := F) hdim hS
  have h := hsum
  norm_num at h
  exact h

/-- Fully packaged forward `Vᵢ` branch: the support hypothesis itself gives
both square-zero multiplication and the required radical model. -/
lemma triM2_of_jacobson_cross
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (σ : BlockQuot F 2 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 2)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 2) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8) (i : Fin 2)
    (hsupport : idealSubmoduleF (F := F) (Ring.jacobson A) =
      peirceSub (F := F) (blockIdems σ) (Ring.jacobson A) none (some i)) :
    Nonempty (A ≃ₐ[F] (Dim8BlockModels.TriM2 F × F)) := by
  have hJ2 := ideal_mul_eq_bot_of_crossLeft_support σ (Ring.jacobson A) i hsupport
  have hJdim := finrank_radical_two_of_section σ π hπσ hker hdim
  exact triM2_of_section_cross σ π hπσ (Ring.jacobson A) hker hJ2 hdim hJdim i hsupport

end
end Dim8TriMixed
end Zpd
