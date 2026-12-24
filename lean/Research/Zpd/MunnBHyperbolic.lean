import Research.Zpd.MunnBCore

open Research.Zpd

/-!
# The hyperbolic lemma `lem:hyperbolic` (Block B)

For a unital associative `F`-algebra `B` and `r ≥ 2`, the bilinear map
`q_r(x,y) = ∑_{i<r} x_i y_i` on `B^r` satisfies `ker q̃_r = Z₂(q_r)`,
equivalently `IsZPDBilin (qBilin r)`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section Hyperbolic

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]

/-- The standard coordinate vector with value `a` in coordinate `s`. -/
def coordSingle {r : ℕ} (s : Fin r) : B →ₗ[F] (Fin r → B) where
  toFun a := fun i => if i = s then a else 0
  map_add' a b := by
    funext i
    by_cases hi : i = s <;>
      simp only [Pi.add_apply, hi, ite_true, ite_false, add_zero, zero_add]
  map_smul' c a := by
    funext i
    by_cases hi : i = s <;>
      simp only [Pi.smul_apply, hi, ite_true, ite_false, smul_zero, RingHom.id_apply]

/-- `coordSingle (F := F) s a` evaluates to `a` at `s`. -/
@[simp]
lemma coordSingle_apply_same {r : ℕ} (s : Fin r) (a : B) :
    coordSingle (F := F) s a s = a := by
  simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, ite_true]

/-- `coordSingle (F := F) s a` evaluates to zero at a different coordinate. -/
@[simp]
lemma coordSingle_apply_ne {r : ℕ} {s i : Fin r} (hi : i ≠ s) (a : B) :
    coordSingle (F := F) s a i = 0 := by
  simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, hi, ite_false]

/-- The hyperbolic bilinear map `q_r(x,y) = ∑_i x_i y_i`. -/
def qBilin (r : ℕ) : (Fin r → B) →ₗ[F] (Fin r → B) →ₗ[F] B :=
  LinearMap.mk₂ F (fun x y => ∑ i : Fin r, x i * y i)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum])

/-- Evaluation of `q_r` on two vectors. -/
@[simp]
lemma qBilin_apply (r : ℕ) (x y : Fin r → B) :
    qBilin (F := F) r x y = ∑ i : Fin r, x i * y i := rfl

/-- `q_r` vanishes on cross-coordinate pure tensors. -/
lemma qBilin_coordSingle_ne {r : ℕ} {s t : Fin r} (hst : s ≠ t) (a b : B) :
    qBilin (F := F) r (coordSingle (F := F) s a) (coordSingle (F := F) t b) = 0 := by
  simp only [qBilin_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases his : i = s
  · have hst' : ¬ s = t := hst
    simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, his, hst', ite_true,
      ite_false, mul_zero]
  · simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, his, ite_false,
      zero_mul]

/-- `q_r` evaluates to `a * b` on equal-coordinate pure tensors. -/
lemma qBilin_coordSingle_same {r : ℕ} (s : Fin r) (a b : B) :
    qBilin (F := F) r (coordSingle (F := F) s a) (coordSingle (F := F) s b) = a * b := by
  simp only [qBilin_apply]
  rw [Finset.sum_eq_single s]
  · simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
  · intro i _ his
    simp only [coordSingle, LinearMap.coe_mk, AddHom.coe_mk, his, ite_false,
      zero_mul]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Decomposition of a coordinate vector into standard coordinate vectors. -/
lemma sum_coordSingle {r : ℕ} (x : Fin r → B) :
    ∑ s : Fin r, coordSingle (F := F) s (x s) = x := by
  funext i
  simp only [Finset.sum_apply, coordSingle, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp only [eq_self_iff_true, ite_true]
  · intro s _ hsi
    rw [ite_eq_right (show ¬ i = s from fun h => hsi h.symm)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The hyperbolic lemma `lem:hyperbolic`: for `r ≥ 2`,
`IsZPDBilin (qBilin r)`. -/
theorem isZPDBilin_qBilin {r : ℕ} (hr : 2 ≤ r) :
    IsZPDBilin (qBilin (F := F) (B := B) r) := by
  -- Two distinct standard indices in `Fin r`.
  let s0 : Fin r := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩
  let s1 : Fin r := ⟨1, Nat.lt_of_succ_le hr⟩
  have hs01 : s0 ≠ s1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  -- Introduce the component forms beta_s(a,b) = psi(a e_s, b e_s).
  intro ψ hψ
  let β : Fin r → B →ₗ[F] B →ₗ[F] F :=
    fun s => bilinComp ψ (coordSingle (F := F) s) (coordSingle (F := F) s)
  have hβ : ∀ s a b, β s a b = ψ (coordSingle (F := F) s a) (coordSingle (F := F) s b) := by
    intro s a b
    rfl
  -- Identity (3.1): if `a*b + c*d = 0`, then `β_s(a,b) + β_t(c,d) = 0`.
  have hsumzero : ∀ {s t : Fin r}, s ≠ t → ∀ a b c d : B,
      a * b + c * d = 0 → β s a b + β t c d = 0 := by
    intro s t hst a b c d habcd
    -- Cross terms vanish by the zero-product hypothesis.
    have hcross1 : ψ (coordSingle (F := F) s a) (coordSingle (F := F) t d) = 0 := by
      apply hψ
      exact qBilin_coordSingle_ne hst a d
    have hcross2 : ψ (coordSingle (F := F) t c) (coordSingle (F := F) s b) = 0 := by
      apply hψ
      exact qBilin_coordSingle_ne (Ne.symm hst) c b
    have hq0 : qBilin (F := F) r
        (coordSingle (F := F) s a + coordSingle (F := F) t c)
        (coordSingle (F := F) s b + coordSingle (F := F) t d) = 0 := by
      simp only [map_add, LinearMap.add_apply, qBilin_coordSingle_same,
        qBilin_coordSingle_ne hst, qBilin_coordSingle_ne (Ne.symm hst),
        add_zero, zero_add, habcd]
    have hψ0 : ψ (coordSingle (F := F) s a + coordSingle (F := F) t c)
        (coordSingle (F := F) s b + coordSingle (F := F) t d) = 0 := hψ _ _ hq0
    simp only [map_add, LinearMap.add_apply, hβ, hcross1, hcross2,
      add_zero, zero_add] at hψ0
    exact hψ0
  -- Diagonal block comparison: `β_t(u,v) = β_s(u,v)` for `s ≠ t`.
  have hβ_eq : ∀ {s t : Fin r}, s ≠ t → ∀ u v : B, β s u v = β t u v := by
    intro s t hst u v
    have h1 : β s u (-v) + β t u v = 0 := by
      apply hsumzero hst
      rw [mul_neg, neg_add_cancel]
    have h2 : β s u (-v) = -β s u v := by
      have hneg := (β s u).map_neg v
      exact hneg
    rw [h2] at h1
    exact neg_add_eq_zero.mp h1
  -- All diagonal blocks equal the block at `s0`.
  have hβ_s0 : ∀ s : Fin r, ∀ u v : B, β s u v = β s0 u v := by
    intro s u v
    by_cases hs : s = s0
    · subst hs
      rfl
    · exact hβ_eq hs u v
  -- `β_{s0}(a,b) = β_t(a*b, 1)` for any `t ≠ s0`.
  have hβ_unit : ∀ {s t : Fin r}, s ≠ t → ∀ a b : B,
      β s a b = β t (a * b) 1 := by
    intro s t hst a b
    have hzero_add : a * b + (a * b) * (-1) = 0 := by
      rw [mul_neg, mul_one, add_neg_cancel]
    have h1 : β s a b + β t (a * b) (-1) = 0 := hsumzero hst a b (a*b) (-1) hzero_add
    have h2 : β t (a * b) (-1) = -β t (a * b) 1 := (β t (a*b)).map_neg 1
    rw [h2] at h1
    exact add_neg_eq_zero.mp h1
  -- The factorisation functional `τ(z) = β_{s0}(z,1)`.
  let τ : B →ₗ[F] F :=
    { toFun := fun z => β s0 z 1
      map_add' := by
        intro z w
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hβ_tau : ∀ a b : B, β s0 a b = τ (a * b) := by
    intro a b
    have h1 := hβ_unit (s := s0) (t := s1) hs01 a b
    have h2 := hβ_s0 s1 (a * b) 1
    change β s0 a b = β s0 (a * b) 1
    rw [h1, h2]
  refine ⟨τ, ?_⟩
  intro x y
  -- Expand `ψ(x,y)` over the standard coordinate decomposition.
  have h1 : ψ x y =
      ∑ s : Fin r, ∑ t : Fin r,
        ψ (coordSingle (F := F) s (x s)) (coordSingle (F := F) t (y t)) := by
    conv_lhs => rw [← sum_coordSingle (F := F) x, ← sum_coordSingle (F := F) y]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  have hdecomp : ψ x y = ∑ s : Fin r, β s (x s) (y s) := by
    rw [h1]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single s]
    · exact (hβ s (x s) (y s)).symm
    · intro t _ hts
      have hst : s ≠ t := Ne.symm hts
      apply hψ
      exact qBilin_coordSingle_ne hst (x s) (y t)
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [hdecomp]
  have hsum : ∑ s : Fin r, β s (x s) (y s) =
      ∑ s : Fin r, τ (x s * y s) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [hβ_s0 s (x s) (y s), hβ_tau]
  rw [hsum]
  rw [← map_sum τ]
  simp only [qBilin_apply]

/-- Kernel form of `lem:hyperbolic`: `ker q̃_r = Z₂(q_r)` for `r ≥ 2`. -/
theorem ker_qBilin_eq_Z2B {r : ℕ} (hr : 2 ≤ r) :
    LinearMap.ker (tensorB (qBilin (F := F) (B := B) r)) =
      Z2B (qBilin (F := F) (B := B) r) :=
  (isZPDBilin_iff_ker_eq _).mp (isZPDBilin_qBilin hr)

end Hyperbolic

end MunnB
end Zpd
