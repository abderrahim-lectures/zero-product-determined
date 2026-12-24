import Research.Zpd.MinimalNonunitalItem10
import Research.Zpd.MinimalNonunitalMatrixSpace

open scoped TensorProduct
open LinearMap BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1000000

/-!
# Proof of the intrinsic tensor form of Rubei's upper bound

This file proves `Zpd.PaperMinimalNonunital.Item10.RubeiTensorBound K`
unconditionally, by transporting finite-dimensional tensor products
`V ⊗[K] W` to rectangular matrices via bases and applying
`ZpdMinimalRubei.rubei_affine_rank_upper`.

It also derives the unconditional form of `lem:peirce-defect` (the bound
`5 ≤ dim (range τ)` without the `hRubei` hypothesis).
-/

namespace Zpd.PaperMinimalNonunital.Item10.RubeiBridge

variable {K : Type*} [Field K]

/-! ## Rectangular outer products -/

/-- Rectangular outer product matrix `u vᵀ`, with `u` of height `m` and `v`
of width `n`. -/
def outerMatrixRect (K : Type*) [Field K] (m n : ℕ)
    (u : Fin m → K) (v : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => u i * v j

@[simp] lemma outerMatrixRect_apply (m n : ℕ) (u : Fin m → K) (v : Fin n → K)
    (i : Fin m) (j : Fin n) :
    outerMatrixRect K m n u v i j = u i * v j := rfl

lemma outerMatrixRect_add_left (m n : ℕ) (u₁ u₂ : Fin m → K) (v : Fin n → K) :
    outerMatrixRect K m n (u₁ + u₂) v =
      outerMatrixRect K m n u₁ v + outerMatrixRect K m n u₂ v := by
  ext i j
  simp only [outerMatrixRect_apply, Matrix.add_apply, Pi.add_apply, add_mul]

lemma outerMatrixRect_add_right (m n : ℕ) (u : Fin m → K) (v₁ v₂ : Fin n → K) :
    outerMatrixRect K m n u (v₁ + v₂) =
      outerMatrixRect K m n u v₁ + outerMatrixRect K m n u v₂ := by
  ext i j
  simp only [outerMatrixRect_apply, Matrix.add_apply, Pi.add_apply, mul_add]

lemma outerMatrixRect_smul_left (m n : ℕ) (c : K) (u : Fin m → K) (v : Fin n → K) :
    outerMatrixRect K m n (c • u) v = c • outerMatrixRect K m n u v := by
  ext i j
  simp only [outerMatrixRect_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma outerMatrixRect_smul_right (m n : ℕ) (c : K) (u : Fin m → K) (v : Fin n → K) :
    outerMatrixRect K m n u (c • v) = c • outerMatrixRect K m n u v := by
  ext i j
  simp only [outerMatrixRect_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_left_comm]

lemma outerMatrixRect_basisElem (m n : ℕ) (i : Fin m) (j : Fin n) :
    outerMatrixRect K m n (Pi.single i (1 : K)) (Pi.single j (1 : K)) =
      Matrix.single i j (1 : K) := by
  ext a b
  rw [outerMatrixRect_apply, Matrix.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : a = i
  · by_cases h2 : b = j
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩, mul_one]
    · have hnb : ¬ (i = a ∧ j = b) := by
        intro h
        exact h2 h.2.symm
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right hnb]
  · have hna : ¬ (i = a ∧ j = b) := by
      intro h
      exact h1 h.1.symm
    by_cases h2 : b = j
    · rw [ite_eq_right h1, zero_mul, ite_eq_right hna]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right hna]

/-- The linear map `(u, v) ↦ u vᵀ` from a tensor product of coordinate spaces
to rectangular matrices. -/
noncomputable def outerMapRect (K : Type*) [Field K] (m n : ℕ) :
    (Fin m → K) ⊗[K] (Fin n → K) →ₗ[K] Matrix (Fin m) (Fin n) K :=
  TensorProduct.lift <|
    LinearMap.mk₂ K (fun u v => outerMatrixRect K m n u v)
      (fun u₁ u₂ v => outerMatrixRect_add_left (K := K) m n u₁ u₂ v)
      (fun c u v => outerMatrixRect_smul_left (K := K) m n c u v)
      (fun u v₁ v₂ => outerMatrixRect_add_right (K := K) m n u v₁ v₂)
      (fun c u v => outerMatrixRect_smul_right (K := K) m n c u v)

@[simp] lemma outerMapRect_tmul (m n : ℕ) (u : Fin m → K) (v : Fin n → K) :
    outerMapRect K m n (u ⊗ₜ[K] v) = outerMatrixRect K m n u v := rfl

lemma outerMapRect_surjective (m n : ℕ) :
    Function.Surjective (outerMapRect K m n) := by
  intro M
  have hM : M = ∑ i : Fin m, ∑ j : Fin n,
      M i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  refine ⟨∑ i : Fin m, ∑ j : Fin n,
      M i j • ((Pi.single i (1 : K)) ⊗ₜ[K] (Pi.single j (1 : K))), ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, outerMapRect_tmul, outerMatrixRect_basisElem]
  exact hM.symm

lemma outerMapRect_injective (m n : ℕ) :
    Function.Injective (outerMapRect K m n) := by
  have hsurj := outerMapRect_surjective (K := K) m n
  have hrange : (outerMapRect K m n).range = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (outerMapRect K m n)
  rw [hrange] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Matrix (Fin m) (Fin n) K)) =
      m * n := by
    rw [(Submodule.topEquiv (R := K) (M := Matrix (Fin m) (Fin n) K)).finrank_eq]
    rw [Module.finrank_matrix]
    simp only [Fintype.card_fin, Module.finrank_self, mul_one]
  rw [htop, Module.finrank_tensorProduct, Module.finrank_pi, Module.finrank_pi] at hrn
  simp only [Fintype.card_fin] at hrn
  have hzero : Module.finrank K (outerMapRect K m n).ker = 0 := by
    have h1 : m * n + Module.finrank K (outerMapRect K m n).ker = m * n + 0 := by
      rw [Nat.add_zero]
      exact hrn
    exact Nat.add_left_cancel h1
  have hker : (outerMapRect K m n).ker = ⊥ :=
    (Submodule.finrank_eq_zero (R := K)).mp hzero
  exact LinearMap.ker_eq_bot.mp hker

/-- Linear equivalence between a tensor product of two coordinate spaces and
rectangular matrices. -/
noncomputable def outerEquivRect (K : Type*) [Field K] (m n : ℕ) :
    (Fin m → K) ⊗[K] (Fin n → K) ≃ₗ[K] Matrix (Fin m) (Fin n) K :=
  LinearEquiv.ofBijective (outerMapRect K m n)
    ⟨outerMapRect_injective (K := K) m n, outerMapRect_surjective (K := K) m n⟩

lemma outerEquivRect_tmul (m n : ℕ) (u : Fin m → K) (v : Fin n → K) :
    outerEquivRect K m n (u ⊗ₜ[K] v) = outerMatrixRect K m n u v := rfl

/-! ## Transport of tensor products to matrices along bases -/

/-- Using bases of `V` and `W`, identify `V ⊗[K] W` with rectangular matrices. -/
noncomputable def tensorToMatrixRect {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {m n : ℕ}
    (bV : Module.Basis (Fin m) K V) (bW : Module.Basis (Fin n) K W) :
    V ⊗[K] W ≃ₗ[K] Matrix (Fin m) (Fin n) K :=
  (TensorProduct.congr bV.equivFun bW.equivFun).trans (outerEquivRect K m n)

lemma tensorToMatrixRect_tmul {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {m n : ℕ}
    (bV : Module.Basis (Fin m) K V) (bW : Module.Basis (Fin n) K W)
    (v : V) (w : W) :
    tensorToMatrixRect bV bW (v ⊗ₜ[K] w) =
      outerMatrixRect K m n (bV.equivFun v) (bW.equivFun w) := by
  simp only [tensorToMatrixRect, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    outerEquivRect_tmul]

/-! ## Matrix rank decomposition for rectangular matrices -/

/-- Any rectangular matrix is a sum of `T.rank` rectangular outer products. -/
lemma matrix_eq_sum_outerRect_of_rank {m n : ℕ} (T : Matrix (Fin m) (Fin n) K) :
    ∃ (u : Fin T.rank → Fin m → K) (v : Fin T.rank → Fin n → K),
      T = ∑ i : Fin T.rank, outerMatrixRect K m n (u i) (v i) := by
  classical
  let R : Submodule K (Fin n → K) := Submodule.span K (Set.range T.row)
  have hfin : Module.finrank K R = T.rank := Matrix.finrank_span_range_row T
  let b : Module.Basis (Fin T.rank) K R := Module.finBasisOfFinrankEq K R hfin
  let u : Fin T.rank → Fin m → K :=
    fun i p => b.repr ⟨T.row p, Submodule.subset_span ⟨p, rfl⟩⟩ i
  let v : Fin T.rank → Fin n → K := fun i => (b i : Fin n → K)
  refine ⟨u, v, ?_⟩
  ext p q
  rw [Matrix.sum_apply]
  simp only [outerMatrixRect_apply]
  have h := congrFun (congrArg Subtype.val
    (b.sum_repr ⟨T.row p, Submodule.subset_span ⟨p, rfl⟩⟩)) q
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_subtype, Matrix.row_apply] at h
  exact h.symm

/-- Any rectangular matrix of rank at most `r` is a sum of at most `r`
rectangular outer products. -/
lemma matrix_eq_sum_outerRect_of_rank_le {m n : ℕ} {T : Matrix (Fin m) (Fin n) K}
    {r : ℕ} (hT : T.rank ≤ r) :
    ∃ (s : ℕ) (_ : s ≤ r) (u : Fin s → Fin m → K) (v : Fin s → Fin n → K),
      T = ∑ i : Fin s, outerMatrixRect K m n (u i) (v i) := by
  obtain ⟨u, v, h⟩ := matrix_eq_sum_outerRect_of_rank (K := K) T
  exact ⟨T.rank, hT, u, v, h⟩

/-- If the matrix of a tensor along bases has rank at most `r`, then the tensor
is a sum of at most `r` simple tensors. -/
lemma tensorRankLe_of_matrix_rank_le {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {m n : ℕ}
    (bV : Module.Basis (Fin m) K V) (bW : Module.Basis (Fin n) K W)
    {t : V ⊗[K] W} {r : ℕ}
    (h : (tensorToMatrixRect bV bW t).rank ≤ r) :
    TensorRankLe (K := K) r t := by
  obtain ⟨s, hs, u, v, hsum⟩ :=
    matrix_eq_sum_outerRect_of_rank_le (K := K) (T := tensorToMatrixRect bV bW t) h
  refine ⟨s, hs, fun i => bV.equivFun.symm (u i),
    fun i => bW.equivFun.symm (v i), ?_⟩
  apply (tensorToMatrixRect bV bW).injective
  rw [map_sum, hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorToMatrixRect_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Zpd.PaperMinimalNonunital.Item10.RubeiBridge

namespace Zpd.PaperMinimalNonunital.Item10

open Zpd.PaperMinimalNonunital.Item10.RubeiBridge

/-! ## Main theorem: the intrinsic tensor bound -/

universe u

/-- The upper-bound half of Rubei's affine rank theorem (`thm:rubei`), stated
intrinsically for tensor rank in `V ⊗ W`, proved unconditionally by
transporting to rectangular matrices. -/
theorem rubeiTensorBound_proved (K : Type u) [Field K] :
    RubeiTensorBound.{u} K := by
  classical
  intro V W _ _ _ _ _ _ s S hne hrank
  let m : ℕ := Module.finrank K V
  let n : ℕ := Module.finrank K W
  let bV : Module.Basis (Fin m) K V := Module.finBasis K V
  let bW : Module.Basis (Fin n) K W := Module.finBasis K W
  let e : V ⊗[K] W ≃ₗ[K] Matrix (Fin m) (Fin n) K := tensorToMatrixRect bV bW
  obtain ⟨x0, hx0⟩ := hne
  have hrank0 : TensorRankLe (K := K) (e x0).rank x0 := by
    apply tensorRankLe_of_matrix_rank_le bV bW
    exact le_rfl
  have hs_le_rank : s ≤ (e x0).rank := by
    apply le_of_not_gt
    intro hlt
    exact hrank x0 hx0 (e x0).rank hlt hrank0
  have hs_m : s ≤ m := le_trans hs_le_rank (Matrix.rank_le_height (e x0))
  have hs_n : s ≤ n := le_trans hs_le_rank (Matrix.rank_le_width (e x0))
  have hs : s ≤ min m n := le_min hs_m hs_n
  let D : Submodule K (V ⊗[K] W) := S.direction
  let Smat : AffineSubspace K (Matrix (Fin m) (Fin n) K) :=
    AffineSubspace.mk' (e x0) (D.map e.toLinearMap)
  have hSmat_ne : (Smat : Set (Matrix (Fin m) (Fin n) K)).Nonempty :=
    ⟨e x0, AffineSubspace.self_mem_mk' (e x0) (D.map e.toLinearMap)⟩
  have hSmat_rank : ∀ M ∈ Smat, s ≤ M.rank := by
    intro M hM
    have hsub : M - e x0 ∈ D.map e.toLinearMap := by
      have h := (AffineSubspace.mem_mk' (p := e x0)
        (direction := D.map e.toLinearMap)).mp hM
      simpa only [vsub_eq_sub] using h
    obtain ⟨d, hdD, hd_eq⟩ := Submodule.mem_map.mp hsub
    have hmemS : x0 + d ∈ S := by
      have hv := AffineSubspace.vadd_mem_of_mem_direction hdD hx0
      have hv' : d + x0 ∈ S := by simpa only [vadd_eq_add] using hv
      rwa [add_comm] at hv'
    have hM_eq : M = e (x0 + d) := by
      have hsubeq : M - e x0 = e d := hd_eq.symm
      calc M = (M - e x0) + e x0 := (sub_add_cancel M (e x0)).symm
        _ = e d + e x0 := by rw [hsubeq]
        _ = e x0 + e d := add_comm _ _
        _ = e (x0 + d) := by rw [map_add]
    apply le_of_not_gt
    intro hlt
    have htr : TensorRankLe (K := K) M.rank (x0 + d) := by
      apply tensorRankLe_of_matrix_rank_le bV bW
      show (e (x0 + d)).rank ≤ M.rank
      rw [← hM_eq]
    exact hrank (x0 + d) hmemS M.rank hlt htr
  have hbound := ZpdMinimalRubei.rubei_affine_rank_upper (K := K)
    (m := m) (n := n) (s := s) hs Smat hSmat_ne hSmat_rank
  have hdir : Smat.direction = D.map e.toLinearMap :=
    AffineSubspace.direction_mk' (e x0) (D.map e.toLinearMap)
  have hfinD : Module.finrank K (D.map e.toLinearMap) = Module.finrank K D :=
    LinearEquiv.finrank_map_eq e D
  rw [hdir, hfinD] at hbound
  have hss : s * s ≤ m * n := Nat.mul_le_mul hs_m hs_n
  have hchoose_le : Nat.choose (s + 1) 2 ≤ m * n := by
    have hsq := ZpdMinimalRubei.sq_eq_choose s
    calc Nat.choose (s + 1) 2 ≤ s * s := by
          rw [hsq]
          exact Nat.le_add_left _ _
      _ ≤ m * n := hss
  exact Nat.add_le_of_le_sub hchoose_le hbound

/-- Unconditional form of the defect estimate in `lem:peirce-defect`. -/
theorem lem_peirce_defect_bound_unconditional {K A : Type u} [Field K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {e : A} (he : Zpd.PaperMinimalNonunital.Peirce.IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : Zpd.PaperMinimalNonunital.R2Form.IsR2Form B)
    (hnotfac : ¬ LinearMap.ker (peirceTau (K := K) e) ≤
      LinearMap.ker (peirceBeta (K := K) B e)) :
    5 ≤ Module.finrank K (LinearMap.range (peirceTau (K := K) e)) :=
  lem_peirce_defect_bound (K := K) (A := A) he hB (rubeiTensorBound_proved K) hnotfac

end Zpd.PaperMinimalNonunital.Item10

namespace Zpd.PaperMinimalNonunital

universe u

/-- Paper-facing alias for the unconditional intrinsic tensor form of Rubei's
upper bound. -/
theorem rubeiTensorBound_proved (K : Type u) [Field K] :
    Zpd.PaperMinimalNonunital.Item10.RubeiTensorBound.{u} K :=
  Zpd.PaperMinimalNonunital.Item10.rubeiTensorBound_proved K

end Zpd.PaperMinimalNonunital
