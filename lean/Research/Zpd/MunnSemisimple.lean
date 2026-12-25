import Research.Zpd.Foundation

open Research.Zpd

/-!
# Core Munn sandwich bilinear maps and finite-dimensional defect

This module provides the paper-facing generalized zero-product tensor space
`Z₂(μ)` for a bilinear map `μ : V →ₗ[F] V →ₗ[F] W` (where domain and codomain
may differ), the linearization `linOf μ : V ⊗[F] V →ₗ[F] W`, the finite
dimensional defect, and the Munn multiplication bilinear map on matrices.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnPaper

universe u v w

/-- The set of pure zero-product tensors for a bilinear map `μ : V →ₗ V →ₗ W`. -/
def zeroProductSetOf {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Set (V ⊗[F] V) :=
  {t | ∃ x y : V, μ x y = 0 ∧ t = x ⊗ₜ[F] y}

/-- The zero-product tensor span `Z₂(μ)` for a bilinear map with possibly
different domain and codomain. -/
noncomputable def Z2Of {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Submodule F (V ⊗[F] V) :=
  Submodule.span F (zeroProductSetOf μ)

/-- Pure zero-product tensors belong to `Z₂(μ)`. -/
lemma tmul_mem_Z2Of {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {μ : V →ₗ[F] V →ₗ[F] W} {x y : V} (h : μ x y = 0) :
    x ⊗ₜ[F] y ∈ Z2Of μ :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The linearization `V ⊗ V →ₗ W` of the bilinear map `μ`. -/
noncomputable def linOf {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : V ⊗[F] V →ₗ[F] W :=
  TensorProduct.lift μ

/-- The linearization sends a pure tensor to the value of the bilinear map. -/
@[simp]
lemma linOf_tmul {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) (x y : V) :
    linOf μ (x ⊗ₜ[F] y) = μ x y := rfl

/-- `Z₂(μ)` is contained in the kernel of the linearization of `μ`. -/
lemma Z2Of_le_ker_linOf {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : Z2Of μ ≤ LinearMap.ker (linOf μ) := by
  rw [Z2Of, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  change linOf μ (x ⊗ₜ[F] y) = 0
  rw [linOf_tmul, hxy]

/-- The defect of a bilinear map on finite-dimensional spaces:
`dim ker μ̃ - dim Z₂(μ)`. -/
noncomputable def defectOf {F : Type u} [Field F] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (μ : V →ₗ[F] V →ₗ[F] W) : ℕ :=
  Module.finrank F (LinearMap.ker (linOf μ)) - Module.finrank F (Z2Of μ)

/-- Zero-product balancedness for an arbitrary bilinear multiplication `μ`. -/
def IsZPB {F : Type u} [Field F] {A : Type v}
    [AddCommGroup A] [Module F A]
    (μ : A →ₗ[F] A →ₗ[F] A) : Prop :=
  ∀ a b c : A, μ a b ⊗ₜ[F] c - a ⊗ₜ[F] μ b c ∈ Z2Of μ

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section Sandwich

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]

/-- The sandwich bilinear form `F_P(x,y)=∑_{j,k} x_j P_{jk} y_k` on row
vectors of length `n` over the unital associative `F`-algebra `B`. -/
noncomputable def sandwich {n : ℕ} (P : Matrix (Fin n) (Fin n) B) :
    (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] B :=
  LinearMap.mk₂ F
    (fun x y => ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k)
    (by
      intro x1 x2 y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc])
    (by
      intro x y1 y2
      simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add])
    (by
      intro c x y
      simp only [Pi.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.mul_smul_comm])

/-- The value of the sandwich bilinear form. -/
@[simp]
lemma sandwich_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) B)
    (x y : Fin n → B) :
    sandwich (F := F) P x y = ∑ j : Fin n, ∑ k : Fin n, x j * P j k * y k := rfl

/-- The Munn algebra multiplication bilinear map `X ↦ Y ↦ X P Y` on
`n × n` matrices over `B`. -/
noncomputable def munnBilin {n : ℕ} (P : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B :=
  LinearMap.mk₂ F
    (fun X Y => X * P * Y)
    (by
      intro X1 X2 Y
      rw [add_mul, add_mul])
    (by
      intro c X Y
      rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc])
    (by
      intro X Y1 Y2
      rw [mul_add])
    (by
      intro c X Y
      rw [Algebra.mul_smul_comm])

/-- The value of the Munn multiplication bilinear map. -/
@[simp]
lemma munnBilin_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) B)
    (X Y : Matrix (Fin n) (Fin n) B) :
    munnBilin (F := F) P X Y = X * P * Y := rfl

end Sandwich

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneFactor

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]

/-- The `F`-linear map on column vectors given by left multiplication by a
matrix over the division `F`-algebra `D`.  It is `F`-linear because `F` is
central in `D`. -/
noncomputable def mulVecLinF {m n : ℕ} (M : Matrix (Fin m) (Fin n) D) :
    (Fin n → D) →ₗ[F] (Fin m → D) where
  toFun v i := ∑ j : Fin n, M i j * v j
  map_add' := by
    intro v w
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    ext i
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.mul_smul_comm]
    rfl

/-- The `F`-linear embedding `d ↦ u * d` of `D` into column vectors. -/
noncomputable def rightMulVecLin {m : ℕ} (u : Fin m → D) :
    D →ₗ[F] (Fin m → D) where
  toFun d i := u i * d
  map_add' := by
    intro d₁ d₂
    ext i
    simp only [Pi.add_apply, mul_add]
  map_smul' := by
    intro c d
    ext i
    simp only [Pi.smul_apply, Algebra.smul_def]
    rw [Algebra.left_comm]
    rfl

/-- If `D` is a division `F`-algebra of finite `F`-dimension, its `F`-dimension
is positive. -/
lemma finrank_pos_of_division [FiniteDimensional F D] :
    0 < Module.finrank F D :=
  Module.finrank_pos (R := F) (M := D)

/-- A matrix over a division `F`-algebra whose `F`-linear column-map range has
`F`-dimension `dim_F D` has `D`-rank one, and therefore factors as a column
vector times a row vector. -/
lemma exists_col_row_of_finrank_range_eq [FiniteDimensional F D] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) D)
    (h : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F D) :
    ∃ u : Fin m → D, ∃ v : Fin n → D,
      (∃ i, u i ≠ 0) ∧ (∃ j, v j ≠ 0) ∧
      (∀ i j, M i j = u i * v j) := by
  classical
  have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
  -- Pick a nonzero column of `M`.
  have hcol_exists : ∃ j0 : Fin n, (fun i : Fin m => M i j0) ≠ 0 := by
    by_contra hnone
    have hcolzero : ∀ j : Fin n, ∀ i : Fin m, M i j = 0 := by
      intro j i
      by_contra hij
      exact hnone ⟨j, fun hcol => hij (congrFun hcol i)⟩
    have hzero : mulVecLinF (F := F) M = 0 := by
      apply LinearMap.ext
      intro v
      funext i
      change (∑ j : Fin n, M i j * v j) = 0
      apply Finset.sum_eq_zero
      intro j _
      rw [hcolzero j i]
      simp only [zero_mul]
    have hrange : LinearMap.range (mulVecLinF (F := F) M) = ⊥ := by
      rw [hzero, LinearMap.range_zero]
    have hfin : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) = 0 := by
      rw [hrange]
      exact finrank_bot F (Fin m → D)
    rw [hfin] at h
    exact (Nat.ne_of_gt hdpos) h.symm
  obtain ⟨j0, hj0⟩ := hcol_exists
  -- The chosen nonzero column, used as the column factor.
  let u : Fin m → D := fun i => M i j0
  have hu_ne : u ≠ 0 := hj0
  have hu_exists : ∃ i0 : Fin m, u i0 ≠ 0 := by
    by_contra hnone
    apply hu_ne
    ext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  -- The map `d ↦ u * d` is injective.
  have hu_inj : Function.Injective (rightMulVecLin (F := F) u) := by
    intro d₁ d₂ hd
    obtain ⟨i0, hi0⟩ := hu_exists
    have hval := congrFun hd i0
    simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk] at hval
    exact mul_left_cancel₀ hi0 hval
  -- Every column lies in the range of `mulVecLinF M`, hence in the span of `u`.
  have hspan_le : LinearMap.range (rightMulVecLin (F := F) u) ≤
      LinearMap.range (mulVecLinF (F := F) M) := by
    rintro _ ⟨d, rfl⟩
    refine ⟨fun j => if j = j0 then d else 0, ?_⟩
    ext i
    simp only [mulVecLinF, rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j0]
    · simp only [ite_true, u]
    · intro j _ hj
      simp only [hj, ite_false, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j0)).elim
  have hspan_fin : Module.finrank F (LinearMap.range (rightMulVecLin (F := F) u)) =
      Module.finrank F D := by
    rw [LinearMap.finrank_range_of_inj hu_inj]
  have hspan_eq : LinearMap.range (rightMulVecLin (F := F) u) =
      LinearMap.range (mulVecLinF (F := F) M) := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    exact hspan_fin.trans h.symm
  -- Express each column as `u * v j`.
  have hcol_factor : ∀ j : Fin n, ∃ c : D, (fun i => u i * c) = fun i => M i j := by
    intro j
    have hmem : (fun i : Fin m => M i j) ∈
        LinearMap.range (mulVecLinF (F := F) M) := by
      refine ⟨fun j' => if j' = j then (1 : D) else 0, ?_⟩
      ext i
      simp only [mulVecLinF, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one]
      · intro j' _ hj'
        simp only [hj', ite_false, mul_zero]
      · intro hj'
        exact (hj' (Finset.mem_univ j)).elim
    rw [← hspan_eq] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    simpa only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk] using hc
  choose v hv using hcol_factor
  have hv_nonzero : ∃ j, v j ≠ 0 := by
    obtain ⟨i0, hi0⟩ := hu_exists
    refine ⟨j0, ?_⟩
    intro hv0
    have h := congrFun (hv j0) i0
    rw [hv0, mul_zero] at h
    exact hi0 (by change M i0 j0 = 0; exact h.symm)
  refine ⟨u, v, hu_exists, hv_nonzero, ?_⟩
  · intro i j
    exact (congrFun (hv j) i).symm

end RankOneFactor

end MunnPaper
end Zpd

/-!
# Tensor subspaces of a vector space over a field

We record the dimension of `U ⊗ V` and `V ⊗ W` inside `V ⊗ V`, and the
exactness fact that their intersection is `U ⊗ W`.  These are used to compute
the zero-product tensor space of a rank-one sandwich map.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnPaper

universe u v

section TensorSubmodule

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

/-- The image in `V ⊗ V` of `U ⊗ V` under the inclusion on the first factor. -/
noncomputable def tensorLeft (U : Submodule F V) : Submodule F (V ⊗[F] V) :=
  LinearMap.range (TensorProduct.map U.subtype (LinearMap.id : V →ₗ[F] V))

/-- The image in `V ⊗ V` of `V ⊗ W` under the inclusion on the second factor. -/
noncomputable def tensorRight (W : Submodule F V) : Submodule F (V ⊗[F] V) :=
  LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[F] V) W.subtype)

/-- The image in `V ⊗ V` of `U ⊗ W` under both inclusions. -/
noncomputable def tensorBoth (U W : Submodule F V) : Submodule F (V ⊗[F] V) :=
  LinearMap.range (TensorProduct.map U.subtype W.subtype)

/-- The `F`-dimension of `tensorLeft U` is `dim U * dim V`. -/
lemma finrank_tensorLeft [FiniteDimensional F V] (U : Submodule F V) :
    Module.finrank F (tensorLeft (F := F) U) =
      Module.finrank F U * Module.finrank F V := by
  have hinj : Function.Injective
      (TensorProduct.map (U.subtype) (LinearMap.id : V →ₗ[F] V)) := by
    exact TensorProduct.map_injective_of_flat_flat (U.subtype)
      (LinearMap.id : V →ₗ[F] V) U.injective_subtype (by intro x y h; exact h)
  rw [tensorLeft, LinearMap.finrank_range_of_inj hinj]
  rw [Module.finrank_tensorProduct]

/-- The `F`-dimension of `tensorRight W` is `dim V * dim W`. -/
lemma finrank_tensorRight [FiniteDimensional F V] (W : Submodule F V) :
    Module.finrank F (tensorRight (F := F) W) =
      Module.finrank F V * Module.finrank F W := by
  have hinj : Function.Injective
      (TensorProduct.map (LinearMap.id : V →ₗ[F] V) (W.subtype)) := by
    exact TensorProduct.map_injective_of_flat_flat
      (LinearMap.id : V →ₗ[F] V) (W.subtype) (by intro x y h; exact h)
      W.injective_subtype
  rw [tensorRight, LinearMap.finrank_range_of_inj hinj]
  rw [Module.finrank_tensorProduct]

/-- The `F`-dimension of `tensorBoth U W` is `dim U * dim W`. -/
lemma finrank_tensorBoth [FiniteDimensional F V] (U W : Submodule F V) :
    Module.finrank F (tensorBoth (F := F) U W) =
      Module.finrank F U * Module.finrank F W := by
  have hinj : Function.Injective
      (TensorProduct.map (U.subtype) (W.subtype)) := by
    exact TensorProduct.map_injective_of_flat_flat (U.subtype) (W.subtype)
      U.injective_subtype W.injective_subtype
  rw [tensorBoth, LinearMap.finrank_range_of_inj hinj]
  rw [Module.finrank_tensorProduct]

/-- `tensorBoth U W` is contained in both `tensorLeft U` and `tensorRight W`. -/
lemma tensorBoth_le_inf (U W : Submodule F V) :
    tensorBoth (F := F) U W ≤ tensorLeft U ⊓ tensorRight W := by
  intro t ht
  rcases ht with ⟨s, rfl⟩
  constructor
  · refine ⟨TensorProduct.map (LinearMap.id : U →ₗ[F] U) W.subtype s, ?_⟩
    have h := TensorProduct.map_map (U.subtype) (LinearMap.id : V →ₗ[F] V)
      (LinearMap.id : U →ₗ[F] U) W.subtype s
    simpa only [LinearMap.id_comp, LinearMap.comp_id] using h
  · refine ⟨TensorProduct.map U.subtype (LinearMap.id : W →ₗ[F] W) s, ?_⟩
    have h := TensorProduct.map_map (LinearMap.id : V →ₗ[F] V) W.subtype
      U.subtype (LinearMap.id : W →ₗ[F] W) s
    simpa only [LinearMap.id_comp, LinearMap.comp_id] using h

/-- Intersection of the two tensor subspaces equals `tensorBoth U W`. -/
lemma inf_tensorLeft_tensorRight [FiniteDimensional F V] (U W : Submodule F V) :
    tensorLeft (F := F) U ⊓ tensorRight W = tensorBoth (F := F) U W := by
  apply le_antisymm
  · intro t ht
    have htL : t ∈ tensorLeft (F := F) U := ht.1
    have htR : t ∈ tensorRight (F := F) W := ht.2
    rcases htL with ⟨s, rfl⟩
    -- Rewrite membership in the right tensor subspace as vanishing of `id ⊗ mkQ`.
    have hkerR : (TensorProduct.map U.subtype (LinearMap.id : V →ₗ[F] V) s) ∈
        LinearMap.ker (LinearMap.lTensor V W.mkQ) := by
      rw [lTensor_mkQ V W]
      exact htR
    -- Compute `(id ⊗ mkQ)` on `map U.subtype id s`.
    have hleft : TensorProduct.map (LinearMap.id : V →ₗ[F] V) W.mkQ
        (TensorProduct.map U.subtype (LinearMap.id : V →ₗ[F] V) s) =
        TensorProduct.map U.subtype W.mkQ s := by
      have h := TensorProduct.map_map (LinearMap.id : V →ₗ[F] V) W.mkQ
        U.subtype (LinearMap.id : V →ₗ[F] V) s
      simpa only [LinearMap.id_comp, LinearMap.comp_id] using h
    have hright : TensorProduct.map U.subtype
        (LinearMap.id : (V ⧸ W) →ₗ[F] (V ⧸ W))
        (TensorProduct.map (LinearMap.id : U →ₗ[F] U) W.mkQ s) =
        TensorProduct.map U.subtype W.mkQ s := by
      have h := TensorProduct.map_map U.subtype
        (LinearMap.id : (V ⧸ W) →ₗ[F] (V ⧸ W))
        (LinearMap.id : U →ₗ[F] U) W.mkQ s
      simpa only [LinearMap.id_comp, LinearMap.comp_id] using h
    have hzero : TensorProduct.map (LinearMap.id : V →ₗ[F] V) W.mkQ
        (TensorProduct.map U.subtype (LinearMap.id : V →ₗ[F] V) s) = 0 :=
      LinearMap.mem_ker.mp hkerR
    rw [hleft] at hzero
    have hinj : Function.Injective
        (TensorProduct.map U.subtype
          (LinearMap.id : (V ⧸ W) →ₗ[F] (V ⧸ W))) := by
      exact TensorProduct.map_injective_of_flat_flat U.subtype
        (LinearMap.id : (V ⧸ W) →ₗ[F] (V ⧸ W))
        U.injective_subtype (by intro x y h; exact h)
    have hs0 : TensorProduct.map (LinearMap.id : U →ₗ[F] U) W.mkQ s = 0 := by
      apply hinj
      rw [hright, hzero, map_zero]
    have hs_ker : s ∈ LinearMap.ker (LinearMap.lTensor U W.mkQ) := by
      rw [LinearMap.lTensor_def]
      exact hs0
    rw [lTensor_mkQ U W] at hs_ker
    rcases hs_ker with ⟨s', rfl⟩
    refine ⟨s', ?_⟩
    have h := TensorProduct.map_map U.subtype (LinearMap.id : V →ₗ[F] V)
      (LinearMap.id : U →ₗ[F] U) W.subtype s'
    simpa only [LinearMap.lTensor_def, LinearMap.id_comp, LinearMap.comp_id]
      using h.symm
  · exact tensorBoth_le_inf U W

end TensorSubmodule

end MunnPaper
end Zpd

/-!
# Rank-one block defect over a division algebra

We prove Lemma `lem:rank-one-block` of the paper: for a finite-dimensional
division `F`-algebra `D`, `B = M_k(D)`, and `P ∈ M_n(B)` whose block matrix
`\widehat P` has `D`-rank one, the reduced defect is
`k^2 d (d-1)`, where `d = dim_F D`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnPaper

universe u v

section BlockRankOne

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]

/-- The block matrix of a matrix over `B = M_k(D)`, indexed by `Fin n × Fin k`. -/
def blockMatrix {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) D :=
  fun i j => P i.1 j.1 i.2 j.2

/-- The block expansion indexed by `Fin (n * k)`, obtained by reindexing
`blockMatrix` along the standard equivalence `Fin n × Fin k ≃ Fin (n*k)`. -/
def blockMatrixFin {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    Matrix (Fin (n * k)) (Fin (n * k)) D :=
  Matrix.reindex (finProdFinEquiv) (finProdFinEquiv) (blockMatrix P)

section FactorMaps

variable {n k : ℕ}

/-- Left factor map `x ↦ (a ↦ ∑_{j,c} x_j(a,c) u(j,c))` associated with a
rank-one block factorization. -/
noncomputable def factorLeft (u : Fin n × Fin k → D) :
    (Fin n → Matrix (Fin k) (Fin k) D) →ₗ[F] (Fin k → D) where
  toFun x a := ∑ j : Fin n, ∑ c : Fin k, x j a c * u (j, c)
  map_add' := by
    intro x y
    funext a
    simp only [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext a
    simp only [Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    rw [Algebra.smul_mul_assoc]
    rfl

/-- Right factor map `y ↦ (b ↦ ∑_{l,e} v(l,e) y_l(e,b))` associated with a
rank-one block factorization. -/
noncomputable def factorRight (v : Fin n × Fin k → D) :
    (Fin n → Matrix (Fin k) (Fin k) D) →ₗ[F] (Fin k → D) where
  toFun y b := ∑ l : Fin n, ∑ e : Fin k, v (l, e) * y l e b
  map_add' := by
    intro x y
    funext b
    simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c y
    funext b
    simp only [Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro e _
    rw [Algebra.mul_smul_comm]
    rfl

end FactorMaps

end BlockRankOne

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneBlockProof

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]

/-- Factorization of the sandwich form when the block matrix factors as
`u (j,c) * v (l,e)`: the value is the outer product of the left and right
factor vectors. -/
lemma sandwich_eq_vecMulVec_of_factor {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k),
      P j l c e = u (j, c) * v (l, e))
    (x y : Fin n → Matrix (Fin k) (Fin k) D) :
    sandwich (F := F) P x y =
      Matrix.vecMulVec (factorLeft (F := F) u x) (factorRight (F := F) v y) := by
  ext a b
  simp only [sandwich_apply, Matrix.vecMulVec_apply, factorLeft, factorRight,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  simp only [hfac, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

/-- The left factor map `factorLeft u` is surjective when `u` is nonzero. -/
lemma factorLeft_surjective {n k : ℕ} (u : Fin n × Fin k → D)
    (hu : ∃ p : Fin n × Fin k, u p ≠ 0) :
    Function.Surjective (factorLeft (F := F) (n := n) (k := k) u) := by
  obtain ⟨⟨j0, c0⟩, hup⟩ := hu
  intro z
  refine ⟨fun j a c => if j = j0 ∧ c = c0 then z a * (u (j0, c0))⁻¹ else 0, ?_⟩
  funext a
  simp only [factorLeft, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j0]
  · rw [Finset.sum_eq_single c0]
    · simp only [and_self, ite_true]
      rw [mul_assoc, inv_mul_cancel₀ hup, mul_one]
    · intro c _ hc
      simp only [hc, and_false, ite_false, zero_mul]
    · intro h
      exact (h (Finset.mem_univ c0)).elim
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro c _
    simp only [hj, false_and, ite_false, zero_mul]
  · intro h
    exact (h (Finset.mem_univ j0)).elim

/-- The right factor map `factorRight v` is surjective when `v` is nonzero. -/
lemma factorRight_surjective {n k : ℕ} (v : Fin n × Fin k → D)
    (hv : ∃ p : Fin n × Fin k, v p ≠ 0) :
    Function.Surjective (factorRight (F := F) (n := n) (k := k) v) := by
  obtain ⟨⟨l0, e0⟩, hvp⟩ := hv
  intro z
  refine ⟨fun l e b => if l = l0 ∧ e = e0 then (v (l0, e0))⁻¹ * z b else 0, ?_⟩
  funext b
  simp only [factorRight, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single l0]
  · rw [Finset.sum_eq_single e0]
    · simp only [and_self, ite_true]
      rw [← mul_assoc, mul_inv_cancel₀ hvp, one_mul]
    · intro e _ he
      simp only [he, and_false, ite_false, mul_zero]
    · intro h
      exact (h (Finset.mem_univ e0)).elim
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro e _
    simp only [hl, false_and, ite_false, mul_zero]
  · intro h
    exact (h (Finset.mem_univ l0)).elim

end RankOneBlockProof

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section MatrixVectorHelpers

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]

/-- An outer product `vecMulVec α β` over a division ring is zero only if one
of the two vectors is zero. -/
lemma vecMulVec_eq_zero_iff {k : ℕ} (α β : Fin k → D) :
    Matrix.vecMulVec α β = 0 ↔ α = 0 ∨ β = 0 := by
  constructor
  · intro h
    by_cases hα : α = 0
    · exact Or.inl hα
    · right
      have hex : ∃ a : Fin k, α a ≠ 0 := by
        by_contra hnone
        apply hα
        funext a
        by_contra ha
        exact hnone ⟨a, ha⟩
      obtain ⟨a, ha⟩ := hex
      funext b
      have hval := congrFun (congrFun h a) b
      simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at hval
      exact (mul_eq_zero.mp hval).resolve_left ha
  · rintro (rfl | rfl)
    · ext a b
      simp only [Matrix.vecMulVec_apply, Pi.zero_apply, Matrix.zero_apply, zero_mul]
    · ext a b
      simp only [Matrix.vecMulVec_apply, Pi.zero_apply, Matrix.zero_apply, mul_zero]

/-- Every matrix is a sum of rank-one outer products. -/
lemma matrix_eq_sum_vecMulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) D) :
    M = ∑ a : Fin k, Matrix.vecMulVec (Pi.single a (1 : D)) (fun b => M a b) := by
  ext a' b
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single a']
  · simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
  · intro a _ ha
    rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm ha), zero_mul]
  · intro h
    exact (h (Finset.mem_univ a')).elim

end MatrixVectorHelpers

section RankOneDimension

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- The `F`-dimension of the column-vector space `D^m`. -/
lemma finrank_fin_fun_D (m : ℕ) :
    Module.finrank F (Fin m → D) = m * Module.finrank F D := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_id]

/-- The `F`-dimension of `M_k(D)` is `k^2 * dim_F D`. -/
lemma finrank_matrix_D (k : ℕ) :
    Module.finrank F (Matrix (Fin k) (Fin k) D) =
      k * k * Module.finrank F D := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin]

/-- The `F`-dimension of `(M_k(D))^n` is `n * k^2 * dim_F D`. -/
lemma finrank_fin_fun_matrix_D (n k : ℕ) :
    Module.finrank F (Fin n → Matrix (Fin k) (Fin k) D) =
      n * (k * k * Module.finrank F D) := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_id, Module.finrank_matrix]
  simp only [Fintype.card_fin]

/-- For a surjective linear map between finite-dimensional spaces, the
kernel dimension is the difference of dimensions. -/
lemma finrank_ker_eq_sub_of_surjective {V E : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup E] [Module F E] [FiniteDimensional F V] [FiniteDimensional F E]
    (f : V →ₗ[F] E) (hf : Function.Surjective f) :
    Module.finrank F (LinearMap.ker f) = Module.finrank F V - Module.finrank F E := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have htop : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top_of_surjective f hf
  have hrange : Module.finrank F (LinearMap.range f) = Module.finrank F E := by
    rw [htop]
    exact finrank_top F E
  rw [hrange] at hrn
  have hcomm : Module.finrank F V =
      Module.finrank F (LinearMap.ker f) + Module.finrank F E := by
    rw [← hrn, add_comm]
  exact (Nat.sub_eq_of_eq_add hcomm).symm

end RankOneDimension

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneDefect

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {n k : ℕ}

/-- The sandwich form vanishes exactly when one of its two factor vectors
vanishes. -/
lemma sandwich_eq_zero_iff_factor
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    {x y : Fin n → Matrix (Fin k) (Fin k) D} :
    sandwich (F := F) P x y = 0 ↔
      factorLeft (F := F) u x = 0 ∨ factorRight (F := F) v y = 0 := by
  rw [sandwich_eq_vecMulVec_of_factor P u v hfac x y]
  exact vecMulVec_eq_zero_iff (factorLeft u x) (factorRight v y)

/-- The linearization of the sandwich form has full image `M_k(D)`. -/
lemma range_linOf_sandwich_eq_top
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (hu : ∃ p : Fin n × Fin k, u p ≠ 0)
    (hv : ∃ p : Fin n × Fin k, v p ≠ 0) :
    LinearMap.range (linOf (sandwich (F := F) P)) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro M
  rw [matrix_eq_sum_vecMulVec M]
  rw [← LinearMap.mem_range]
  apply Submodule.sum_mem
  intro a _
  obtain ⟨x, hx⟩ := factorLeft_surjective (F := F) u hu (Pi.single a (1 : D))
  obtain ⟨y, hy⟩ := factorRight_surjective (F := F) v hv (fun b => M a b)
  refine ⟨x ⊗ₜ[F] y, ?_⟩
  rw [linOf_tmul, sandwich_eq_vecMulVec_of_factor P u v hfac x y, hx, hy]

/-- The zero-product tensor space of a rank-one sandwich form is the sum of
the two tensor subspaces determined by the kernels of the two factor maps. -/
lemma Z2Of_sandwich_eq_sup_ker
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e)) :
    Z2Of (sandwich (F := F) P) =
      tensorLeft (F := F) (LinearMap.ker (factorLeft (F := F) u)) ⊔
        tensorRight (F := F) (LinearMap.ker (factorRight (F := F) v)) := by
  apply le_antisymm
  · rw [Z2Of, Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    rcases (sandwich_eq_zero_iff_factor P u v hfac).mp hxy with hx | hy
    · apply Submodule.mem_sup_left
      refine ⟨(⟨x, hx⟩ : LinearMap.ker (factorLeft (F := F) u)) ⊗ₜ[F] y, ?_⟩
      rfl
    · apply Submodule.mem_sup_right
      refine ⟨x ⊗ₜ[F] (⟨y, hy⟩ : LinearMap.ker (factorRight (F := F) v)), ?_⟩
      rfl
  · rw [sup_le_iff]
    constructor
    · rw [tensorLeft, TensorProduct.range_map_eq_span_tmul]
      rw [Submodule.span_le]
      rintro z ⟨x', y', rfl⟩
      apply tmul_mem_Z2Of
      rw [sandwich_eq_vecMulVec_of_factor P u v hfac]
      change Matrix.vecMulVec (factorLeft (F := F) u x'.val)
        (factorRight (F := F) v y') = 0
      rw [x'.property]
      ext a b
      simp only [Matrix.vecMulVec_apply, Pi.zero_apply, Matrix.zero_apply, zero_mul]
    · rw [tensorRight, TensorProduct.range_map_eq_span_tmul]
      rw [Submodule.span_le]
      rintro z ⟨x', y', rfl⟩
      apply tmul_mem_Z2Of
      rw [sandwich_eq_vecMulVec_of_factor P u v hfac]
      change Matrix.vecMulVec (factorLeft (F := F) u x')
        (factorRight (F := F) v y'.val) = 0
      rw [y'.property]
      ext a b
      simp only [Matrix.vecMulVec_apply, Pi.zero_apply, Matrix.zero_apply, mul_zero]

end RankOneDefect

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneBlockDefectProof

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {n k : ℕ}

/-- Dimension computation for the zero-product tensor space under a rank-one
block factorization. -/
lemma finrank_Z2Of_sandwich_of_factor
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (hu : ∃ p : Fin n × Fin k, u p ≠ 0)
    (hv : ∃ p : Fin n × Fin k, v p ≠ 0) :
    Module.finrank F (Z2Of (sandwich (F := F) P)) =
      (n * (k * k * Module.finrank F D)) *
        (n * (k * k * Module.finrank F D)) -
      (k * Module.finrank F D) * (k * Module.finrank F D) := by
  let V := Fin n → Matrix (Fin k) (Fin k) D
  let E := Fin k → D
  let A : V →ₗ[F] E := factorLeft (F := F) u
  let Bm : V →ₗ[F] E := factorRight (F := F) v
  let U : Submodule F V := LinearMap.ker A
  let W : Submodule F V := LinearMap.ker Bm
  have hV : Module.finrank F V = n * (k * k * Module.finrank F D) :=
    finrank_fin_fun_matrix_D n k
  have hE : Module.finrank F E = k * Module.finrank F D :=
    finrank_fin_fun_D k
  have hU : Module.finrank F U =
      Module.finrank F V - Module.finrank F E :=
    finrank_ker_eq_sub_of_surjective A (factorLeft_surjective (F := F) u hu)
  have hW : Module.finrank F W =
      Module.finrank F V - Module.finrank F E :=
    finrank_ker_eq_sub_of_surjective Bm (factorRight_surjective (F := F) v hv)
  have hsup := Z2Of_sandwich_eq_sup_ker (F := F) P u v hfac
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (tensorLeft (F := F) U) (tensorRight (F := F) W)
  rw [← hsup, inf_tensorLeft_tensorRight] at h
  rw [finrank_tensorBoth, finrank_tensorLeft, finrank_tensorRight] at h
  rw [hU, hW, hV, hE] at h
  let dV := n * (k * k * Module.finrank F D)
  let e := k * Module.finrank F D
  let b := dV - e
  change Module.finrank F (Z2Of (sandwich (F := F) P)) + b * b =
    b * dV + dV * b at h
  have he_le : e ≤ dV := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have htop : LinearMap.range A = ⊤ :=
      LinearMap.range_eq_top_of_surjective A (factorLeft_surjective (F := F) u hu)
    have hrange : Module.finrank F (LinearMap.range A) = Module.finrank F E := by
      rw [htop]
      exact finrank_top F E
    rw [hrange] at hrn
    change k * Module.finrank F D ≤ n * (k * k * Module.finrank F D)
    rw [← hE, ← hV]
    rw [← hrn]
    exact Nat.le_add_right _ _
  have hdV : dV = b + e := by
    dsimp [b]
    exact (Nat.sub_add_cancel he_le).symm
  have hz_int : (Module.finrank F (Z2Of (sandwich (F := F) P)) : ℤ) =
      (dV : ℤ) * (dV : ℤ) - (e : ℤ) * (e : ℤ) := by
    have hcast : ((Module.finrank F (Z2Of (sandwich (F := F) P)) + b * b : ℕ) : ℤ) =
        ((b * dV + dV * b : ℕ) : ℤ) := by
      exact_mod_cast h
    have hdVcast : (dV : ℤ) = (b : ℤ) + (e : ℤ) := by
      exact_mod_cast hdV
    push_cast at hcast
    nlinarith
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub (Nat.mul_le_mul he_le he_le)]
  push_cast
  exact hz_int

end RankOneBlockDefectProof

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneBlockMain

variable {F : Type u} [Field F] {D : Type v} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {n k : ℕ}

/-- Lemma `lem:rank-one-block` of the paper: for a finite-dimensional division
`F`-algebra `D`, `B = M_k(D)`, and `P ∈ M_n(B)` whose block matrix has
`D`-rank one, the reduced defect of `P` over `B` is `k^2 d (d-1)`, where
`d = dim_F D`. -/
theorem paper_lem_rank_one_block (hn : 0 < n) (hk : 0 < k)
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (hrank : Module.finrank F
        (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P))) =
      Module.finrank F D) :
    defectOf (sandwich (F := F) P) =
      k * k * Module.finrank F D * (Module.finrank F D - 1) := by
  obtain ⟨uFin, vFin, huFin, hvFin, hfacFin⟩ :=
    exists_col_row_of_finrank_range_eq (F := F) (blockMatrixFin P) hrank
  let u : Fin n × Fin k → D := fun p => uFin (finProdFinEquiv p)
  let v : Fin n × Fin k → D := fun p => vFin (finProdFinEquiv p)
  have hu : ∃ p : Fin n × Fin k, u p ≠ 0 := by
    obtain ⟨i, hi⟩ := huFin
    refine ⟨finProdFinEquiv.symm i, ?_⟩
    simpa only [u, Equiv.apply_symm_apply] using hi
  have hv : ∃ p : Fin n × Fin k, v p ≠ 0 := by
    obtain ⟨i, hi⟩ := hvFin
    refine ⟨finProdFinEquiv.symm i, ?_⟩
    simpa only [v, Equiv.apply_symm_apply] using hi
  have hfac : ∀ (j l : Fin n) (c e : Fin k),
      P j l c e = u (j, c) * v (l, e) := by
    intro j l c e
    have h := hfacFin (finProdFinEquiv (j, c)) (finProdFinEquiv (l, e))
    have hre : blockMatrixFin P (finProdFinEquiv (j, c))
        (finProdFinEquiv (l, e)) = P j l c e := by
      simp only [blockMatrixFin, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, blockMatrix]
    rw [hre] at h
    simpa only [u, v, Equiv.symm_apply_apply] using h
  let d := Module.finrank F D
  let dV := n * (k * k * d)
  let e := k * d
  let dimB := k * k * d
  have hV : Module.finrank F (Fin n → Matrix (Fin k) (Fin k) D) = dV :=
    finrank_fin_fun_matrix_D n k
  have hdpos : 0 < d := finrank_pos_of_division
  -- Image of the sandwich linearization is full.
  have hrange := range_linOf_sandwich_eq_top (F := F) P u v hfac hu hv
  have hsurj : Function.Surjective (linOf (sandwich (F := F) P)) :=
    LinearMap.range_eq_top.mp hrange
  have hker0 := finrank_ker_eq_sub_of_surjective
    (linOf (sandwich (F := F) P)) hsurj
  have hker : Module.finrank F (LinearMap.ker (linOf (sandwich (F := F) P))) =
      dV * dV - dimB := by
    rw [hker0, Module.finrank_tensorProduct, finrank_fin_fun_matrix_D,
      finrank_matrix_D]
  -- Dimension of the zero-product tensor space from the rank-one formula.
  have hz0 := finrank_Z2Of_sandwich_of_factor (F := F) P u v hfac hu hv
  have hz : Module.finrank F (Z2Of (sandwich (F := F) P)) = dV * dV - e * e := by
    simpa only [dV, e, d] using hz0
  -- Inequalities needed for natural-number subtraction.
  have he_le_dV : e ≤ dV := by
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt hdpos
    have h1 : d ≤ k * d := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ k * d := Nat.mul_le_mul_right d hk1
    have h2 : k * d ≤ n * (k * (k * d)) := by
      have h2a : k * d ≤ k * (k * d) := Nat.mul_le_mul_left k h1
      calc k * d ≤ k * (k * d) := h2a
        _ = 1 * (k * (k * d)) := (one_mul _).symm
        _ ≤ n * (k * (k * d)) := Nat.mul_le_mul_right (k * (k * d)) hn1
    calc e = k * d := rfl
      _ ≤ n * (k * (k * d)) := h2
      _ = dV := by dsimp [dV]; ring
  have he2_le_dV2 : e * e ≤ dV * dV :=
    Nat.mul_le_mul he_le_dV he_le_dV
  have hEeq : e * e = dimB * (d - 1) + dimB := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hdpos).symm
    calc e * e = k * k * d * d := by dsimp [e]; ring
      _ = k * k * d * ((d - 1) + 1) := by rw [← hd_eq]
      _ = k * k * d * (d - 1) + k * k * d := by rw [mul_add, mul_one]
  have hdimB_le_E : dimB ≤ e * e := by
    rw [hEeq]
    exact Nat.le_add_left dimB (dimB * (d - 1))
  have hdimB_le_dV2 : dimB ≤ dV * dV :=
    le_trans hdimB_le_E he2_le_dV2
  -- Compare the two kernel dimensions over the integers.
  have hker_int : (Module.finrank F (LinearMap.ker (linOf (sandwich (F := F) P))) : ℤ) =
      (dV : ℤ) * (dV : ℤ) - (dimB : ℤ) := by
    rw [hker, Nat.cast_sub hdimB_le_dV2]
    push_cast
    rfl
  have hz_int : (Module.finrank F (Z2Of (sandwich (F := F) P)) : ℤ) =
      (dV : ℤ) * (dV : ℤ) - (e : ℤ) * (e : ℤ) := by
    rw [hz, Nat.cast_sub he2_le_dV2]
    push_cast
    rfl
  have hz_le_ker : Module.finrank F (Z2Of (sandwich (F := F) P)) ≤
      Module.finrank F (LinearMap.ker (linOf (sandwich (F := F) P))) :=
    Submodule.finrank_mono (Z2Of_le_ker_linOf (sandwich (F := F) P))
  have hdef_int : ((defectOf (sandwich (F := F) P) : ℕ) : ℤ) =
      (e : ℤ) * (e : ℤ) - (dimB : ℤ) := by
    dsimp [defectOf]
    rw [Nat.cast_sub hz_le_ker, hker_int, hz_int]
    ring
  have htarget : e * e - dimB = k * k * d * (d - 1) := by
    have := Nat.sub_eq_of_eq_add hEeq
    simpa only [dimB] using this
  apply Nat.cast_injective (R := ℤ)
  rw [hdef_int]
  have hcast_target : ((k * k * d * (d - 1) : ℕ) : ℤ) =
      (e : ℤ) * (e : ℤ) - (dimB : ℤ) := by
    rw [← htarget, Nat.cast_sub hdimB_le_E]
    push_cast
    rfl
  rw [hcast_target]

end RankOneBlockMain

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section VanishingForms

variable {F : Type u} [Field F] {V : Type v} {W : Type w}
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The submodule of bilinear forms on `V` that vanish on every zero-product
pair of a bilinear map `μ : V →ₗ V →ₗ W`. -/
def vanForms (μ : V →ₗ[F] V →ₗ[F] W) :
    Submodule F (V →ₗ[F] V →ₗ[F] F) where
  carrier := {β | ∀ x y : V, μ x y = 0 → β x y = 0}
  zero_mem' := by
    intro x y _
    simp only [LinearMap.zero_apply]
  add_mem' := by
    intro β₁ β₂ h₁ h₂ x y hxy
    simp only [LinearMap.add_apply, h₁ x y hxy, h₂ x y hxy, add_zero]
  smul_mem' := by
    intro c β hβ x y hxy
    simp only [LinearMap.smul_apply, hβ x y hxy, smul_zero]

/-- The linear equivalence between bilinear forms on `V` and linear functionals
on `V ⊗[F] V`, as supplied by `TensorProduct.lift.equiv`. -/
noncomputable def bilinToDualEquiv :
    (V →ₗ[F] V →ₗ[F] F) ≃ₗ[F] ((V ⊗[F] V) →ₗ[F] F) :=
  TensorProduct.lift.equiv (RingHom.id F) V V F

/-- Under `bilinToDualEquiv`, forms vanishing on zero-product pairs correspond
to the dual annihilator of `Z₂(μ)`. -/
lemma map_vanForms_bilinToDualEquiv [FiniteDimensional F V] [FiniteDimensional F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    (vanForms μ).map (bilinToDualEquiv (F := F) (V := V)).toLinearMap =
      (Z2Of μ).dualAnnihilator := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_map] at hf
    rcases hf with ⟨β, hβ, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro t ht
    -- Check vanishing on the span of zero-product pure tensors.
    induction ht using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x, y, hxy, rfl⟩
      change (bilinToDualEquiv (F := F) (V := V) β) (x ⊗ₜ[F] y) = 0
      rw [bilinToDualEquiv, TensorProduct.lift.equiv_apply]
      exact hβ x y hxy
    | zero =>
      simp only [map_zero]
    | add z₁ z₂ _ _ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂, add_zero]
    | smul c z _ hz =>
      simp only [map_smul, hz, smul_zero]
  · intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    let β : V →ₗ[F] V →ₗ[F] F :=
      (bilinToDualEquiv (F := F) (V := V)).symm f
    have hβ : β ∈ vanForms μ := by
      intro x y hxy
      have hmem : x ⊗ₜ[F] y ∈ Z2Of μ := tmul_mem_Z2Of hxy
      have hval := hf (x ⊗ₜ[F] y) hmem
      have hval2 : ((bilinToDualEquiv (F := F) (V := V)).symm f) x y =
          f (x ⊗ₜ[F] y) := by
        rw [bilinToDualEquiv]
        exact TensorProduct.lift.equiv_symm_apply (RingHom.id F) V V F f x y
      exact hval2.trans hval
    refine ⟨β, hβ, ?_⟩
    exact (bilinToDualEquiv (F := F) (V := V)).apply_symm_apply f

/-- Dimension identity: the zero-product tensor space and the space of vanishing
bilinear forms have dimensions summing to `dim(V ⊗ V)`. -/
lemma finrank_Z2Of_add_finrank_vanForms [FiniteDimensional F V] [FiniteDimensional F W]
    (μ : V →ₗ[F] V →ₗ[F] W) :
    Module.finrank F (Z2Of μ) + Module.finrank F (vanForms μ) =
      Module.finrank F (V ⊗[F] V) := by
  have hmap := map_vanForms_bilinToDualEquiv (F := F) μ
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq (Z2Of μ)
  rw [← hmap] at hdual
  rw [LinearEquiv.finrank_map_eq (bilinToDualEquiv (F := F) (V := V)) (vanForms μ)] at hdual
  exact hdual

end VanishingForms

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section ProductBilinear

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Componentwise product of a family of bilinear maps. -/
noncomputable def prodBilin
    (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] (∀ i, W i) :=
  LinearMap.mk₂ F (fun x y i => μ i (x i) (y i))
    (by
      intro x₁ x₂ y
      funext i
      simp only [Pi.add_apply, LinearMap.add_apply, map_add])
    (by
      intro c x y
      funext i
      simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul])
    (by
      intro x y₁ y₂
      funext i
      simp only [Pi.add_apply, map_add])
    (by
      intro c x y
      funext i
      simp only [Pi.smul_apply, map_smul])

/-- The linearization of `prodBilin` evaluated on a pure tensor. -/
@[simp]
lemma linOf_prodBilin_tmul (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i)
    (x y : ∀ i, V i) :
    linOf (prodBilin μ) (x ⊗ₜ[F] y) = fun i => μ i (x i) (y i) := rfl

/-- The diagonal-coordinate projection `t ↦ t_{ii}` on `(∀ i, V i) ⊗ (∀ i, V i)`. -/
noncomputable def diagCoord (i : ι) :
    ((∀ i, V i) ⊗[F] (∀ i, V i)) →ₗ[F] (V i ⊗[F] V i) :=
  TensorProduct.map (LinearMap.proj i) (LinearMap.proj i)

/-- The coordinate-`i` component of the linearization is the linearization of
the `i`-th factor applied to the diagonal-coordinate projection. -/
lemma proj_linOf_prodBilin_eq (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) (i : ι) :
    (LinearMap.proj i).comp (linOf (prodBilin μ)) =
      (linOf (μ i)).comp (diagCoord (F := F) (V := V) i) := by
  apply TensorProduct.ext'
  intro x y
  rfl

/-- The map from `V i ⊗ V i` into `(∀ i, V i) ⊗ (∀ i, V i)` supported at coordinate `i`. -/
noncomputable def singleProdTensor (i : ι) :
    (V i ⊗[F] V i) →ₗ[F] ((∀ i, V i) ⊗[F] (∀ i, V i)) :=
  TensorProduct.map (LinearMap.single F V i) (LinearMap.single F V i)

/-- The linearization of the product bilinear map on a tensor supported in a
single coordinate. -/
lemma linOf_prodBilin_singleProdTensor (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) (i : ι) :
    (linOf (prodBilin μ)).comp (singleProdTensor (F := F) (V := V) i) =
      (LinearMap.single F W i).comp (linOf (μ i)) := by
  apply TensorProduct.ext'
  intro x y
  funext k
  change (linOf (prodBilin μ) (TensorProduct.map (LinearMap.single F V i)
    (LinearMap.single F V i) (x ⊗ₜ[F] y))) k =
    (((LinearMap.single F W i) (linOf (μ i) (x ⊗ₜ[F] y))) k)
  simp only [TensorProduct.map_tmul, linOf_prodBilin_tmul,
    LinearMap.single_apply]
  by_cases hk : k = i
  · subst hk
    simp only [Pi.single_eq_same]
    rfl
  · simp only [Pi.single_eq_of_ne hk, map_zero]

/-- A finite sum of coordinate-supported vectors is the original vector. -/
lemma sum_linearMap_single_apply (w : ∀ i, W i) :
    (∑ i : ι, (LinearMap.single F W i) (w i)) = w := by
  funext k
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp only [LinearMap.single_apply, Pi.single_eq_same]
  · intro i _ hi
    simp only [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hi)]
  · intro h
    exact (h (Finset.mem_univ k)).elim

/-- The image of `linOf (prodBilin μ)` is the product of the images of the
factor linearizations. -/
lemma range_linOf_prodBilin_eq (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    LinearMap.range (linOf (prodBilin μ)) =
      Submodule.pi Set.univ (fun i => LinearMap.range (linOf (μ i))) := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_range] at hw
    rcases hw with ⟨t, rfl⟩
    rw [Submodule.mem_pi]
    intro i _
    have hcoord := congrArg (fun f => f t) (proj_linOf_prodBilin_eq (F := F) μ i)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at hcoord
    exact ⟨diagCoord (F := F) (V := V) i t, hcoord.symm⟩
  · intro w hw
    rw [Submodule.mem_pi] at hw
    have hcoord : ∀ i, ∃ z : V i ⊗[F] V i, linOf (μ i) z = w i := by
      intro i
      exact LinearMap.mem_range.mp (hw i (Set.mem_univ i))
    choose z hz using hcoord
    refine ⟨∑ i : ι, singleProdTensor (F := F) (V := V) i (z i), ?_⟩
    rw [map_sum]
    have hsingle : ∀ i : ι,
        linOf (prodBilin μ) (singleProdTensor (F := F) (V := V) i (z i)) =
          (LinearMap.single F W i) (w i) := by
      intro i
      have h := congrArg (fun f => f (z i))
        (linOf_prodBilin_singleProdTensor (F := F) μ i)
      simp only [LinearMap.comp_apply] at h
      exact h.trans (congrArg (LinearMap.single F W i) (hz i))
    simp only [hsingle]
    exact sum_linearMap_single_apply (F := F) w

end ProductBilinear

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section ProductVanForms

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Restrict a bilinear form on `∀ i, V i` to the diagonal coordinate `i`. -/
noncomputable def restrictForm (i : ι) (β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F) :
    V i →ₗ[F] V i →ₗ[F] F where
  toFun u := ((β.comp (LinearMap.single F V i)) u).comp (LinearMap.single F V i)
  map_add' := by
    intro u₁ u₂
    ext v
    change β (LinearMap.single F V i (u₁ + u₂)) (LinearMap.single F V i v) =
      β (LinearMap.single F V i u₁) (LinearMap.single F V i v) +
        β (LinearMap.single F V i u₂) (LinearMap.single F V i v)
    rw [map_add (LinearMap.single F V i) u₁ u₂, map_add β, LinearMap.add_apply]
  map_smul' := by
    intro c u
    ext v
    change β (LinearMap.single F V i (c • u)) (LinearMap.single F V i v) =
      (RingHom.id F) c • (β (LinearMap.single F V i u) (LinearMap.single F V i v))
    rw [map_smul (LinearMap.single F V i) c u, map_smul β]
    simp only [LinearMap.smul_apply, RingHom.id_apply]

/-- The restriction of a bilinear form to the diagonal coordinates, as a linear
map into the product of the coordinate bilinear forms. -/
noncomputable def restrictFormFamily :
    ((∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F) →ₗ[F]
      (∀ i, V i →ₗ[F] V i →ₗ[F] F) where
  toFun β i := restrictForm (F := F) i β
  map_add' := by
    intro β₁ β₂
    funext i
    ext u v
    change (β₁ + β₂) (LinearMap.single F V i u) (LinearMap.single F V i v) =
      β₁ (LinearMap.single F V i u) (LinearMap.single F V i v) +
        β₂ (LinearMap.single F V i u) (LinearMap.single F V i v)
    rw [LinearMap.add_apply, LinearMap.add_apply]
  map_smul' := by
    intro c β
    funext i
    ext u v
    change (c • β) (LinearMap.single F V i u) (LinearMap.single F V i v) =
      (RingHom.id F) c •
        (β (LinearMap.single F V i u) (LinearMap.single F V i v))
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [RingHom.id_apply]

/-- Extend a family of coordinate bilinear forms to a bilinear form on the
product `∀ i, V i` by summing over coordinates. -/
noncomputable def extendFormFamily
    (β : ∀ i, V i →ₗ[F] V i →ₗ[F] F) :
    (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ∑ i : ι, β i (x i) (y i))
    (by
      intro x₁ x₂ y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.add_apply, map_add, LinearMap.add_apply])
    (by
      intro c x y
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (by
      intro x y₁ y₂
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.add_apply, map_add])
    (by
      intro c x y
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum])

/-- Evaluation of `extendFormFamily`. -/
@[simp]
lemma extendFormFamily_apply (β : ∀ i, V i →ₗ[F] V i →ₗ[F] F) (x y : ∀ i, V i) :
    extendFormFamily (F := F) β x y = ∑ i : ι, β i (x i) (y i) := rfl

/-- The linear map restricting bilinear forms to `vanForms` of `prodBilin`. -/
noncomputable def vanFormsRestrict (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    vanForms (prodBilin μ) →ₗ[F] (∀ i, vanForms (μ i)) where
  toFun β i :=
    ⟨restrictForm (F := F) i (β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F), by
      intro u v huv
      have hzero : prodBilin μ (LinearMap.single F V i u)
          (LinearMap.single F V i v) = 0 := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp only [prodBilin, LinearMap.mk₂_apply, LinearMap.single_apply,
            Pi.single_eq_same]
          exact huv
        · simp only [prodBilin, LinearMap.mk₂_apply, LinearMap.single_apply,
            Pi.single_eq_of_ne hk, map_zero, Pi.zero_apply]
      change (β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
        (LinearMap.single F V i u) (LinearMap.single F V i v) = 0
      exact β.property _ _ hzero⟩
  map_add' := by
    intro β₁ β₂
    funext i
    apply Subtype.ext
    ext u v
    change (β₁ + β₂ : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
        (LinearMap.single F V i u) (LinearMap.single F V i v) =
      (β₁ : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
          (LinearMap.single F V i u) (LinearMap.single F V i v) +
        (β₂ : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
          (LinearMap.single F V i u) (LinearMap.single F V i v)
    rw [LinearMap.add_apply, LinearMap.add_apply]
  map_smul' := by
    intro c β
    funext i
    apply Subtype.ext
    ext u v
    change (c • β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
        (LinearMap.single F V i u) (LinearMap.single F V i v) =
      (RingHom.id F) c •
        ((β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F)
          (LinearMap.single F V i u) (LinearMap.single F V i v))
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [RingHom.id_apply]

/-- The linear map extending a family of vanishing forms to a vanishing form
for the product bilinear map. -/
noncomputable def vanFormsExtend (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    (∀ i, vanForms (μ i)) →ₗ[F] vanForms (prodBilin μ) where
  toFun β :=
    ⟨extendFormFamily (F := F)
      (fun i => (β i : V i →ₗ[F] V i →ₗ[F] F)), by
      intro x y hxy
      rw [extendFormFamily_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hi : μ i (x i) (y i) = 0 := by
        have := congrFun hxy i
        simpa only [prodBilin, LinearMap.mk₂_apply, Pi.zero_apply] using this
      exact (β i).property (x i) (y i) hi⟩
  map_add' := by
    intro β₁ β₂
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [extendFormFamily_apply, Submodule.coe_add, Pi.add_apply,
      LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' := by
    intro c β
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [extendFormFamily_apply, Submodule.coe_smul, Pi.smul_apply,
      LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]

end ProductVanForms

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section ProductVanFormsEquiv

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Value of `vanFormsRestrict` at a coordinate. -/
@[simp]
lemma vanFormsRestrict_apply (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i)
    (β : vanForms (prodBilin μ)) (i : ι) :
    ((vanFormsRestrict (F := F) μ β i : vanForms (μ i)) :
      V i →ₗ[F] V i →ₗ[F] F) =
      restrictForm (F := F) i
        (β : (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F) := rfl

/-- Value of `vanFormsExtend` as a bilinear form. -/
@[simp]
lemma vanFormsExtend_apply (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i)
    (β : ∀ i, vanForms (μ i)) :
    ((vanFormsExtend (F := F) μ β : vanForms (prodBilin μ)) :
      (∀ i, V i) →ₗ[F] (∀ i, V i) →ₗ[F] F) =
      extendFormFamily (F := F)
        (fun i => (β i : V i →ₗ[F] V i →ₗ[F] F)) := rfl

/-- Restriction after extension of a family of vanishing forms is the identity. -/
lemma vanFormsRestrict_vanFormsExtend (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i)
    (β : ∀ i, vanForms (μ i)) :
    vanFormsRestrict (F := F) μ (vanFormsExtend (F := F) μ β) = β := by
  funext i
  apply Subtype.ext
  ext u v
  change (extendFormFamily (F := F)
      (fun k => (β k : V k →ₗ[F] V k →ₗ[F] F))
      (LinearMap.single F V i u) (LinearMap.single F V i v)) =
      (β i : V i →ₗ[F] V i →ₗ[F] F) u v
  rw [extendFormFamily_apply]
  rw [Finset.sum_eq_single i]
  · simp only [LinearMap.single_apply, Pi.single_eq_same]
  · intro k _ hk
    simp only [LinearMap.single_apply, Pi.single_eq_of_ne hk, map_zero,
      LinearMap.zero_apply]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Extension after restriction of a vanishing form is the identity. -/
lemma vanFormsExtend_vanFormsRestrict (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i)
    (β : vanForms (prodBilin μ)) :
    vanFormsExtend (F := F) μ (vanFormsRestrict (F := F) μ β) = β := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [vanFormsExtend_apply]
  simp only [vanFormsRestrict_apply]
  symm
  rw [extendFormFamily_apply]
  have hx : x = ∑ i : ι, (LinearMap.single F V i) (x i) :=
    (sum_linearMap_single_apply (F := F) (W := V) x).symm
  have hy : y = ∑ i : ι, (LinearMap.single F V i) (y i) :=
    (sum_linearMap_single_apply (F := F) (W := V) y).symm
  conv_lhs =>
    rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    have hzero : prodBilin μ (LinearMap.single F V j (x j))
        (LinearMap.single F V i (y i)) = 0 := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        have hij : i ≠ j := Ne.symm hji
        simp only [prodBilin, LinearMap.mk₂_apply, LinearMap.single_apply,
          Pi.single_eq_of_ne hij, Pi.single_eq_same, map_zero,
          LinearMap.zero_apply, Pi.zero_apply]
      · simp only [prodBilin, LinearMap.mk₂_apply, LinearMap.single_apply,
          Pi.single_eq_of_ne hk, map_zero, LinearMap.zero_apply, Pi.zero_apply]
    exact β.property _ _ hzero
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Linear equivalence: vanishing bilinear forms for a product bilinear map are
the product of the vanishing bilinear forms of its factors. -/
noncomputable def vanFormsProdEquiv (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    vanForms (prodBilin μ) ≃ₗ[F] (∀ i, vanForms (μ i)) :=
  LinearEquiv.ofLinearMap
    (vanFormsRestrict (F := F) μ)
    (vanFormsExtend (F := F) μ)
    (by
      apply LinearMap.ext
      intro β
      exact vanFormsRestrict_vanFormsExtend μ β)
    (by
      apply LinearMap.ext
      intro β
      exact vanFormsExtend_vanFormsRestrict μ β)

end ProductVanFormsEquiv

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section ProductFinrank

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Linear equivalence between a product of submodules and the product of the
submodules. -/
noncomputable def piSubmoduleEquiv {φ : ι → Type w}
    [∀ i, AddCommGroup (φ i)] [∀ i, Module F (φ i)]
    (p : ∀ i, Submodule F (φ i)) :
    Submodule.pi Set.univ p ≃ₗ[F] (∀ i, p i) where
  toFun x i :=
    ⟨x.val i, by
      have hx := (Submodule.mem_pi.mp x.property) i (Set.mem_univ i)
      exact hx⟩
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro c x
    rfl
  invFun f :=
    ⟨fun i => (f i).val, by
      rw [Submodule.mem_pi]
      intro i _
      exact (f i).property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    rfl

/-- The dimension of a product of submodules is the sum of the dimensions. -/
lemma finrank_piSubmodule {φ : ι → Type w}
    [∀ i, AddCommGroup (φ i)] [∀ i, Module F (φ i)]
    [∀ i, FiniteDimensional F (φ i)] (p : ∀ i, Submodule F (φ i)) :
    Module.finrank F (Submodule.pi Set.univ p) = ∑ i, Module.finrank F (p i) := by
  rw [LinearEquiv.finrank_eq (piSubmoduleEquiv (F := F) p)]
  have hfree : ∀ i, Module.Free F (p i) := by
    intro i
    letI : AddCommGroup ↥(p i) := Submodule.addCommGroup (p i)
    exact Module.Free.of_divisionRing F (p i)
  haveI : ∀ i, Module.Free F (p i) := hfree
  exact Module.finrank_pi_fintype (R := F) (M := fun i => p i)

/-- Dimension of the space of vanishing forms for a product bilinear map. -/
lemma finrank_vanForms_prodBilin [∀ i, FiniteDimensional F (V i)]
    [∀ i, FiniteDimensional F (W i)]
    (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    Module.finrank F (vanForms (prodBilin μ)) =
      ∑ i, Module.finrank F (vanForms (μ i)) := by
  rw [LinearEquiv.finrank_eq (vanFormsProdEquiv (F := F) μ)]
  have hfree : ∀ i, Module.Free F (vanForms (μ i)) := by
    intro i
    let p : Submodule F ((V i) →ₗ[F] (V i) →ₗ[F] F) := vanForms (μ i)
    letI : AddCommGroup ↥p :=
      Submodule.addCommGroup (R := F) (M := ((V i) →ₗ[F] (V i) →ₗ[F] F)) p
    change Module.Free F p
    exact Module.Free.of_divisionRing F p
  haveI : ∀ i, Module.Free F (vanForms (μ i)) := hfree
  exact Module.finrank_pi_fintype (R := F) (M := fun i => vanForms (μ i))

/-- Rank additivity for the linearization of a product bilinear map. -/
lemma finrank_range_linOf_prodBilin [∀ i, FiniteDimensional F (V i)]
    [∀ i, FiniteDimensional F (W i)]
    (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    Module.finrank F (LinearMap.range (linOf (prodBilin μ))) =
      ∑ i, Module.finrank F (LinearMap.range (linOf (μ i))) := by
  rw [range_linOf_prodBilin_eq (F := F) μ]
  exact finrank_piSubmodule (F := F) (fun i => LinearMap.range (linOf (μ i)))

end ProductFinrank

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section DefectVanForms

variable {F : Type u} [Field F] {V : Type v} {W : Type w}
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [FiniteDimensional F V] [FiniteDimensional F W]

/-- The range of the linearization has dimension at most the dimension of the
space of vanishing bilinear forms. -/
lemma finrank_range_le_finrank_vanForms (μ : V →ₗ[F] V →ₗ[F] W) :
    Module.finrank F (LinearMap.range (linOf μ)) ≤
      Module.finrank F (vanForms μ) := by
  let D := Module.finrank F (V ⊗[F] V)
  have hvan : Module.finrank F (Z2Of μ) + Module.finrank F (vanForms μ) = D :=
    finrank_Z2Of_add_finrank_vanForms μ
  have hker : Module.finrank F (LinearMap.range (linOf μ)) +
      Module.finrank F (LinearMap.ker (linOf μ)) = D :=
    LinearMap.finrank_range_add_finrank_ker (linOf μ)
  have hle : Module.finrank F (Z2Of μ) ≤
      Module.finrank F (LinearMap.ker (linOf μ)) :=
    Submodule.finrank_mono (Z2Of_le_ker_linOf μ)
  have hDsub1 : D - Module.finrank F (LinearMap.ker (linOf μ)) =
      Module.finrank F (LinearMap.range (linOf μ)) := by
    have hcomm : D = Module.finrank F (LinearMap.range (linOf μ)) +
        Module.finrank F (LinearMap.ker (linOf μ)) := hker.symm
    exact Nat.sub_eq_of_eq_add hcomm
  have hDsub2 : D - Module.finrank F (Z2Of μ) =
      Module.finrank F (vanForms μ) := by
    have hcomm : D = Module.finrank F (vanForms μ) +
        Module.finrank F (Z2Of μ) := by
      rw [← hvan, add_comm]
    exact Nat.sub_eq_of_eq_add hcomm
  rw [← hDsub1, ← hDsub2]
  exact Nat.sub_le_sub_left hle D

/-- The defect equals `dim vanForms - dim range` for any bilinear map. -/
lemma defectOf_eq_vanForms_sub_range (μ : V →ₗ[F] V →ₗ[F] W) :
    defectOf μ = Module.finrank F (vanForms μ) -
      Module.finrank F (LinearMap.range (linOf μ)) := by
  let D := Module.finrank F (V ⊗[F] V)
  have hvan : Module.finrank F (Z2Of μ) + Module.finrank F (vanForms μ) = D :=
    finrank_Z2Of_add_finrank_vanForms μ
  have hker : Module.finrank F (LinearMap.range (linOf μ)) +
      Module.finrank F (LinearMap.ker (linOf μ)) = D :=
    LinearMap.finrank_range_add_finrank_ker (linOf μ)
  have hle : Module.finrank F (Z2Of μ) ≤
      Module.finrank F (LinearMap.ker (linOf μ)) :=
    Submodule.finrank_mono (Z2Of_le_ker_linOf μ)
  have hrle : Module.finrank F (LinearMap.range (linOf μ)) ≤
      Module.finrank F (vanForms μ) := finrank_range_le_finrank_vanForms μ
  have hker_int : (Module.finrank F (LinearMap.range (linOf μ)) : ℤ) +
      (Module.finrank F (LinearMap.ker (linOf μ)) : ℤ) = (D : ℤ) := by
    exact_mod_cast hker
  have hvan_int : (Module.finrank F (Z2Of μ) : ℤ) +
      (Module.finrank F (vanForms μ) : ℤ) = (D : ℤ) := by
    exact_mod_cast hvan
  have hdef_int : (defectOf μ : ℤ) =
      (Module.finrank F (vanForms μ) : ℤ) -
        (Module.finrank F (LinearMap.range (linOf μ)) : ℤ) := by
    dsimp only [defectOf]
    rw [Nat.cast_sub hle]
    linarith
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub hrle]
  exact hdef_int

/-- The reduced zero-product-determined condition for a general bilinear map:
the kernel of its linearization equals its zero-product tensor span. -/
def IsZPDForm (μ : V →ₗ[F] V →ₗ[F] W) : Prop :=
  LinearMap.ker (linOf μ) = Z2Of μ

/-- Foundation's `IsZPD` agrees with `IsZPDForm` when domain and codomain are
the same algebra. -/
lemma isZPD_iff_isZPDForm {A : Type v} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (μ : A →ₗ[F] A →ₗ[F] A) :
    IsZPD μ ↔ IsZPDForm μ := by
  rw [Research.Zpd.isZPD_iff_ker_eq μ]
  rfl

/-- A finite-dimensional bilinear map satisfies the reduced kernel-equality
criterion iff its defect vanishes. -/
lemma isZPDForm_iff_defectOf_eq_zero (μ : V →ₗ[F] V →ₗ[F] W) :
    IsZPDForm μ ↔ defectOf μ = 0 := by
  constructor
  · intro h
    dsimp only [defectOf]
    rw [h]
    exact Nat.sub_self _
  · intro h
    have hle : Z2Of μ ≤ LinearMap.ker (linOf μ) := Z2Of_le_ker_linOf μ
    have hfinle : Module.finrank F (Z2Of μ) ≤
        Module.finrank F (LinearMap.ker (linOf μ)) :=
      Submodule.finrank_mono hle
    have hzero : Module.finrank F (LinearMap.ker (linOf μ)) -
        Module.finrank F (Z2Of μ) = 0 := h
    have heq : Module.finrank F (LinearMap.ker (linOf μ)) =
        Module.finrank F (Z2Of μ) :=
      le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hfinle
    exact (Submodule.eq_of_le_of_finrank_eq hle heq.symm).symm

end DefectVanForms

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section ProductDefect

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
  [∀ i, FiniteDimensional F (V i)] [∀ i, FiniteDimensional F (W i)]

/-- The defect of a product bilinear map is the sum of the defects of its
factors. -/
lemma defectOf_prodBilin (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    defectOf (prodBilin μ) = ∑ i, defectOf (μ i) := by
  simp_rw [defectOf_eq_vanForms_sub_range]
  rw [finrank_vanForms_prodBilin, finrank_range_linOf_prodBilin]
  have hsum := Finset.sum_tsub_distrib Finset.univ
    (f := fun i => Module.finrank F (vanForms (μ i)))
    (g := fun i => Module.finrank F (LinearMap.range (linOf (μ i))))
    (by
      intro i _
      exact finrank_range_le_finrank_vanForms (μ i))
  exact hsum.symm

/-- The reduced kernel-equality criterion for a product bilinear map holds iff
it holds for every factor. -/
lemma isZPDForm_prodBilin_iff (μ : ∀ i, V i →ₗ[F] V i →ₗ[F] W i) :
    IsZPDForm (prodBilin μ) ↔ ∀ i, IsZPDForm (μ i) := by
  simp_rw [isZPDForm_iff_defectOf_eq_zero]
  rw [defectOf_prodBilin]
  constructor
  · intro h i
    exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  · intro h
    exact Finset.sum_eq_zero_iff.mpr (by
      intro i _
      exact h i)

end ProductDefect

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section DefectLinearEquiv

variable {F : Type u} [Field F] {V V' W : Type*}
  [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [AddCommGroup W] [Module F W]
  [FiniteDimensional F V] [FiniteDimensional F V'] [FiniteDimensional F W]

/-- Precomposition of bilinear forms by a linear equivalence on the vector
space. -/
noncomputable def bilinPrecompEquiv (e : V ≃ₗ[F] V') :
    (V' →ₗ[F] V' →ₗ[F] F) ≃ₗ[F] (V →ₗ[F] V →ₗ[F] F) where
  toFun β :=
    LinearMap.mk₂ F (fun x y => β (e x) (e y))
      (by
        intro x₁ x₂ y
        simp only [map_add, LinearMap.add_apply])
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
      (by
        intro x y₁ y₂
        simp only [map_add])
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
  invFun β :=
    LinearMap.mk₂ F (fun x y => β (e.symm x) (e.symm y))
      (by
        intro x₁ x₂ y
        simp only [map_add, LinearMap.add_apply])
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
      (by
        intro x y₁ y₂
        simp only [map_add])
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
  map_add' := by
    intro β₁ β₂
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply]
  map_smul' := by
    intro c β
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, RingHom.id_apply]
  left_inv := by
    intro β
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change β (e (e.symm x)) (e (e.symm y)) = β x y
    simp only [LinearEquiv.apply_symm_apply]
  right_inv := by
    intro β
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change β (e.symm (e x)) (e.symm (e y)) = β x y
    simp only [LinearEquiv.symm_apply_apply]

/-- Evaluation of `bilinPrecompEquiv`. -/
@[simp]
lemma bilinPrecompEquiv_apply (e : V ≃ₗ[F] V')
    (β : V' →ₗ[F] V' →ₗ[F] F) (x y : V) :
    bilinPrecompEquiv (F := F) e β x y = β (e x) (e y) := rfl

/-- Precomposition by `e` sends vanishing forms for `μ'` to vanishing forms
for `μ` when `μ x y = μ' (e x) (e y)`. -/
lemma map_vanForms_bilinPrecompEquiv (e : V ≃ₗ[F] V')
    (μ : V →ₗ[F] V →ₗ[F] W) (μ' : V' →ₗ[F] V' →ₗ[F] W)
    (h : ∀ x y : V, μ x y = μ' (e x) (e y)) :
    (vanForms μ').map (bilinPrecompEquiv (F := F) e).toLinearMap = vanForms μ := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_map] at hf
    rcases hf with ⟨β, hβ, rfl⟩
    intro x y hxy
    have hxy' : μ' (e x) (e y) = 0 := by
      rw [← h x y]
      exact hxy
    change β (e x) (e y) = 0
    exact hβ (e x) (e y) hxy'
  · intro β hβ
    refine ⟨(bilinPrecompEquiv (F := F) e).symm β, ?_, ?_⟩
    · intro x' y' hxy'
      have hzero : μ (e.symm x') (e.symm y') = 0 := by
        rw [h (e.symm x') (e.symm y')]
        simp only [LinearEquiv.apply_symm_apply]
        exact hxy'
      change β (e.symm x') (e.symm y') = 0
      exact hβ (e.symm x') (e.symm y') hzero
    · exact (bilinPrecompEquiv (F := F) e).apply_symm_apply β

/-- The defect is invariant under a linear equivalence of the domain that
intertwines the two bilinear maps. -/
lemma defectOf_eq_of_linearEquiv (e : V ≃ₗ[F] V')
    (μ : V →ₗ[F] V →ₗ[F] W) (μ' : V' →ₗ[F] V' →ₗ[F] W)
    (h : ∀ x y : V, μ x y = μ' (e x) (e y)) :
    defectOf μ = defectOf μ' := by
  have hrange_fin : Module.finrank F (LinearMap.range (linOf μ)) =
      Module.finrank F (LinearMap.range (linOf μ')) := by
    have hcomp_forward : (linOf μ').comp
        (TensorProduct.congr e e).toLinearMap = linOf μ := by
      apply TensorProduct.ext'
      intro x y
      change μ' (e x) (e y) = μ x y
      exact (h x y).symm
    have hcomp_backward : (linOf μ).comp
        (TensorProduct.congr e e).symm.toLinearMap = linOf μ' := by
      apply TensorProduct.ext'
      intro x y
      change μ (e.symm x) (e.symm y) = μ' x y
      rw [h (e.symm x) (e.symm y)]
      simp only [LinearEquiv.apply_symm_apply]
    have hrange : LinearMap.range (linOf μ) = LinearMap.range (linOf μ') := by
      apply le_antisymm
      · intro w hw
        rw [LinearMap.mem_range] at hw
        rcases hw with ⟨t, rfl⟩
        refine ⟨(TensorProduct.congr e e) t, ?_⟩
        exact congrArg (fun f => f t) hcomp_forward
      · intro w hw
        rw [LinearMap.mem_range] at hw
        rcases hw with ⟨t, rfl⟩
        refine ⟨(TensorProduct.congr e e).symm t, ?_⟩
        exact congrArg (fun f => f t) hcomp_backward
    rw [hrange]
  have hvan_fin : Module.finrank F (vanForms μ) =
      Module.finrank F (vanForms μ') := by
    have hmap := map_vanForms_bilinPrecompEquiv (F := F) e μ μ' h
    calc Module.finrank F (vanForms μ)
        = Module.finrank F ((vanForms μ').map
            (bilinPrecompEquiv (F := F) e).toLinearMap) := by rw [hmap]
      _ = Module.finrank F (vanForms μ') :=
          LinearEquiv.finrank_map_eq (bilinPrecompEquiv (F := F) e) (vanForms μ')
  rw [defectOf_eq_vanForms_sub_range, defectOf_eq_vanForms_sub_range,
    hvan_fin, hrange_fin]

/-- The reduced kernel-equality criterion is invariant under an intertwining
linear equivalence. -/
lemma isZPDForm_iff_of_linearEquiv (e : V ≃ₗ[F] V')
    (μ : V →ₗ[F] V →ₗ[F] W) (μ' : V' →ₗ[F] V' →ₗ[F] W)
    (h : ∀ x y : V, μ x y = μ' (e x) (e y)) :
    IsZPDForm μ ↔ IsZPDForm μ' := by
  rw [isZPDForm_iff_defectOf_eq_zero, isZPDForm_iff_defectOf_eq_zero,
    defectOf_eq_of_linearEquiv e μ μ' h]

end DefectLinearEquiv

end MunnPaper
end Zpd


/-!
# Bilinear-map layer for the Munn algebra paper (Block B)

This file develops the general bilinear-map vocabulary needed for the
structural reductions of `papers/zpd-munn-algebras.tex` (Block B):

* `zeroProd`, `Z2B`, `tensorB`: zero-product tensors and the linearization of
  an arbitrary bilinear map `f : V →ₗ[F] V →ₗ[F] W`;
* `IsZPDBilin`: the zero-product-determined criterion for a bilinear map
  (every bilinear form vanishing on zero pairs factors through `f`);
* `isZPDBilin_iff_ker_eq`: the kernel form `ker f̃ = Z₂(f)`;
* `IsZPBBilin`: zero-product balancedness for a bilinear multiplication on
  one space;
* transport of these notions along linear equivalences and along split
  coordinate projections (`isZPDBilin_comp_of_sections`).
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnPaperB

/-! ## Bilinear maps between possibly different spaces -/

section GeneralBilinear

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The set of pure tensors `x ⊗ y` on which the bilinear map `f` vanishes. -/
def zeroProd (f : V →ₗ[F] V →ₗ[F] W) : Set (V ⊗[F] V) :=
  {t | ∃ x y : V, f x y = 0 ∧ t = x ⊗ₜ[F] y}

/-- The zero-product tensor span `Z₂(f) = span {x ⊗ y | f x y = 0}`. -/
noncomputable def Z2B (f : V →ₗ[F] V →ₗ[F] W) : Submodule F (V ⊗[F] V) :=
  Submodule.span F (zeroProd f)

/-- Membership in the set of zero-product pure tensors. -/
@[simp]
lemma mem_zeroProd {f : V →ₗ[F] V →ₗ[F] W} {t : V ⊗[F] V} :
    t ∈ zeroProd f ↔ ∃ x y : V, f x y = 0 ∧ t = x ⊗ₜ[F] y := Iff.rfl

/-- A pure tensor on which `f` vanishes lies in `Z₂(f)`. -/
lemma tmul_mem_Z2B {f : V →ₗ[F] V →ₗ[F] W} {x y : V} (h : f x y = 0) :
    x ⊗ₜ[F] y ∈ Z2B f :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The linearization `f̃ : V ⊗_F V → W` of the bilinear map `f`. -/
noncomputable def tensorB (f : V →ₗ[F] V →ₗ[F] W) : V ⊗[F] V →ₗ[F] W :=
  TensorProduct.lift f

/-- `tensorB f` sends a pure tensor to `f x y`. -/
@[simp]
lemma tensorB_tmul (f : V →ₗ[F] V →ₗ[F] W) (x y : V) :
    tensorB f (x ⊗ₜ[F] y) = f x y := rfl

/-- The zero-product span is contained in the kernel of the linearization. -/
lemma Z2B_le_ker_tensorB (f : V →ₗ[F] V →ₗ[F] W) :
    Z2B f ≤ LinearMap.ker (tensorB f) := by
  rw [Z2B, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, tensorB_tmul, hxy]

/-- The bilinear-form criterion for a bilinear map `f : V × V → W`: every
bilinear form on `V` that vanishes on the zero pairs of `f` factors through
`f`. -/
def IsZPDBilin (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ ψ : V →ₗ[F] V →ₗ[F] F,
    (∀ x y : V, f x y = 0 → ψ x y = 0) →
    ∃ τ : W →ₗ[F] F, ∀ x y : V, ψ x y = τ (f x y)

/-- Kernel form of the bilinear-form criterion: `IsZPDBilin f` holds exactly
when `ker f̃ = Z₂(f)`. -/
theorem isZPDBilin_iff_ker_eq (f : V →ₗ[F] V →ₗ[F] W) :
    IsZPDBilin f ↔ LinearMap.ker (tensorB f) = Z2B f := by
  constructor
  · intro h
    -- One inclusion is automatic; for the converse separate a missing tensor
    -- by a linear functional vanishing on `Z₂(f)`.
    refine le_antisymm ?_ (Z2B_le_ker_tensorB f)
    intro z hz
    by_contra hzZ
    obtain ⟨g, hgz, hgker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2B f) hzZ
        (inferInstance : Module.Projective F ((V ⊗[F] V) ⧸ Z2B f))
    have hgZ : ∀ y ∈ Z2B f, g y = 0 := by
      intro y hy
      have hmem : g y ∈ (Z2B f).map g := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hgker] at hmem
      simpa only [Submodule.mem_bot] using hmem
    let ψ : V →ₗ[F] V →ₗ[F] F := TensorProduct.curry g
    have hψ : ∀ x y, ψ x y = g (x ⊗ₜ[F] y) := by
      intro x y
      rfl
    have hψzero : ∀ x y, f x y = 0 → ψ x y = 0 := by
      intro x y hxy
      rw [hψ]
      exact hgZ _ (tmul_mem_Z2B hxy)
    obtain ⟨τ, hτ⟩ := h ψ hψzero
    have hgeq : g = τ.comp (tensorB f) := by
      apply TensorProduct.ext'
      intro x y
      rw [← hψ, hτ]
      simp only [LinearMap.comp_apply, tensorB_tmul]
    have hgz0 : g z = 0 := by
      rw [hgeq, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
    exact hgz hgz0
  · intro hker ψ hzero
    -- Conversely, a bilinear form vanishing on `ker f̃` descends to `range f̃`
    -- and extends from there to `W`.
    let Ψ : V ⊗[F] V →ₗ[F] F := TensorProduct.lift ψ
    have hΨt : ∀ x y, Ψ (x ⊗ₜ[F] y) = ψ x y := by
      intro x y
      simp only [Ψ, TensorProduct.lift.tmul]
    have hZ2ker : Z2B f ≤ LinearMap.ker Ψ := by
      rw [Z2B, Submodule.span_le]
      rintro t ⟨x, y, hxy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΨt]
      exact hzero x y hxy
    have hkerΨ : LinearMap.ker (tensorB f) ≤ LinearMap.ker Ψ := by
      rw [hker]
      exact hZ2ker
    let q := (LinearMap.ker (tensorB f)).liftQ Ψ hkerΨ
    let e := (tensorB f).quotKerEquivRange
    let τrange : LinearMap.range (tensorB f) →ₗ[F] F := q.comp e.symm.toLinearMap
    obtain ⟨τ, hτ⟩ := LinearMap.exists_extend τrange
    refine ⟨τ, ?_⟩
    intro x y
    let r : LinearMap.range (tensorB f) :=
      ⟨f x y, ⟨x ⊗ₜ[F] y, by simp only [tensorB_tmul]⟩⟩
    have hτr : τ (f x y) = τrange r := by
      have h := congr($hτ r)
      change τ ((LinearMap.range (tensorB f)).subtype r) = τrange r at h
      exact h
    have he_apply : e (Submodule.Quotient.mk (x ⊗ₜ[F] y)) = r := by
      apply Subtype.ext
      exact (LinearMap.quotKerEquivRange_apply_mk (f := tensorB f) (x ⊗ₜ[F] y)).trans
        (tensorB_tmul f x y)
    have he : e.symm r = Submodule.Quotient.mk (x ⊗ₜ[F] y) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_apply]
    calc ψ x y = q (e.symm r) := by
          rw [he]
          simp only [q, Submodule.liftQ_apply, hΨt]
      _ = τrange r := rfl
      _ = τ (f x y) := hτr.symm

/-! ### Transport along linear equivalences -/

/-- Reindex a bilinear functional along two linear maps into its argument
space. -/
def bilinComp {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (ψ : V₁ →ₗ[F] V₁ →ₗ[F] F) (u v : V₂ →ₗ[F] V₁) : V₂ →ₗ[F] V₂ →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ψ (u x) (v y))
    (fun x₁ x₂ y => by
      simp only [map_add, LinearMap.add_apply])
    (fun c x y => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y₁ y₂ => by
      simp only [map_add, LinearMap.add_apply])
    (fun c x y => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])

/-- `bilinComp` evaluates as expected. -/
@[simp]
lemma bilinComp_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (ψ : V₁ →ₗ[F] V₁ →ₗ[F] F) (u v : V₂ →ₗ[F] V₁) (x y : V₂) :
    bilinComp ψ u v x y = ψ (u x) (v y) := rfl

/-- `IsZPDBilin` is invariant under linear equivalences of source and target. -/
lemma isZPDBilin_congr_equiv {V' W' : Type*} [AddCommGroup V'] [Module F V']
    [AddCommGroup W'] [Module F W']
    (e : V ≃ₗ[F] V') (eW : W ≃ₗ[F] W')
    (f : V →ₗ[F] V →ₗ[F] W) (f' : V' →ₗ[F] V' →ₗ[F] W')
    (h : ∀ x y, f' (e x) (e y) = eW (f x y)) :
    IsZPDBilin f ↔ IsZPDBilin f' := by
  constructor
  · intro hf ψ' hψ'
    -- Pull `ψ'` back to `V` along `e`.
    let ψ : V →ₗ[F] V →ₗ[F] F := bilinComp ψ' e.toLinearMap e.toLinearMap
    have hψzero : ∀ x y, f x y = 0 → ψ x y = 0 := by
      intro x y hxy
      have h' : f' (e x) (e y) = 0 := by
        rw [h x y, hxy, map_zero]
      have hz := hψ' (e x) (e y) h'
      change ψ' (e x) (e y) = 0 at hz
      change ψ' (e x) (e y) = 0
      exact hz
    obtain ⟨τ, hτ⟩ := hf ψ hψzero
    refine ⟨τ.comp eW.symm.toLinearMap, ?_⟩
    intro x' y'
    have hxy := hτ (e.symm x') (e.symm y')
    have hψ'val : ψ' x' y' = ψ (e.symm x') (e.symm y') := by
      change ψ' x' y' = ψ' (e (e.symm x')) (e (e.symm y'))
      rw [e.apply_symm_apply x', e.apply_symm_apply y']
    have hval : f' x' y' = eW (f (e.symm x') (e.symm y')) := by
      conv_lhs => rw [← e.apply_symm_apply x', ← e.apply_symm_apply y']
      exact h (e.symm x') (e.symm y')
    calc ψ' x' y' = ψ (e.symm x') (e.symm y') := hψ'val
      _ = τ (f (e.symm x') (e.symm y')) := hxy
      _ = (τ.comp eW.symm.toLinearMap) (f' x' y') := by
            rw [hval]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [eW.symm_apply_apply]
  · intro hf' ψ hψ
    -- Push `ψ` forward to `V'` along `e`.
    let ψ' : V' →ₗ[F] V' →ₗ[F] F :=
      bilinComp ψ e.symm.toLinearMap e.symm.toLinearMap
    have hψ'zero : ∀ x' y', f' x' y' = 0 → ψ' x' y' = 0 := by
      intro x' y' hxy
      have hmem : f (e.symm x') (e.symm y') = 0 := by
        have hval : eW (f (e.symm x') (e.symm y')) = 0 := by
          rw [← h (e.symm x') (e.symm y'), e.apply_symm_apply, e.apply_symm_apply, hxy]
        exact eW.map_eq_zero_iff.mp hval
      have hz := hψ (e.symm x') (e.symm y') hmem
      change ψ (e.symm x') (e.symm y') = 0 at hz
      change ψ (e.symm x') (e.symm y') = 0
      exact hz
    obtain ⟨τ', hτ'⟩ := hf' ψ' hψ'zero
    refine ⟨τ'.comp eW.toLinearMap, ?_⟩
    intro x y
    have hxy' := hτ' (e x) (e y)
    have hval : ψ x y = ψ' (e x) (e y) := by
      change ψ x y = ψ (e.symm (e x)) (e.symm (e y))
      rw [e.symm_apply_apply x, e.symm_apply_apply y]
    calc ψ x y = ψ' (e x) (e y) := hval
      _ = τ' (f' (e x) (e y)) := hxy'
      _ = (τ'.comp eW.toLinearMap) (f x y) := by
            rw [h x y]
            change τ' (eW (f x y)) = τ' (eW (f x y))
            rfl

/-! ### Split coordinate projections -/

/-- If a bilinear map `f` factors through split surjections `π₁`, `π₂`, the
bilinear-form criterion for `f` is equivalent to the criterion for the
descended map `g`.  The sections guarantee that every coordinate pair of the
descended space occurs in `f`. -/
lemma isZPDBilin_comp_of_sections {X C : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup C] [Module F C]
    (π₁ π₂ : V →ₗ[F] X) (s₁ s₂ : X →ₗ[F] V)
    (h₁ : ∀ x, π₁ (s₁ x) = x) (h₂ : ∀ x, π₂ (s₂ x) = x)
    (f : V →ₗ[F] V →ₗ[F] C) (g : X →ₗ[F] X →ₗ[F] C)
    (hf : ∀ x y, f x y = g (π₁ x) (π₂ y)) :
    IsZPDBilin f ↔ IsZPDBilin g := by
  constructor
  · intro hfZ ψ hψ
    -- Compose `ψ` with `(π₁, π₂)` and apply the criterion for `f`.
    let ψV : V →ₗ[F] V →ₗ[F] F := bilinComp ψ π₁ π₂
    have hψVzero : ∀ x y, f x y = 0 → ψV x y = 0 := by
      intro x y hxy
      have hgxy : g (π₁ x) (π₂ y) = 0 := by
        rw [← hf x y]
        exact hxy
      simpa only [ψV, bilinComp_apply] using hψ (π₁ x) (π₂ y) hgxy
    obtain ⟨τ, hτ⟩ := hfZ ψV hψVzero
    refine ⟨τ, ?_⟩
    intro a b
    have h := hτ (s₁ a) (s₂ b)
    simpa only [ψV, bilinComp_apply, h₁, h₂, hf] using h
  · intro hgZ ψ hψ
    -- Restrict `ψ` to the sections and apply the criterion for `g`.
    let ψX : X →ₗ[F] X →ₗ[F] F := bilinComp ψ s₁ s₂
    have hψXzero : ∀ a b, g a b = 0 → ψX a b = 0 := by
      intro a b hab
      have hf0 : f (s₁ a) (s₂ b) = 0 := by
        rw [hf]
        simp only [h₁, h₂, hab]
      simpa only [ψX, bilinComp_apply] using hψ (s₁ a) (s₂ b) hf0
    obtain ⟨τ, hτ⟩ := hgZ ψX hψXzero
    refine ⟨τ, ?_⟩
    intro x y
    -- Split off the kernel parts `x₀` and `y₀`.
    let x₀ : V := x - s₁ (π₁ x)
    let y₀ : V := y - s₂ (π₂ y)
    have hx : x = s₁ (π₁ x) + x₀ := by
      simp only [x₀]
      exact (add_sub_cancel (s₁ (π₁ x)) x).symm
    have hy : y = s₂ (π₂ y) + y₀ := by
      simp only [y₀]
      exact (add_sub_cancel (s₂ (π₂ y)) y).symm
    have hπx : π₁ x₀ = 0 := by
      simp only [x₀, map_sub, LinearMap.comp_apply, h₁, sub_self]
    have hπy : π₂ y₀ = 0 := by
      simp only [y₀, map_sub, LinearMap.comp_apply, h₂, sub_self]
    have hx0y : ∀ z : V, ψ x₀ z = 0 := by
      intro z
      apply hψ
      rw [hf]
      simp only [hπx, LinearMap.map_zero, LinearMap.zero_apply]
    have hsy0 : ψ (s₁ (π₁ x)) y₀ = 0 := by
      apply hψ
      rw [hf]
      simp only [hπy, map_zero]
    have hxy : ψ x y = ψ (s₁ (π₁ x)) (s₂ (π₂ y)) := by
      conv_lhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply]
      rw [hsy0, hx0y, hx0y, add_zero, add_zero, add_zero]
    rw [hxy, hf x y]
    exact hτ (π₁ x) (π₂ y)

end GeneralBilinear

/-! ## Zero-product balancedness for a bilinear multiplication -/

section Balanced

variable {F : Type*} [Field F]
variable {A : Type*} [AddCommGroup A] [Module F A]

/-- Zero-product balancedness of a bilinear multiplication `μ : A × A → A`:
the associator tensors `(μ a b) ⊗ c - a ⊗ μ b c` lie in `Z₂(μ)`. -/
def IsZPBBilin (μ : A →ₗ[F] A →ₗ[F] A) : Prop :=
  ∀ a b c : A, (μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c) ∈ Z2B μ

/-- A bilinear form vanishing on zero products of a zero-product balanced
bilinear multiplication is balanced: `φ (μ a b) c = φ a (μ b c)`. -/
lemma balanced_apply_eq_of_zpb {μ : A →ₗ[F] A →ₗ[F] A} (hbal : IsZPBBilin μ)
    (φ : A →ₗ[F] A →ₗ[F] F) (hzero : ∀ x y, μ x y = 0 → φ x y = 0)
    (a b c : A) : φ (μ a b) c = φ a (μ b c) := by
  let Φ : A ⊗[F] A →ₗ[F] F := TensorProduct.lift φ
  have hΦt : ∀ x y, Φ (x ⊗ₜ[F] y) = φ x y := by
    intro x y
    simp only [Φ, TensorProduct.lift.tmul]
  have hkill : ∀ t ∈ Z2B μ, Φ t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨x, y, hxy, rfl⟩
      simp only [hΦt, hzero x y hxy]
    | zero => simp only [map_zero]
    | add x y hx hy ihx ihy =>
      simp only [map_add, ihx, ihy, add_zero]
    | smul k x hx ih =>
      simp only [map_smul, ih, smul_zero]
  have h0 : Φ ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) = 0 := hkill _ (hbal a b c)
  rw [map_sub, sub_eq_zero] at h0
  simp only [hΦt] at h0
  exact h0

/-- Every zero product determined bilinear multiplication is zero-product
balanced, provided it is associative. -/
lemma zpb_of_zpd {μ : A →ₗ[F] A →ₗ[F] A}
    (hassoc : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    (hzpd : IsZPDBilin μ) : IsZPBBilin μ := by
  intro a b c
  have hker : LinearMap.ker (tensorB μ) = Z2B μ := (isZPDBilin_iff_ker_eq μ).mp hzpd
  rw [← hker, LinearMap.mem_ker]
  simp only [map_sub, tensorB_tmul, hassoc, sub_self]

/-- A zero-product balanced bilinear multiplication with a (two-sided) unit is
zero product determined. -/
lemma zpd_of_zpb_of_unit {μ : A →ₗ[F] A →ₗ[F] A} (e : A)
    (_hleft : ∀ x, μ e x = x) (hright : ∀ x, μ x e = x)
    (hbal : IsZPBBilin μ) : IsZPDBilin μ := by
  intro φ hzero
  -- The candidate factorisation is `τ z = φ z e`.
  let τ : A →ₗ[F] F :=
    { toFun := fun z => φ z e
      map_add' := by
        intro z₁ z₂
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨τ, ?_⟩
  intro a b
  -- `φ a b = φ a (μ b e) = φ (μ a b) e = τ (μ a b)`.
  have hb : φ a b = φ a (μ b e) := by rw [hright b]
  have hbal_id := balanced_apply_eq_of_zpb hbal φ hzero a b e
  calc φ a b = φ a (μ b e) := hb
    _ = φ (μ a b) e := hbal_id.symm
    _ = τ (μ a b) := rfl

/-- The tensor square of a linear equivalence is injective. -/
lemma tensorMap_injective_equiv {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') :
    Function.Injective (TensorProduct.map e.toLinearMap e.toLinearMap) := by
  intro x y hxy
  have h := congrArg (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) hxy
  have hleft : ∀ z, TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
      (TensorProduct.map e.toLinearMap e.toLinearMap z) = z := by
    intro z
    rw [TensorProduct.map_map]
    have hcomp : (e.symm.toLinearMap).comp e.toLinearMap = LinearMap.id := by
      ext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    rw [hcomp, TensorProduct.map_id]
    rfl
  rw [hleft x, hleft y] at h
  exact h

/-- Transport `Z₂(μ)` along a linear equivalence intertwining two bilinear
multiplications. -/
lemma map_Z2B {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') (μ : A →ₗ[F] A →ₗ[F] A) (μ' : A' →ₗ[F] A' →ₗ[F] A')
    (h : ∀ x y, μ' (e x) (e y) = e (μ x y)) :
    Submodule.map (TensorProduct.map e.toLinearMap e.toLinearMap) (Z2B μ) = Z2B μ' := by
  apply le_antisymm
  · -- One inclusion: each zero pair maps to a zero pair.
    rw [Z2B, Submodule.map_span, Submodule.span_le]
    rintro t ⟨u, hu, rfl⟩
    rcases hu with ⟨x, y, hxy, rfl⟩
    have hxy' : μ' (e x) (e y) = 0 := by
      rw [h x y, hxy, map_zero]
    have hmem : e x ⊗ₜ[F] e y ∈ Z2B μ' := tmul_mem_Z2B hxy'
    have hval : TensorProduct.map e.toLinearMap e.toLinearMap (x ⊗ₜ[F] y) =
        e x ⊗ₜ[F] e y := by
      rw [TensorProduct.map_tmul]
      rfl
    rw [hval]
    exact hmem
  · -- Reverse inclusion using the inverse equivalence.
    rw [Z2B, Submodule.span_le]
    rintro t ⟨x', y', hxy', rfl⟩
    have hxy : μ (e.symm x') (e.symm y') = 0 := by
      have hval : e (μ (e.symm x') (e.symm y')) = 0 := by
        rw [← h (e.symm x') (e.symm y'), e.apply_symm_apply, e.apply_symm_apply, hxy']
      exact e.map_eq_zero_iff.mp hval
    have hmem : e.symm x' ⊗ₜ[F] e.symm y' ∈ Z2B μ := tmul_mem_Z2B hxy
    have himg : TensorProduct.map e.toLinearMap e.toLinearMap
        (e.symm x' ⊗ₜ[F] e.symm y') = x' ⊗ₜ[F] y' := by
      rw [TensorProduct.map_tmul]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [← himg]
    exact Submodule.mem_map_of_mem hmem

/-- Zero-product balancedness is invariant under a linear equivalence
intertwining two bilinear multiplications. -/
lemma isZPBBilin_congr_equiv {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') (μ : A →ₗ[F] A →ₗ[F] A) (μ' : A' →ₗ[F] A' →ₗ[F] A')
    (h : ∀ x y, μ' (e x) (e y) = e (μ x y)) :
    IsZPBBilin μ ↔ IsZPBBilin μ' := by
  have hZ := map_Z2B e μ μ' h
  constructor
  · intro hbal a' b' c'
    -- Map the associator tensor from the sources back to the target.
    have hmem : (μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
        (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c')) ∈ Z2B μ :=
      hbal _ _ _
    have himg : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
          (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c'))) ∈ Z2B μ' := by
      rw [← hZ]
      exact Submodule.mem_map_of_mem hmem
    have hval : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
          (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c'))) =
        (μ' a' b') ⊗ₜ[F] c' - a' ⊗ₜ[F] (μ' b' c') := by
      rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change e (μ (e.symm a') (e.symm b')) ⊗ₜ[F] e (e.symm c') -
        e (e.symm a') ⊗ₜ[F] e (μ (e.symm b') (e.symm c')) =
        (μ' a') b' ⊗ₜ[F] c' - a' ⊗ₜ[F] (μ' b') c'
      have h1 : e (μ (e.symm a') (e.symm b')) = μ' (e (e.symm a')) (e (e.symm b')) :=
        (h (e.symm a') (e.symm b')).symm
      have h2 : e (μ (e.symm b') (e.symm c')) = μ' (e (e.symm b')) (e (e.symm c')) :=
        (h (e.symm b') (e.symm c')).symm
      rw [h1, h2]
      simp only [e.apply_symm_apply]
    rwa [hval] at himg
  · intro hbal a b c
    -- Map the associator tensor forward and reflect through `hZ`.
    have hmem : (μ' (e a) (e b)) ⊗ₜ[F] (e c) -
        (e a) ⊗ₜ[F] (μ' (e b) (e c)) ∈ Z2B μ' := hbal _ _ _
    have hmem' : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) ∈ Z2B μ' := by
      have hval : TensorProduct.map e.toLinearMap e.toLinearMap
          ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) =
          (μ' (e a) (e b)) ⊗ₜ[F] (e c) - (e a) ⊗ₜ[F] (μ' (e b) (e c)) := by
        rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change e (μ a b) ⊗ₜ[F] e c - e a ⊗ₜ[F] e (μ b c) =
          (μ' (e a) (e b)) ⊗ₜ[F] e c - e a ⊗ₜ[F] (μ' (e b) (e c))
        have h3 : e (μ a b) = μ' (e a) (e b) := (h a b).symm
        have h4 : e (μ b c) = μ' (e b) (e c) := (h b c).symm
        rw [h3, h4]
      rw [hval]
      exact hmem
    rw [← hZ] at hmem'
    rcases Submodule.mem_map.mp hmem' with ⟨u, hu, heq⟩
    have hT : u = (μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c) := by
      apply tensorMap_injective_equiv e
      rw [heq]
    rw [hT] at hu
    exact hu

end Balanced

end MunnPaperB
end Zpd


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
namespace MunnPaperB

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

end MunnPaperB
end Zpd


/-!
# Idempotent generation of full matrix algebras (`lem:idempotent-generation`, Block B)

For a unital associative `F`-algebra `A` and `r ≥ 2`, the full matrix
algebra `M_r(A)` is generated by its idempotents, and therefore is zero
product determined (Brešar's theorem, `Research.Zpd.isZPD_of_generatedByIdempotents`).
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnPaperB

section IdempotentGeneration

variable {F : Type*} [Field F]
variable {A : Type*} [Ring A] [Algebra F A]
variable {r : ℕ}

/-- `lem:idempotent-generation`: for `r ≥ 2`, `M_r(A)` is generated by
idempotents. -/
theorem matrix_generatedByIdempotents (hr : 2 ≤ r) :
    Research.Zpd.GeneratedByIdempotents (K := F) (A := Matrix (Fin r) (Fin r) A) := by
  unfold Research.Zpd.GeneratedByIdempotents
  -- Let `S` be the `F`-subalgebra generated by all idempotents.
  let S : Subalgebra F (Matrix (Fin r) (Fin r) A) :=
    Algebra.adjoin F {e : Matrix (Fin r) (Fin r) A | IsIdempotentElem e}
  change S = ⊤
  -- The matrix units `E_{ii}`.
  have hEii : ∀ i : Fin r, Matrix.single i i (1 : A) ∈ S := by
    intro i
    apply Algebra.subset_adjoin
    show IsIdempotentElem (Matrix.single i i (1 : A))
    rw [IsIdempotentElem]
    rw [Matrix.single_mul_single_same]
    simp only [mul_one]
  -- The matrices `E_{ii} + a E_{ij}` are idempotent for `i ≠ j`.
  have hIdem : ∀ (i j : Fin r) (a : A), i ≠ j →
      IsIdempotentElem (Matrix.single i i (1 : A) + Matrix.single i j a) := by
    intro i j a hij
    rw [IsIdempotentElem]
    have hEE : Matrix.single i i (1 : A) * Matrix.single i i (1 : A) =
        Matrix.single i i (1 : A) := by
      rw [Matrix.single_mul_single_same]
      simp only [mul_one]
    have hEX : Matrix.single i i (1 : A) * Matrix.single i j a =
        Matrix.single i j a := by
      rw [Matrix.single_mul_single_same]
      simp only [one_mul]
    have hXE : Matrix.single i j a * Matrix.single i i (1 : A) = 0 :=
      @Matrix.single_mul_single_of_ne (Fin r) (Fin r) (Fin r) A _ _ _ _ _
        a i j i i (Ne.symm hij) 1
    have hXX : Matrix.single i j a * Matrix.single i j a = 0 :=
      @Matrix.single_mul_single_of_ne (Fin r) (Fin r) (Fin r) A _ _ _ _ _
        a i j i j (Ne.symm hij) a
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hEE, hEX, hXE, hXX]
    simp only [add_zero]
  -- Hence `a E_{ij} ∈ S` for `i ≠ j`.
  have hX : ∀ (i j : Fin r) (a : A), i ≠ j → Matrix.single i j a ∈ S := by
    intro i j a hij
    have hsum : Matrix.single i i (1 : A) + Matrix.single i j a ∈ S := by
      apply Algebra.subset_adjoin
      exact hIdem i j a hij
    have hsub := S.sub_mem hsum (hEii i)
    rwa [add_sub_cancel_left] at hsub
  -- Choose an index different from any given `i` (using `r ≥ 2`).
  let z0 : Fin r := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩
  let z1 : Fin r := ⟨1, Nat.lt_of_succ_le hr⟩
  have hz01 : z0 ≠ z1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  let other : Fin r → Fin r := fun i => if i = z0 then z1 else z0
  have hother : ∀ i : Fin r, other i ≠ i := by
    intro i
    by_cases hi : i = z0
    · simp only [other, hi, ite_true]
      exact fun h => hz01 h.symm
    · simp only [other, hi, ite_false]
      exact fun h => hi h.symm
  -- All matrix units `a E_{ij}` lie in `S`.
  have hSingle : ∀ (i j : Fin r) (a : A), Matrix.single i j a ∈ S := by
    intro i j a
    by_cases hij : i = j
    · subst hij
      -- Write `a E_{ii} = (a E_{i,k}) E_{k,i}` for `k ≠ i`.
      have h1 : Matrix.single i (other i) a ∈ S :=
        hX i (other i) a (Ne.symm (hother i))
      have h2 : Matrix.single (other i) i (1 : A) ∈ S :=
        hX (other i) i 1 (hother i)
      have hprod := S.mul_mem h1 h2
      have hval : Matrix.single i (other i) a * Matrix.single (other i) i (1 : A) =
          Matrix.single i i a := by
        rw [Matrix.single_mul_single_same]
        simp only [mul_one]
      rwa [hval] at hprod
    · exact hX i j a hij
  -- Every matrix is a sum of matrix units.
  have hmem : ∀ M : Matrix (Fin r) (Fin r) A, M ∈ S := by
    intro M
    rw [Matrix.matrix_eq_sum_single M]
    apply S.sum_mem
    intro i _
    apply S.sum_mem
    intro j _
    exact hSingle i j (M i j)
  apply le_antisymm le_top
  intro M _
  exact hmem M

/-- `lem:idempotent-generation`: for `r ≥ 2`, the matrix algebra `M_r(A)` is
zero product determined. -/
theorem matrix_isZPDAlgebra (hr : 2 ≤ r) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Matrix (Fin r) (Fin r) A) :=
  Research.Zpd.isZPD_of_generatedByIdempotents (matrix_generatedByIdempotents hr)

end IdempotentGeneration

end MunnPaperB
end Zpd


/-!
# Block A: tensor criteria and reduction for Munn algebras

This file formalizes the first five numbered items of
`papers/zpd-munn-algebras.tex`:

* `thm:reduction`
* `thm:zpb-reduction`
* `thm:kernel-formulas`
* `thm:defect-formulas`
* `lem:witness-lifting`

The construction is completely characteristic-free.  For a field `F`, a unital
associative `F`-algebra `B`, `n : ℕ` and `P : M_n(B)`, the Munn algebra
`M(B, P)` is the type synonym `MunnAlg F B n P` with carrier `M_n(B)` and
multiplication `X * Y = X P Y`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedVariables false

namespace Zpd
namespace MunnPaperM

universe u v

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]

/-! ## The Munn algebra type synonym and its algebra structure -/

/-- The slogan: the carrier of the Munn algebra `M(B, P)` is the matrix
algebra `M_n(B)`, with the modified product `X * Y = X P Y`. -/
def MunnAlg (F : Type u) (B : Type v) [Field F] [Ring B] [Algebra F B]
    (n : ℕ) (P : Matrix (Fin n) (Fin n) B) : Type v :=
  Matrix (Fin n) (Fin n) B

namespace MunnAlg

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) B}

/-- The additive group structure on `M(B,P)` is inherited entrywise from
matrices. -/
instance instAddCommGroup : AddCommGroup (MunnAlg F B n P) :=
  inferInstanceAs (AddCommGroup (Matrix (Fin n) (Fin n) B))

/-- The `F`-module structure on `M(B,P)` is inherited entrywise from
matrices. -/
instance instModule : Module F (MunnAlg F B n P) :=
  inferInstanceAs (Module F (Matrix (Fin n) (Fin n) B))

/-- Coercion from the Munn algebra type synonym to matrices (definitionally the
identity). -/
def toMat (X : MunnAlg F B n P) : Matrix (Fin n) (Fin n) B := X

/-- Inverse coercion from matrices to the Munn algebra type synonym. -/
def ofMat (M : Matrix (Fin n) (Fin n) B) : MunnAlg F B n P := M

/-- The coercion `ofMat` followed by `toMat` is the identity on matrices. -/
lemma toMat_ofMat (M : Matrix (Fin n) (Fin n) B) :
    toMat (ofMat (F := F) (P := P) M) = M := rfl

/-- The coercion `toMat` followed by `ofMat` is the identity on the Munn algebra. -/
lemma ofMat_toMat (X : MunnAlg F B n P) :
    ofMat (F := F) (P := P) (toMat X) = X := rfl

/-- The coercion from the Munn algebra to matrices is injective. -/
lemma toMat_injective : Function.Injective (toMat (F := F) (P := P)) :=
  fun _ _ h => h

/-- The coercion to matrices preserves addition. -/
lemma toMat_add (X Y : MunnAlg F B n P) :
    toMat (X + Y) = toMat X + toMat Y := rfl

/-- The coercion to matrices is `F`-linear for scalar multiplication. -/
lemma toMat_smul (c : F) (X : MunnAlg F B n P) :
    toMat (c • X) = c • toMat X := rfl

/-- The coercion to matrices sends zero to zero. -/
lemma toMat_zero : toMat (F := F) (P := P) (0 : MunnAlg F B n P) = 0 := rfl

/-- The Munn product `X * Y = X P Y`. -/
instance instMul : Mul (MunnAlg F B n P) where
  mul X Y := ofMat (F := F) (P := P) (toMat X * P * toMat Y)

/-- Unfolding the Munn product to matrix multiplication. -/
lemma mul_toMat (X Y : MunnAlg F B n P) :
    toMat (X * Y) = toMat X * P * toMat Y := rfl

/-- Distributivity of the Munn product over addition on the left. -/
instance instLeftDistrib : LeftDistribClass (MunnAlg F B n P) where
  left_distrib X Y Z := by
    apply toMat_injective
    simp only [mul_toMat, toMat_add, Matrix.mul_add]

/-- Distributivity of the Munn product over addition on the right. -/
instance instRightDistrib : RightDistribClass (MunnAlg F B n P) where
  right_distrib X Y Z := by
    apply toMat_injective
    simp only [mul_toMat, toMat_add, Matrix.add_mul]

/-- The Munn algebra is a non-unital non-associative ring. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (MunnAlg F B n P) :=
  NonUnitalNonAssocRing.mk (α := MunnAlg F B n P)
    (by
      intro X
      apply toMat_injective
      rw [mul_toMat, toMat_zero, Matrix.zero_mul, Matrix.zero_mul])
    (by
      intro X
      apply toMat_injective
      rw [mul_toMat, toMat_zero, Matrix.mul_zero])

/-- The Munn algebra is an associative non-unital ring. -/
instance instNonUnitalRing : NonUnitalRing (MunnAlg F B n P) :=
  NonUnitalRing.mk (by
    intro X Y Z
    apply toMat_injective
    simp only [mul_toMat, Matrix.mul_assoc])

/-- The scalar action on the Munn algebra is compatible with its multiplication on the left. -/
instance instIsScalarTower : IsScalarTower F (MunnAlg F B n P) (MunnAlg F B n P) where
  smul_assoc c X Y := by
    change toMat ((c • X) * Y) = c • toMat (X * Y)
    simp only [mul_toMat, toMat_smul, Matrix.smul_mul]

/-- The scalar action on the Munn algebra commutes with its multiplication. -/
instance instSMulCommClass : SMulCommClass F (MunnAlg F B n P) (MunnAlg F B n P) where
  smul_comm c X Y := by
    change c • toMat (X * Y) = toMat (X * (c • Y))
    simp only [mul_toMat, toMat_smul, Matrix.mul_smul]

end MunnAlg

/-! ## Row vectors, the sandwich map, and the zero-product submodules -/

/-- Row vectors of length `n` over `B`. -/
abbrev Vec (n : ℕ) (B : Type v) := Fin n → B

/-- Square matrices of size `n` over `B`. -/
abbrev Mat (n : ℕ) (B : Type v) := Matrix (Fin n) (Fin n) B

/-- The row projection `X ↦ (X_{i j})_{j}`. -/
def rowProj {n : ℕ} (i : Fin n) : Mat n B →ₗ[F] Vec n B where
  toFun X j := X i j
  map_add' X Y := by
    funext j
    simp only [Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext j
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- The column projection `Y ↦ (Y_{k l})_{k}`. -/
def colProj {n : ℕ} (l : Fin n) : Mat n B →ₗ[F] Vec n B where
  toFun Y k := Y k l
  map_add' X Y := by
    funext k
    simp only [Matrix.add_apply, Pi.add_apply]
  map_smul' c X := by
    funext k
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

/-- The row embedding placing a row vector in row `i`. -/
def rowEmb {n : ℕ} (i : Fin n) : Vec n B →ₗ[F] Mat n B where
  toFun x a b := if a = i then x b else 0
  map_add' x y := by
    funext a b
    change (if a = i then (x + y) b else 0) =
      (if a = i then x b else 0) + (if a = i then y b else 0)
    by_cases h : a = i <;>
      simp only [h, ite_true, ite_false, Pi.add_apply, add_zero]
  map_smul' c x := by
    funext a b
    change (if a = i then (c • x) b else 0) =
      c • (if a = i then x b else 0)
    by_cases h : a = i <;>
      simp only [h, ite_true, ite_false, Pi.smul_apply, smul_zero]

/-- The column embedding placing a column vector in column `l`. -/
def colEmb {n : ℕ} (l : Fin n) : Vec n B →ₗ[F] Mat n B where
  toFun y a b := if b = l then y a else 0
  map_add' x y := by
    funext a b
    change (if b = l then (x + y) a else 0) =
      (if b = l then x a else 0) + (if b = l then y a else 0)
    by_cases h : b = l <;>
      simp only [h, ite_true, ite_false, Pi.add_apply, add_zero]
  map_smul' c x := by
    funext a b
    change (if b = l then (c • x) a else 0) =
      c • (if b = l then x a else 0)
    by_cases h : b = l <;>
      simp only [h, ite_true, ite_false, Pi.smul_apply, smul_zero]

@[simp] lemma rowProj_apply {n : ℕ} (i : Fin n) (X : Mat n B) (j : Fin n) :
    rowProj (F := F) i X j = X i j := rfl

@[simp] lemma colProj_apply {n : ℕ} (l : Fin n) (X : Mat n B) (k : Fin n) :
    colProj (F := F) l X k = X k l := rfl

@[simp] lemma rowEmb_apply {n : ℕ} (i : Fin n) (x : Vec n B) (a b : Fin n) :
    rowEmb (F := F) i x a b = if a = i then x b else 0 := rfl

@[simp] lemma colEmb_apply {n : ℕ} (l : Fin n) (y : Vec n B) (a b : Fin n) :
    colEmb (F := F) l y a b = if b = l then y a else 0 := rfl

/-- Projecting row `j` after embedding a vector in row `i` returns the vector iff `j = i`. -/
lemma rowProj_rowEmb {n : ℕ} (j i : Fin n) (x : Vec n B) :
    rowProj (F := F) j (rowEmb (F := F) i x) = if j = i then x else 0 := by
  funext k
  rw [rowProj_apply, rowEmb_apply]
  by_cases h : j = i <;>
    simp only [h, ite_true, ite_false, Pi.zero_apply]

/-- Projecting column `l'` after embedding a vector in column `l` returns the vector iff `l' = l`. -/
lemma colProj_colEmb {n : ℕ} (l' l : Fin n) (y : Vec n B) :
    colProj (F := F) l' (colEmb (F := F) l y) = if l' = l then y else 0 := by
  funext k
  rw [colProj_apply, colEmb_apply]
  by_cases h : l' = l <;>
    simp only [h, ite_true, ite_false, Pi.zero_apply]

/-- The row projection is a left inverse to the row embedding in the same row. -/
lemma rowProj_rowEmb_self {n : ℕ} (i : Fin n) (x : Vec n B) :
    rowProj (F := F) i (rowEmb (F := F) i x) = x := by
  rw [rowProj_rowEmb, ite_eq_left rfl]

/-- The column projection is a left inverse to the column embedding in the same column. -/
lemma colProj_colEmb_self {n : ℕ} (l : Fin n) (y : Vec n B) :
    colProj (F := F) l (colEmb (F := F) l y) = y := by
  rw [colProj_colEmb, ite_eq_left rfl]

/-- Every matrix is the sum of its row-supported components. -/
lemma row_sum {n : ℕ} (X : Mat n B) :
    X = ∑ i : Fin n, rowEmb (F := F) i (rowProj (F := F) i X) := by
  funext a b
  rw [Matrix.sum_apply]
  simp only [rowEmb_apply, rowProj_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- Every matrix is the sum of its column-supported components. -/
lemma col_sum {n : ℕ} (X : Mat n B) :
    X = ∑ l : Fin n, colEmb (F := F) l (colProj (F := F) l X) := by
  funext a b
  rw [Matrix.sum_apply]
  simp only [colEmb_apply, colProj_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- The matrix with a single entry `z` in position `(i,l)`. -/
def matEntry {n : ℕ} (i l : Fin n) (z : B) : Mat n B :=
  fun a b => if a = i ∧ b = l then z else 0

/-- The sandwich bilinear form `F_P(u,v) = ∑_{k,j} u_j p_{jk} v_k`. -/
def sandwich {n : ℕ} (P : Mat n B) : Vec n B →ₗ[F] Vec n B →ₗ[F] B :=
  LinearMap.mk₂ F
    (fun u v => ∑ k : Fin n, ∑ j : Fin n, u j * P j k * v k)
    (by
      intro u u' v
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c u v
      simp only [Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum])
    (by
      intro u v v'
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c u v
      simp only [Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum])

@[simp] lemma sandwich_apply {n : ℕ} (P : Mat n B) (u v : Vec n B) :
    sandwich (F := F) P u v = ∑ k : Fin n, ∑ j : Fin n, u j * P j k * v k := rfl

/-- The linearization `\widetilde F_P : V ⊗_F V → B`. -/
noncomputable def sandwichLin {n : ℕ} (P : Mat n B) : Vec n B ⊗[F] Vec n B →ₗ[F] B :=
  TensorProduct.lift (sandwich (F := F) P)

@[simp] lemma sandwichLin_tmul {n : ℕ} (P : Mat n B) (u v : Vec n B) :
    sandwichLin (F := F) P (u ⊗ₜ[F] v) = sandwich (F := F) P u v := by
  rw [sandwichLin, TensorProduct.lift.tmul]

/-- The zero-product tensor span `Z_2(F_P)` in `V ⊗_F V`. -/
noncomputable def Z2Sand {n : ℕ} (P : Mat n B) : Submodule F (Vec n B ⊗[F] Vec n B) :=
  Submodule.span F {t : Vec n B ⊗[F] Vec n B |
    ∃ u v : Vec n B, sandwich (F := F) P u v = 0 ∧ t = u ⊗ₜ[F] v}

/-- A pure tensor of a zero pair of the sandwich form lies in `Z_2(F_P)`. -/
lemma tmul_mem_Z2Sand {n : ℕ} (P : Mat n B) {u v : Vec n B}
    (h : sandwich (F := F) P u v = 0) :
    u ⊗ₜ[F] v ∈ Z2Sand (F := F) P :=
  Submodule.subset_span ⟨u, v, h, rfl⟩

/-- Left multiplication of a row vector by a matrix. -/
def rowMul {n : ℕ} (u : Vec n B) (M : Mat n B) : Vec n B :=
  fun k => ∑ j : Fin n, u j * M j k

/-- Right multiplication of a column vector by a matrix. -/
def colMul {n : ℕ} (M : Mat n B) (v : Vec n B) : Vec n B :=
  fun j => ∑ k : Fin n, M j k * v k

/-- The tensors defining `T(F_P)`. -/
noncomputable def TSand {n : ℕ} (P : Mat n B) : Submodule F (Vec n B ⊗[F] Vec n B) :=
  Submodule.span F {t : Vec n B ⊗[F] Vec n B |
    ∃ (u v : Vec n B) (Y : Mat n B),
      t = rowMul (rowMul u P) Y ⊗ₜ[F] v - u ⊗ₜ[F] colMul Y (colMul P v)}

/-! ## Product submodules and single-block layouts -/

section PiSubmodule

variable {X : Type v} [AddCommGroup X] [Module F X]

/-- The submodule of families `Fin n → Fin n → X` whose every component lies in
`S`. -/
def piSubmodule {n : ℕ} (S : Submodule F X) : Submodule F (Fin n → Fin n → X) where
  carrier := {f | ∀ i l, f i l ∈ S}
  add_mem' := by
    intro f g hf hg i l
    exact S.add_mem (hf i l) (hg i l)
  zero_mem' := by
    intro i l
    exact S.zero_mem
  smul_mem' := by
    intro c f hf i l
    exact S.smul_mem c (hf i l)

@[simp] lemma mem_piSubmodule {n : ℕ} {S : Submodule F X}
    {f : Fin n → Fin n → X} :
    f ∈ piSubmodule (F := F) (n := n) S ↔ ∀ i l, f i l ∈ S := Iff.rfl

/-- The linear map placing a single element `s` in the block `(i,l)`. -/
def singleBlockLin {n : ℕ} (i l : Fin n) :
    X →ₗ[F] (Fin n → Fin n → X) where
  toFun s a b := if a = i ∧ b = l then s else 0
  map_add' s t := by
    funext a b
    change (if a = i ∧ b = l then s + t else 0) =
      (if a = i ∧ b = l then s else 0) + (if a = i ∧ b = l then t else 0)
    by_cases h : a = i ∧ b = l
    · simp only [h.1, h.2, true_and, ite_true]
    · simp only [ite_eq_right h, add_zero]
  map_smul' c s := by
    funext a b
    change (if a = i ∧ b = l then c • s else 0) =
      c • (if a = i ∧ b = l then s else 0)
    by_cases h : a = i ∧ b = l
    · simp only [h.1, h.2, true_and, ite_true]
    · simp only [ite_eq_right h, smul_zero]

@[simp] lemma singleBlockLin_apply {n : ℕ} (i l : Fin n) (s : X) (a b : Fin n) :
    singleBlockLin (F := F) i l s a b = if a = i ∧ b = l then s else 0 := rfl

/-- Every `n × n` array of vectors is the sum of its single-block components. -/
lemma sum_singleBlock {n : ℕ} (f : Fin n → Fin n → X) :
    f = ∑ i : Fin n, ∑ l : Fin n, singleBlockLin (F := F) i l (f i l) := by
  funext a b
  have hout : (∑ i : Fin n, ∑ l : Fin n, singleBlockLin (F := F) i l (f i l)) a b =
      ∑ i : Fin n, (∑ l : Fin n, singleBlockLin (F := F) i l (f i l)) a b := by
    rw [Finset.sum_apply, Finset.sum_apply]
  rw [hout]
  have hinner : ∀ i : Fin n,
      (∑ l : Fin n, singleBlockLin (F := F) i l (f i l)) a b =
        ∑ l : Fin n, singleBlockLin (F := F) i l (f i l) a b := by
    intro i
    rw [Finset.sum_apply, Finset.sum_apply]
  simp only [hinner]
  rw [Finset.sum_eq_single a]
  · simp only [singleBlockLin_apply, true_and]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
  · intro i _ hia
    apply Finset.sum_eq_zero
    intro l _
    rw [singleBlockLin_apply, ite_eq_right]
    intro h
    exact hia h.1.symm
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- For nonempty `n`, inclusion of `piSubmodule`s is tested componentwise. -/
lemma piSubmodule_le_iff {n : ℕ} (hn : 1 ≤ n) {S T : Submodule F X} :
    piSubmodule (F := F) (n := n) S ≤ piSubmodule (F := F) (n := n) T ↔ S ≤ T := by
  constructor
  · intro h s hs
    let i0 : Fin n := ⟨0, hn⟩
    have hmem : singleBlockLin (F := F) i0 i0 s ∈ piSubmodule (F := F) (n := n) S := by
      intro i l
      rw [singleBlockLin_apply]
      by_cases h' : i = i0 ∧ l = i0
      · rw [ite_eq_left h']
        exact hs
      · rw [ite_eq_right h']
        exact S.zero_mem
    have hmemT := h hmem
    have hval := hmemT i0 i0
    rw [singleBlockLin_apply] at hval
    rw [ite_eq_left (show i0 = i0 ∧ i0 = i0 from ⟨rfl, rfl⟩)] at hval
    exact hval
  · intro h f hf i l
    exact h (hf i l)

/-- The linear equivalence between `piSubmodule S` and an `n × n` array of
elements of `S`. -/
noncomputable def piSubmoduleEquiv {n : ℕ} (S : Submodule F X) :
    piSubmodule (F := F) (n := n) S ≃ₗ[F] (Fin n → Fin n → S) where
  toFun f i l := ⟨f.1 i l, f.2 i l⟩
  invFun g := ⟨fun i l => (g i l).1, fun i l => (g i l).2⟩
  left_inv f := by
    apply Subtype.ext
    funext i l
    rfl
  right_inv g := by
    funext i l
    rfl
  map_add' f g := by
    funext i l
    apply Subtype.ext
    rfl
  map_smul' c f := by
    funext i l
    apply Subtype.ext
    rfl

/-- The dimension of `piSubmodule S` is `n^2` times the dimension of `S`. -/
lemma finrank_piSubmodule [FiniteDimensional F X] {n : ℕ} (S : Submodule F X) :
    Module.finrank F (piSubmodule (F := F) (n := n) S) =
      n * n * Module.finrank F S := by
  rw [LinearEquiv.finrank_eq (piSubmoduleEquiv (F := F) (n := n) S)]
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [Nat.mul_assoc]

end PiSubmodule

/-! ## The associator tensor subspace `T(A)` -/

/-- The subspace `T(A)` of `A ⊗ A` spanned by the associator tensors
`(a*b) ⊗ c - a ⊗ (b*c)`. -/
noncomputable def Tspace {A : Type v} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (μ : A →ₗ[F] A →ₗ[F] A) : Submodule F (A ⊗[F] A) :=
  Submodule.span F {t : A ⊗[F] A |
    ∃ a b c : A, t = μ a b ⊗ₜ[F] c - a ⊗ₜ[F] μ b c}

/-- `Z_2` of the multiplicaton bilinear map is the span of zero-product pure tensors. -/
lemma Z2_mulBilin_eq_span {A : Type v} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    Z2 (mulBilin (K := F) (A := A)) =
      Submodule.span F {t : A ⊗[F] A | ∃ x y : A, x * y = 0 ∧ t = x ⊗ₜ[F] y} :=
  Z2Algebra_eq_span (K := F) (A := A)

/-- For an algebra over a field, zero-product balancedness is equivalent to
`T(A) ⊆ Z_2(A)`. -/
lemma isZeroProductBalanced_iff_Tspace_le {A : Type v} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    IsZeroProductBalanced (K := F) (A := A) ↔
      Tspace (F := F) (μ := mulBilin (K := F) (A := A)) ≤
        Z2Algebra (K := F) (A := A) := by
  constructor
  · intro hbal
    rw [Tspace, Submodule.span_le]
    rintro t ⟨a, b, c, rfl⟩
    exact hbal a b c
  · intro hle a b c
    exact hle (Submodule.subset_span ⟨a, b, c, rfl⟩)

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]

open MunnAlg

/-! ## Row and column matrix actions -/

@[simp] lemma rowMul_apply {n : ℕ} (u : Vec n B) (M : Mat n B) (k : Fin n) :
    rowMul u M k = ∑ j : Fin n, u j * M j k := rfl

@[simp] lemma colMul_apply {n : ℕ} (M : Mat n B) (v : Vec n B) (j : Fin n) :
    colMul M v j = ∑ k : Fin n, M j k * v k := rfl

@[simp] lemma rowMul_zero_vec {n : ℕ} (M : Mat n B) :
    rowMul (0 : Vec n B) M = 0 := by
  funext k
  rw [rowMul_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Pi.zero_apply, zero_mul]

@[simp] lemma rowMul_zero_mat {n : ℕ} (u : Vec n B) :
    rowMul u (0 : Mat n B) = 0 := by
  funext k
  rw [rowMul_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Matrix.zero_apply, mul_zero]

@[simp] lemma colMul_zero_mat {n : ℕ} (v : Vec n B) :
    colMul (0 : Mat n B) v = 0 := by
  funext j
  rw [colMul_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.zero_apply, zero_mul]

@[simp] lemma colMul_zero_vec {n : ℕ} (M : Mat n B) :
    colMul M (0 : Vec n B) = 0 := by
  funext j
  rw [colMul_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Pi.zero_apply, mul_zero]

/-- The product of a row-supported matrix and a column-supported matrix has a
single entry given by the sandwich form. -/
lemma rowEmb_mul_colEmb {n : ℕ} {P : Mat n B} (i l : Fin n) (u v : Vec n B) :
    toMat (P := P) ((ofMat (F := F) (P := P) (rowEmb (F := F) i u)) *
      (ofMat (F := F) (P := P) (colEmb (F := F) l v))) =
      matEntry i l (sandwich (F := F) P u v) := by
  rw [mul_toMat, toMat_ofMat, toMat_ofMat]
  funext a b
  rw [Matrix.mul_apply]
  conv_lhs =>
    enter [2, k]
    rw [Matrix.mul_apply]
  simp only [rowEmb_apply, colEmb_apply, matEntry]
  by_cases ha : a = i <;> by_cases hb : b = l <;>
    simp only [ha, hb, ite_true, ite_false, and_true, and_false,
      Finset.sum_const_zero, zero_mul, mul_zero, Finset.sum_mul, sandwich_apply]

/-- The product `X * Y` in the Munn algebra is computed entrywise by the
sandwich form on rows of `X` and columns of `Y`. -/
lemma mulMap_tmul_apply {n : ℕ} {P : Mat n B} (X Y : MunnAlg F B n P) (a b : Fin n) :
    toMat (P := P) (mulMap (K := F) (A := MunnAlg F B n P) (X ⊗ₜ[F] Y)) a b =
      sandwich (F := F) P (rowProj (F := F) a (toMat X))
        (colProj (F := F) b (toMat Y)) := by
  rw [mulMap_tmul, mul_toMat]
  simp only [Matrix.mul_apply, sandwich_apply, rowProj_apply, colProj_apply]
  simp only [Finset.sum_mul]

/-! ## Tensor product decomposition into row-column blocks -/

/-- Applying `TensorProduct.piLeft` to a pure tensor. -/
lemma piLeft_tmul_apply {N : Type*} [AddCommMonoid N] [Module F N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [(i : ι) → AddCommMonoid (M i)] [(i : ι) → Module F (M i)]
    (x : (i : ι) → M i) (y : N) (i : ι) :
    TensorProduct.piLeft F N M (x ⊗ₜ[F] y) i = x i ⊗ₜ[F] y := by
  simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    TensorProduct.comm_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]

/-- Applying `TensorProduct.piRight` to a pure tensor. -/
lemma piRight_tmul_apply {N : Type*} [AddCommMonoid N] [Module F N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [(i : ι) → AddCommMonoid (M i)] [(i : ι) → Module F (M i)]
    (x : N) (y : (i : ι) → M i) (i : ι) :
    TensorProduct.piRight F F N M (x ⊗ₜ[F] y) i = x ⊗ₜ[F] y i := by
  rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]

/-- Row decomposition equivalence `M_n(B) ≃ₗ (Fin n → B^n)`. -/
noncomputable def rowEquiv : Mat n B ≃ₗ[F] (Fin n → Vec n B) where
  toFun X := fun i => rowProj (F := F) i X
  invFun f := fun i j => f i j
  left_inv X := by
    funext i j
    change rowProj (F := F) i X j = X i j
    rw [rowProj_apply]
  right_inv f := by
    funext i j
    change rowProj (F := F) i (show Mat n B from fun a b => f a b) j = f i j
    rw [rowProj_apply]
  map_add' X Y := by
    funext i j
    change X i j + Y i j = (rowProj (F := F) i X) j + (rowProj (F := F) i Y) j
    rw [rowProj_apply, rowProj_apply]
  map_smul' c X := by
    funext i j
    change c • X i j = c • (rowProj (F := F) i X) j
    rw [rowProj_apply]

/-- Column decomposition equivalence `M_n(B) ≃ₗ (Fin n → B^n)` (transposing the
index bookkeeping of the columns). -/
noncomputable def colEquiv : Mat n B ≃ₗ[F] (Fin n → Vec n B) where
  toFun Y := fun l => colProj (F := F) l Y
  invFun f := fun a b => f b a
  left_inv Y := by
    funext a b
    change colProj (F := F) b Y a = Y a b
    rw [colProj_apply]
  right_inv f := by
    funext l k
    change colProj (F := F) l (show Mat n B from fun a b => f b a) k = f l k
    rw [colProj_apply]
  map_add' X Y := by
    funext l k
    change X k l + Y k l = (colProj (F := F) l X) k + (colProj (F := F) l Y) k
    rw [colProj_apply, colProj_apply]
  map_smul' c X := by
    funext l k
    change c • X k l = c • (colProj (F := F) l X) k
    rw [colProj_apply]

@[simp] lemma rowEquiv_apply (X : Mat n B) (i : Fin n) :
    rowEquiv (F := F) X i = rowProj (F := F) i X := rfl

@[simp] lemma colEquiv_apply (Y : Mat n B) (l : Fin n) :
    colEquiv (F := F) Y l = colProj (F := F) l Y := rfl

/-- The tensor square `M_n(B) ⊗ M_n(B)` decomposes as an `n × n` family of
copies of `V ⊗ V`, indexed by (row of first factor, column of second factor). -/
noncomputable def tensorDecomp (F : Type u) (B : Type v) [Field F] [Ring B] [Algebra F B]
    (n : ℕ) :
    Mat n B ⊗[F] Mat n B ≃ₗ[F] (Fin n → Fin n → Vec n B ⊗[F] Vec n B) :=
  (TensorProduct.congr (rowEquiv (F := F) (B := B) (n := n))
      (colEquiv (F := F) (B := B) (n := n))).trans
    ((TensorProduct.piLeft (R := F) (N := (Fin n → Vec n B))
        (M := fun _ : Fin n => Vec n B)).trans
      (LinearEquiv.piCongrRight (fun _ : Fin n =>
        TensorProduct.piRight (R := F) (S := F) (N := Vec n B)
          (M := fun _ : Fin n => Vec n B))))

@[simp] lemma tensorDecomp_tmul_apply {n : ℕ} (X Y : Mat n B) (i l : Fin n) :
    tensorDecomp (F := F) (B := B) n (X ⊗ₜ[F] Y) i l =
      rowProj (F := F) i X ⊗ₜ[F] colProj (F := F) l Y := by
  simp only [tensorDecomp, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    TensorProduct.congr_tmul]
  rw [piLeft_tmul_apply, piRight_tmul_apply, rowEquiv_apply, colEquiv_apply]

/-! ## The block diagonal action of the Munn multiplication -/

/-- The identity linear equivalence between the Munn algebra type synonym and
its matrix carrier. -/
noncomputable def munnMatEquiv {n : ℕ} (P : Mat n B) :
    MunnAlg F B n P ≃ₗ[F] Mat n B where
  toFun := toMat (F := F) (P := P)
  invFun := ofMat (F := F) (P := P)
  left_inv X := ofMat_toMat (F := F) (P := P) X
  right_inv M := toMat_ofMat (F := F) (P := P) M
  map_add' X Y := toMat_add (F := F) (P := P) X Y
  map_smul' c X := toMat_smul (F := F) (P := P) c X

@[simp] lemma munnMatEquiv_apply {n : ℕ} (P : Mat n B) (X : MunnAlg F B n P) :
    (munnMatEquiv (F := F) (P := P) X : Mat n B) = toMat X := rfl

/-- The tensor-square decomposition for the Munn algebra carrier. -/
noncomputable def tensorDecompMunn {n : ℕ} (P : Mat n B) :
    MunnAlg F B n P ⊗[F] MunnAlg F B n P ≃ₗ[F]
      (Fin n → Fin n → Vec n B ⊗[F] Vec n B) :=
  (TensorProduct.congr (munnMatEquiv (F := F) (P := P))
      (munnMatEquiv (F := F) (P := P))).trans
    (tensorDecomp (F := F) (B := B) n)

@[simp] lemma tensorDecompMunn_tmul_apply {n : ℕ} (P : Mat n B)
    (X Y : MunnAlg F B n P) (i l : Fin n) :
    tensorDecompMunn (F := F) P (X ⊗ₜ[F] Y) i l =
      rowProj (F := F) i (toMat X) ⊗ₜ[F] colProj (F := F) l (toMat Y) := by
  simp only [tensorDecompMunn, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    munnMatEquiv_apply, tensorDecomp_tmul_apply]

/-- The linear map underlying the tensor-square decomposition, kept as an
explicit `LinearMap` to avoid coercion friction. -/
noncomputable def td {n : ℕ} (P : Mat n B) :
    MunnAlg F B n P ⊗[F] MunnAlg F B n P →ₗ[F]
      (Fin n → Fin n → Vec n B ⊗[F] Vec n B) :=
  (tensorDecompMunn (F := F) P).toLinearMap

@[simp] lemma td_tmul_apply {n : ℕ} (P : Mat n B)
    (X Y : MunnAlg F B n P) (i l : Fin n) :
    td (F := F) P (X ⊗ₜ[F] Y) i l =
      rowProj (F := F) i (toMat X) ⊗ₜ[F] colProj (F := F) l (toMat Y) :=
  tensorDecompMunn_tmul_apply (F := F) (P := P) X Y i l

/-- The componentwise sandwich map on the `n × n` blocks of `V ⊗ V`. -/
noncomputable def blockLin {n : ℕ} (P : Mat n B) :
    (Fin n → Fin n → Vec n B ⊗[F] Vec n B) →ₗ[F] Mat n B where
  toFun f i l := sandwichLin (F := F) P (f i l)
  map_add' f g := by
    funext i l
    change sandwichLin (F := F) P (f i l + g i l) =
      sandwichLin (F := F) P (f i l) + sandwichLin (F := F) P (g i l)
    rw [map_add]
  map_smul' c f := by
    funext i l
    change sandwichLin (F := F) P (c • f i l) = c • sandwichLin (F := F) P (f i l)
    rw [map_smul]

@[simp] lemma blockLin_apply {n : ℕ} (P : Mat n B)
    (f : Fin n → Fin n → Vec n B ⊗[F] Vec n B) (i l : Fin n) :
    blockLin (F := F) P f i l = sandwichLin (F := F) P (f i l) := rfl

/-- The row-column block identity: for `t : M(B,P) ⊗ M(B,P)`, the matrix
`mulMap t` has `(i,l)`-entry `sandwichLin P (tensorDecompMunn P t i l)`. -/
lemma mulMap_eq_blockLin {n : ℕ} (P : Mat n B)
    (t : MunnAlg F B n P ⊗[F] MunnAlg F B n P) :
    toMat (P := P) (mulMap (K := F) (A := MunnAlg F B n P) t) =
      blockLin (F := F) P (tensorDecompMunn (F := F) P t) := by
  induction t using TensorProduct.inductionOn with
  | tmul X Y =>
    funext i l
    rw [blockLin_apply, tensorDecompMunn_tmul_apply, sandwichLin_tmul, mulMap_tmul_apply]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, toMat_add, ih₁, ih₂]

/-! ## The two-sided ideal generated by the entries of `P` -/

/-- The vector with a single entry `a` in coordinate `i`. -/
def singleVec {n : ℕ} (i : Fin n) (a : B) : Vec n B :=
  fun j => if j = i then a else 0

@[simp] lemma singleVec_apply {n : ℕ} (i : Fin n) (a : B) (j : Fin n) :
    singleVec i a j = if j = i then a else 0 := rfl

/-- The sandwich form on two coordinate vectors is a two-sided multiple of a
single entry of `P`. -/
lemma sandwich_singleVec {n : ℕ} (P : Mat n B) (j k : Fin n) (a c : B) :
    sandwich (F := F) P (singleVec j a) (singleVec k c) = a * P j k * c := by
  simp only [sandwich_apply, singleVec_apply]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro j' _ hj'
      rw [ite_eq_right hj']
      simp only [zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right hk']
    simp only [mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The two-sided ideal generated by the entries of `P`, as an `F`-subspace of
`B`: the span of all elements `a * P_{jk} * c`. -/
def entryIdeal {n : ℕ} (P : Mat n B) : Submodule F B :=
  Submodule.span F {z : B | ∃ (j k : Fin n) (a c : B), z = a * P j k * c}

/-- Every value of the sandwich form lies in the ideal generated by the entries of `P`. -/
lemma sandwich_mem_entryIdeal {n : ℕ} (P : Mat n B) (u v : Vec n B) :
    sandwich (F := F) P u v ∈ entryIdeal (F := F) P := by
  rw [sandwich_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨j, k, u j, v k, rfl⟩

/-- Every entry of `P` belongs to `entryIdeal P`. -/
lemma entry_mem_entryIdeal {n : ℕ} (P : Mat n B) (j k : Fin n) :
    P j k ∈ entryIdeal (F := F) P := by
  rw [entryIdeal]
  apply Submodule.subset_span
  refine ⟨j, k, 1, 1, ?_⟩
  rw [one_mul, mul_one]

/-- `entryIdeal P` is closed under left multiplication by elements of `B`. -/
lemma entryIdeal_mul_mem_left {n : ℕ} (P : Mat n B) {z : B}
    (hz : z ∈ entryIdeal (F := F) P) (b : B) :
    b * z ∈ entryIdeal (F := F) P := by
  rw [entryIdeal] at hz ⊢
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨j, k, a, c, rfl⟩
    apply Submodule.subset_span
    refine ⟨j, k, b * a, c, ?_⟩
    simp only [mul_assoc]
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [mul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul t x _ ih =>
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem _ t ih

/-- `entryIdeal P` is closed under right multiplication by elements of `B`. -/
lemma entryIdeal_mul_mem_right {n : ℕ} (P : Mat n B) {z : B}
    (hz : z ∈ entryIdeal (F := F) P) (b : B) :
    z * b ∈ entryIdeal (F := F) P := by
  rw [entryIdeal] at hz ⊢
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨j, k, a, c, rfl⟩
    apply Submodule.subset_span
    refine ⟨j, k, a, c * b, ?_⟩
    simp only [mul_assoc]
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [add_mul]
    exact Submodule.add_mem _ ihx ihy
  | smul t x _ ih =>
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ t ih

/-- `entryIdeal P` is the smallest `F`-subspace containing the entries of `P`
and closed under left and right multiplication by `B`. -/
lemma entryIdeal_le {n : ℕ} (P : Mat n B) {S : Submodule F B}
    (hentries : ∀ j k : Fin n, P j k ∈ S)
    (hmulleft : ∀ b z : B, z ∈ S → b * z ∈ S)
    (hmulright : ∀ b z : B, z ∈ S → z * b ∈ S) :
    entryIdeal (F := F) P ≤ S := by
  rw [entryIdeal, Submodule.span_le]
  rintro z ⟨j, k, a, c, rfl⟩
  exact hmulright c (a * P j k) (hmulleft a (P j k) (hentries j k))

/-- The image of `\widetilde F_P` is the two-sided ideal generated by the
entries of `P`. -/
lemma range_sandwichLin_eq_entryIdeal {n : ℕ} (P : Mat n B) :
    LinearMap.range (sandwichLin (F := F) P) = entryIdeal (F := F) P := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      rw [sandwichLin_tmul]
      exact sandwich_mem_entryIdeal (F := F) P u v
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
  · rw [entryIdeal, Submodule.span_le]
    rintro z ⟨j, k, a, c, rfl⟩
    have hmem : sandwichLin (F := F) P (singleVec j a ⊗ₜ[F] singleVec k c) =
        a * P j k * c := by
      rw [sandwichLin_tmul, sandwich_singleVec]
    rw [← hmem]
    exact LinearMap.mem_range.mpr ⟨singleVec j a ⊗ₜ[F] singleVec k c, rfl⟩

/-! ## Rows and columns of products -/

lemma rowProj_mul {n : ℕ} (i : Fin n) (M N : Mat n B) :
    rowProj (F := F) i (M * N) = rowMul (rowProj (F := F) i M) N := by
  funext k
  rw [rowProj_apply, Matrix.mul_apply, rowMul_apply]
  simp only [rowProj_apply]

/-- The `l`-th column of a matrix product is the column action of the first factor on the `l`-th column of the second. -/
lemma colProj_mul {n : ℕ} (l : Fin n) (M N : Mat n B) :
    colProj (F := F) l (M * N) = colMul M (colProj (F := F) l N) := by
  funext k
  rw [colProj_apply, Matrix.mul_apply, colMul_apply]
  simp only [colProj_apply]

/-- Column multiplication by a product is the composite of the two column multiplications. -/
lemma colMul_mul {n : ℕ} (M N : Mat n B) (v : Vec n B) :
    colMul (M * N) v = colMul M (colMul N v) := by
  funext k
  simp only [colMul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]

/-- The `i`-th row of a Munn product is `rowMul (rowMul (row i X) P) Y`. -/
lemma rowProj_munnMul {n : ℕ} (P : Mat n B) (X Y : MunnAlg F B n P) (i : Fin n) :
    rowProj (F := F) i (toMat (P := P) (X * Y)) =
      rowMul (rowMul (rowProj (F := F) i (toMat X)) P) (toMat Y) := by
  rw [mul_toMat]
  rw [rowProj_mul (F := F) i (toMat X * P) (toMat Y)]
  rw [rowProj_mul (F := F) i (toMat X) P]

/-- The `l`-th column of a Munn product is `colMul Y (colMul P (col l Z))`. -/
lemma colProj_munnMul {n : ℕ} (P : Mat n B) (Y Z : MunnAlg F B n P) (l : Fin n) :
    colProj (F := F) l (toMat (P := P) (Y * Z)) =
      colMul (toMat Y) (colMul P (colProj (F := F) l (toMat Z))) := by
  rw [mul_toMat]
  rw [colProj_mul (F := F) l (toMat Y * P) (toMat Z)]
  rw [colMul_mul (toMat Y) P]

/-! ## The matrix ideal submodule of the Munn algebra -/

/-- The submodule `M_n(I)` of matrices all of whose entries lie in `S`,
inside the Munn algebra carrier. -/
def matrixIdealMunn {n : ℕ} (P : Mat n B) (S : Submodule F B) :
    Submodule F (MunnAlg F B n P) where
  carrier := {X | ∀ i l, toMat (P := P) X i l ∈ S}
  add_mem' := by
    intro X Y hX hY i l
    rw [toMat_add, Matrix.add_apply]
    exact S.add_mem (hX i l) (hY i l)
  zero_mem' := by
    intro i l
    rw [toMat_zero]
    exact S.zero_mem
  smul_mem' := by
    intro c X hX i l
    rw [toMat_smul, Matrix.smul_apply]
    exact S.smul_mem c (hX i l)

@[simp] lemma mem_matrixIdealMunn {n : ℕ} {P : Mat n B} {S : Submodule F B}
    {X : MunnAlg F B n P} :
    X ∈ matrixIdealMunn (F := F) P S ↔ ∀ i l, toMat (P := P) X i l ∈ S := Iff.rfl

/-- `M_n(S)` is linearly equivalent to an `n × n` array of elements of `S`. -/
noncomputable def matrixIdealMunnEquiv {n : ℕ} (P : Mat n B) (S : Submodule F B) :
    matrixIdealMunn (F := F) P S ≃ₗ[F] (Fin n → Fin n → S) where
  toFun X i l := ⟨toMat (P := P) X.1 i l, X.2 i l⟩
  invFun g := ⟨ofMat (F := F) (P := P) (fun i l => (g i l).1),
    fun i l => (g i l).2⟩
  left_inv X := by
    apply Subtype.ext
    funext i l
    rfl
  right_inv g := by
    funext i l
    rfl
  map_add' X Y := by
    funext i l
    apply Subtype.ext
    rfl
  map_smul' c X := by
    funext i l
    apply Subtype.ext
    rfl

/-- The dimension of `M_n(S)` inside the Munn algebra is `n^2 dim S`. -/
lemma finrank_matrixIdealMunn [FiniteDimensional F B] {n : ℕ} (P : Mat n B)
    (S : Submodule F B) :
    Module.finrank F (matrixIdealMunn (F := F) P S) =
      n * n * Module.finrank F S := by
  rw [LinearEquiv.finrank_eq (matrixIdealMunnEquiv (F := F) (P := P) S)]
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [Nat.mul_assoc]

/-! ## Kernel and image identifications -/

lemma ker_blockLin {n : ℕ} (P : Mat n B) :
    LinearMap.ker (blockLin (F := F) P) =
      piSubmodule (F := F) (n := n) (LinearMap.ker (sandwichLin (F := F) P)) := by
  ext f
  constructor
  · intro hf i l
    have h0 : blockLin (F := F) P f = 0 := LinearMap.mem_ker.mp hf
    have h := congr_fun (congr_fun h0 i) l
    change sandwichLin (F := F) P (f i l) = 0 at h
    exact LinearMap.mem_ker.mpr h
  · intro hf
    rw [LinearMap.mem_ker]
    funext i l
    change sandwichLin (F := F) P (f i l) = 0
    exact LinearMap.mem_ker.mp (hf i l)

/-- Under the block decomposition, the kernel of the Munn multiplication map corresponds to the kernel of `blockLin P`. -/
lemma map_ker_mulMap {n : ℕ} (P : Mat n B) :
    Submodule.map (td (F := F) P)
        (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) =
      LinearMap.ker (blockLin (F := F) P) := by
  ext f
  constructor
  · intro hf
    rw [Submodule.mem_map] at hf
    rcases hf with ⟨t, ht, rfl⟩
    have h := mulMap_eq_blockLin (F := F) (P := P) t
    rw [LinearMap.mem_ker.mp ht] at h
    rw [toMat_zero] at h
    exact LinearMap.mem_ker.mpr h.symm
  · intro hf
    let t : MunnAlg F B n P ⊗[F] MunnAlg F B n P :=
      (tensorDecompMunn (F := F) P).symm f
    have hfe : tensorDecompMunn (F := F) P t = f :=
      LinearEquiv.apply_symm_apply (tensorDecompMunn (F := F) P) f
    have htker : t ∈ LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)) := by
      rw [LinearMap.mem_ker]
      apply toMat_injective
      rw [mulMap_eq_blockLin (F := F) (P := P) t, hfe, LinearMap.mem_ker.mp hf, toMat_zero]
    exact Submodule.mem_map.mpr ⟨t, htker, hfe⟩

/-- The range of `blockLin P` is the product of the ranges of the sandwich linearization. -/
lemma range_blockLin {n : ℕ} (P : Mat n B) :
    LinearMap.range (blockLin (F := F) P) =
      piSubmodule (F := F) (n := n)
        (LinearMap.range (sandwichLin (F := F) P)) := by
  ext g
  constructor
  · intro hg
    rcases hg with ⟨f, rfl⟩
    intro i l
    rw [blockLin_apply]
    exact LinearMap.mem_range.mpr ⟨f i l, rfl⟩
  · intro hg
    change ∀ i l, g i l ∈ LinearMap.range (sandwichLin (F := F) P) at hg
    let f : Fin n → Fin n → Vec n B ⊗[F] Vec n B :=
      fun i l => Classical.choose (hg i l)
    have hf : ∀ i l, sandwichLin (F := F) P (f i l) = g i l :=
      fun i l => Classical.choose_spec (hg i l)
    refine ⟨f, ?_⟩
    funext i l
    rw [blockLin_apply, hf i l]

/-- The image of the Munn multiplication map is the matrix ideal `M_n(I(P))`. -/
lemma range_mulMap_eq_matrixIdealMunn {n : ℕ} (P : Mat n B) :
    LinearMap.range (mulMap (K := F) (A := MunnAlg F B n P)) =
      matrixIdealMunn (F := F) P (entryIdeal (F := F) P) := by
  ext X
  constructor
  · intro hX
    rcases hX with ⟨t, rfl⟩
    intro i l
    have h := mulMap_eq_blockLin (F := F) (P := P) t
    have hentry : toMat (P := P) (mulMap (K := F) (A := MunnAlg F B n P) t) i l =
        sandwichLin (F := F) P (tensorDecompMunn (F := F) P t i l) := by
      rw [h, blockLin_apply]
    rw [hentry, ← range_sandwichLin_eq_entryIdeal]
    exact LinearMap.mem_range.mpr ⟨tensorDecompMunn (F := F) P t i l, rfl⟩
  · intro hX
    change ∀ i l, toMat (P := P) X i l ∈ entryIdeal (F := F) P at hX
    let f : Fin n → Fin n → Vec n B ⊗[F] Vec n B := fun i l =>
      Classical.choose (show toMat (P := P) X i l ∈
        LinearMap.range (sandwichLin (F := F) P) from by
          rw [range_sandwichLin_eq_entryIdeal]
          exact hX i l)
    have hf : ∀ i l, sandwichLin (F := F) P (f i l) = toMat (P := P) X i l :=
      fun i l => Classical.choose_spec (show toMat (P := P) X i l ∈
        LinearMap.range (sandwichLin (F := F) P) from by
          rw [range_sandwichLin_eq_entryIdeal]
          exact hX i l)
    let t : MunnAlg F B n P ⊗[F] MunnAlg F B n P :=
      (tensorDecompMunn (F := F) P).symm f
    refine ⟨t, ?_⟩
    apply toMat_injective
    funext i l
    calc toMat (P := P) (mulMap (K := F) (A := MunnAlg F B n P) t) i l
        = blockLin (F := F) P (tensorDecompMunn (F := F) P t) i l := by
          rw [mulMap_eq_blockLin]
      _ = sandwichLin (F := F) P (f i l) := by
          rw [LinearEquiv.apply_symm_apply, blockLin_apply]
      _ = toMat (P := P) X i l := hf i l

/-! ## The zero-product and associator subspaces under the block decomposition -/

lemma matEntry_zero {n : ℕ} (i l : Fin n) :
    matEntry i l (0 : B) = (0 : Mat n B) := by
  funext a b
  by_cases h : a = i ∧ b = l
  · rw [matEntry, ite_eq_left h, Matrix.zero_apply]
  · rw [matEntry, ite_eq_right h, Matrix.zero_apply]

/-- A zero Munn product makes every row-column sandwich value vanish. -/
lemma sandwich_row_col_eq_zero {n : ℕ} {P : Mat n B} {X Y : MunnAlg F B n P}
    (hXY : X * Y = 0) (i l : Fin n) :
    sandwich (F := F) P (rowProj (F := F) i (toMat X))
      (colProj (F := F) l (toMat Y)) = 0 := by
  have h' := mulMap_tmul_apply (F := F) (P := P) X Y i l
  rw [mulMap_tmul, hXY] at h'
  rw [toMat_zero, Matrix.zero_apply] at h'
  exact h'.symm

/-- Comparing the top-left row and column with `rowEmb` and `colEmb`. -/
lemma rowEmb_colEmb_tmul {n : ℕ} {P : Mat n B} (i l : Fin n) (u v : Vec n B)
    (huv : sandwich (F := F) P u v = 0) :
    (ofMat (F := F) (P := P) (rowEmb (F := F) i u)) *
      (ofMat (F := F) (P := P) (colEmb (F := F) l v)) = 0 := by
  apply toMat_injective
  rw [toMat_zero, rowEmb_mul_colEmb (F := F) (P := P) i l u v, huv, matEntry_zero]

/-- The block decomposition of a row-embedding/column-embedding tensor is a single-block tensor. -/
lemma tensorDecompMunn_rowEmb_colEmb {n : ℕ} {P : Mat n B} (i l : Fin n)
    (u v : Vec n B) :
    tensorDecompMunn (F := F) P
        ((ofMat (F := F) (P := P) (rowEmb (F := F) i u)) ⊗ₜ[F]
          (ofMat (F := F) (P := P) (colEmb (F := F) l v))) =
      singleBlockLin (F := F) i l (u ⊗ₜ[F] v) := by
  funext a b
  rw [tensorDecompMunn_tmul_apply, singleBlockLin_apply]
  simp only [toMat_ofMat, rowProj_rowEmb, colProj_colEmb]
  by_cases ha : a = i <;> by_cases hb : b = l <;>
    simp only [ha, hb, ite_true, ite_false, and_true, and_false,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]

/-- The block decomposition of a Munn associator tensor is given componentwise by the tensors defining `T(F_P)`. -/
lemma tensorDecompMunn_Tgen {n : ℕ} {P : Mat n B}
    (X Y Z : MunnAlg F B n P) :
    tensorDecompMunn (F := F) P
        ((X * Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (Y * Z)) =
      fun i l =>
        rowMul (rowMul (rowProj (F := F) i (toMat X)) P) (toMat Y) ⊗ₜ[F]
            colProj (F := F) l (toMat Z) -
          rowProj (F := F) i (toMat X) ⊗ₜ[F]
            colMul (toMat Y) (colMul P (colProj (F := F) l (toMat Z))) := by
  funext i l
  simp only [map_sub, Pi.sub_apply]
  rw [tensorDecompMunn_tmul_apply, tensorDecompMunn_tmul_apply]
  rw [rowProj_munnMul, colProj_munnMul]

@[simp] lemma td_Tgen {n : ℕ} (P : Mat n B)
    (X Y Z : MunnAlg F B n P) :
    td (F := F) P ((X * Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (Y * Z)) =
      fun i l =>
        rowMul (rowMul (rowProj (F := F) i (toMat X)) P) (toMat Y) ⊗ₜ[F]
            colProj (F := F) l (toMat Z) -
          rowProj (F := F) i (toMat X) ⊗ₜ[F]
            colMul (toMat Y) (colMul P (colProj (F := F) l (toMat Z))) :=
  tensorDecompMunn_Tgen (F := F) (P := P) X Y Z

/-- Under the block decomposition, `Z_2(A)` corresponds to the product of `n^2` copies of `Z_2(F_P)`. -/
lemma map_Z2Algebra {n : ℕ} (P : Mat n B) :
    Submodule.map (td (F := F) P)
        (Z2 (mulBilin (K := F) (A := MunnAlg F B n P))) =
      piSubmodule (F := F) (n := n) (Z2Sand (F := F) P) := by
  apply le_antisymm
  · rw [Z2_mulBilin_eq_span, Submodule.map_span, Submodule.span_le]
    rintro f ⟨t, ht, rfl⟩
    rcases ht with ⟨X, Y, hXY, rfl⟩
    intro i l
    change td (F := F) P (X ⊗ₜ[F] Y) i l ∈ Z2Sand (F := F) P
    rw [td_tmul_apply]
    exact tmul_mem_Z2Sand (F := F) P (sandwich_row_col_eq_zero hXY i l)
  · intro f hf
    change ∀ i l, f i l ∈ Z2Sand (F := F) P at hf
    rw [sum_singleBlock (F := F) f]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    have hsingle : ∀ s ∈ Z2Sand (F := F) P,
        singleBlockLin (F := F) i l s ∈
          Submodule.map (td (F := F) P)
            (Z2 (mulBilin (K := F) (A := MunnAlg F B n P))) := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        rcases hs with ⟨u, v, huv, rfl⟩
        refine Submodule.mem_map.mpr ⟨
          (ofMat (F := F) (P := P) (rowEmb (F := F) i u)) ⊗ₜ[F]
            (ofMat (F := F) (P := P) (colEmb (F := F) l v)),
          ?_, ?_⟩
        · apply tmul_mem_Z2
          exact rowEmb_colEmb_tmul (F := F) (P := P) i l u v huv
        · exact tensorDecompMunn_rowEmb_colEmb (F := F) (P := P) i l u v
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
      | smul c x _ ih =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ih
    exact hsingle (f i l) (hf i l)

/-- Under the block decomposition, `T(A)` corresponds to the product of `n^2` copies of `T(F_P)`. -/
lemma map_TAlgebra {n : ℕ} (P : Mat n B) :
    Submodule.map (td (F := F) P)
        (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P))) =
      piSubmodule (F := F) (n := n) (TSand (F := F) P) := by
  apply le_antisymm
  · rw [Tspace, Submodule.map_span, Submodule.span_le]
    rintro f ⟨t, ht, rfl⟩
    rcases ht with ⟨X, Y, Z, rfl⟩
    intro i l
    change td (F := F) P ((X * Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (Y * Z)) i l ∈ TSand (F := F) P
    rw [td_Tgen (F := F) (P := P) X Y Z]
    exact Submodule.subset_span
      ⟨rowProj (F := F) i (toMat X), colProj (F := F) l (toMat Z), toMat Y, rfl⟩
  · intro f hf
    change ∀ i l, f i l ∈ TSand (F := F) P at hf
    rw [sum_singleBlock (F := F) f]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    have hsingle : ∀ s ∈ TSand (F := F) P,
        singleBlockLin (F := F) i l s ∈
          Submodule.map (td (F := F) P)
            (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P))) := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        rcases hs with ⟨u, v, Y, rfl⟩
        let X : MunnAlg F B n P := ofMat (F := F) (P := P) (rowEmb (F := F) i u)
        let Z : MunnAlg F B n P := ofMat (F := F) (P := P) (colEmb (F := F) l v)
        let Ym : MunnAlg F B n P := ofMat (F := F) (P := P) Y
        have hgen : (X * Ym) ⊗ₜ[F] Z - X ⊗ₜ[F] (Ym * Z) ∈
            Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P)) :=
          Submodule.subset_span ⟨X, Ym, Z, rfl⟩
        refine Submodule.mem_map.mpr ⟨(X * Ym) ⊗ₜ[F] Z - X ⊗ₜ[F] (Ym * Z), hgen, ?_⟩
        funext a b
        rw [td_Tgen (F := F) (P := P) X Ym Z]
        simp only [singleBlockLin_apply]
        -- Unfold X, Z, Ym as row/col embeddings
        change (rowMul (rowMul (rowProj (F := F) a
              (toMat (ofMat (F := F) (P := P) (rowEmb (F := F) i u)))) P)
              (toMat (ofMat (F := F) (P := P) Y)) ⊗ₜ[F]
            colProj (F := F) b
              (toMat (ofMat (F := F) (P := P) (colEmb (F := F) l v))) -
          rowProj (F := F) a
              (toMat (ofMat (F := F) (P := P) (rowEmb (F := F) i u))) ⊗ₜ[F]
            colMul (toMat (ofMat (F := F) (P := P) Y))
              (colMul P (colProj (F := F) b
                (toMat (ofMat (F := F) (P := P) (colEmb (F := F) l v)))))) =
          (if a = i ∧ b = l then
            rowMul (rowMul u P) Y ⊗ₜ[F] v - u ⊗ₜ[F] colMul Y (colMul P v)
          else 0)
        simp only [toMat_ofMat, rowProj_rowEmb, colProj_colEmb]
        by_cases ha : a = i <;> by_cases hb : b = l <;>
          simp only [ha, hb, ite_true, ite_false, and_true, and_false,
            TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero,
            rowMul_zero_vec, colMul_zero_vec]
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
      | smul c x _ ih =>
        rw [map_smul]
        exact Submodule.smul_mem _ c ih
    exact hsingle (f i l) (hf i l)

/-! ## The reduction theorems -/

lemma td_injective {n : ℕ} (P : Mat n B) :
    Function.Injective (td (F := F) P) := by
  intro a b h
  exact (tensorDecompMunn (F := F) P).injective h

/-- An injective linear map reflects inclusion of submodules. -/
lemma map_le_map_iff_of_injective {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (hf : Function.Injective f)
    {S T : Submodule F M} :
    Submodule.map f S ≤ Submodule.map f T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hmem : f x ∈ Submodule.map f T :=
      h (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    rcases Submodule.mem_map.mp hmem with ⟨y, hy, hxy⟩
    have hyx : y = x := hf hxy
    rw [← hyx]
    exact hy
  · intro h
    exact Submodule.map_mono h

/-- An injective linear map reflects equality of submodules. -/
lemma map_eq_map_iff_of_injective {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (hf : Function.Injective f)
    {S T : Submodule F M} :
    Submodule.map f S = Submodule.map f T ↔ S = T := by
  constructor
  · intro h
    apply le_antisymm
    · exact (map_le_map_iff_of_injective f hf).mp (le_of_eq h)
    · exact (map_le_map_iff_of_injective f hf).mp (ge_of_eq h)
  · intro h
    rw [h]

/-- Theorem `thm:reduction`: `M(B,P)` is zero product determined exactly when
`ker \widetilde F_P = Z_2(F_P)`. -/
theorem paper_thm_reduction {n : ℕ} (hn : 1 ≤ n) (P : Mat n B) :
    IsZPDAlgebra (K := F) (A := MunnAlg F B n P) ↔
      LinearMap.ker (sandwichLin (F := F) P) = Z2Sand (F := F) P := by
  have hzpd : IsZPDAlgebra (K := F) (A := MunnAlg F B n P) ↔
      LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)) =
        Z2 (mulBilin (K := F) (A := MunnAlg F B n P)) := by
    change IsZPD (mulBilin (K := F) (A := MunnAlg F B n P)) ↔ _
    rw [isZPD_iff_ker_eq, tensorMul_mulBilin_eq_mulMap]
  rw [hzpd]
  -- Under the tensor block decomposition, `ker mulMap = Z_2(A)` is equivalent
  -- to `ker sandwichLin = Z_2(F_P)`.
  constructor
  · intro h
    -- Map the equality of kernels to the block decomposition, then read it
    -- componentwise using `piSubmodule_le_iff`.
    have hmap : LinearMap.ker (blockLin (F := F) P) =
        piSubmodule (F := F) (n := n) (Z2Sand (F := F) P) := by
      rw [← map_ker_mulMap (F := F) (P := P), h, map_Z2Algebra]
    rw [ker_blockLin] at hmap
    apply le_antisymm
    · exact (piSubmodule_le_iff (F := F) (n := n) hn).mp (le_of_eq hmap)
    · exact (piSubmodule_le_iff (F := F) (n := n) hn).mp (ge_of_eq hmap)
  · intro h
    -- Conversely, map the componentwise equality back through `td`.
    have hmap : Submodule.map (td (F := F) P)
          (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) =
        Submodule.map (td (F := F) P)
          (Z2 (mulBilin (K := F) (A := MunnAlg F B n P))) := by
      rw [map_ker_mulMap, ker_blockLin, h, map_Z2Algebra]
    exact (map_eq_map_iff_of_injective (td (F := F) P)
      (td_injective (F := F) P)).mp hmap

/-- Theorem `thm:zpb-reduction`: `M(B,P)` is zero-product balanced exactly when
`T(F_P) ⊆ Z_2(F_P)`. -/
theorem paper_thm_zpb_reduction {n : ℕ} (hn : 1 ≤ n) (P : Mat n B) :
    IsZeroProductBalanced (K := F) (A := MunnAlg F B n P) ↔
      TSand (F := F) P ≤ Z2Sand (F := F) P := by
  rw [isZeroProductBalanced_iff_Tspace_le]
  change Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P)) ≤
      Z2 (mulBilin (K := F) (A := MunnAlg F B n P)) ↔
    TSand (F := F) P ≤ Z2Sand (F := F) P
  -- Transport both subspaces along the block decomposition; inclusion is
  -- tested componentwise.
  have hinj : Function.Injective (td (F := F) P) := td_injective (F := F) P
  rw [← map_le_map_iff_of_injective (td (F := F) P) hinj]
  rw [map_TAlgebra, map_Z2Algebra]
  exact piSubmodule_le_iff (F := F) (n := n) hn

/-! ## Exact dimension formulas -/

lemma finrank_vec [FiniteDimensional F B] (n : ℕ) :
    Module.finrank F (Vec n B) = n * Module.finrank F B := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]

/-- The dimension of `V ⊗ V` is the square of the dimension of `V`. -/
lemma finrank_tensorVec [FiniteDimensional F B] (n : ℕ) :
    Module.finrank F (Vec n B ⊗[F] Vec n B) =
      Module.finrank F (Vec n B) * Module.finrank F (Vec n B) := by
  rw [Module.finrank_tensorProduct (R := F) (S := F) (M := Vec n B) (M' := Vec n B)]

/-- The dimension of `M(B,P)` is `n^2 dim B`. -/
lemma finrank_munnAlg [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (MunnAlg F B n P) = n ^ 2 * Module.finrank F B := by
  rw [LinearEquiv.finrank_eq ((munnMatEquiv (F := F) (P := P)).trans
    (rowEquiv (F := F) (B := B) (n := n)))]
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, pow_two]
  rw [Nat.mul_assoc]

/-- `Z_2(F_P)` is contained in the kernel of `\widetilde F_P`. -/
lemma Z2Sand_le_ker_sandwichLin {n : ℕ} (P : Mat n B) :
    Z2Sand (F := F) P ≤ LinearMap.ker (sandwichLin (F := F) P) := by
  rw [Z2Sand, Submodule.span_le]
  rintro t ⟨u, v, huv, rfl⟩
  change sandwichLin (F := F) P (u ⊗ₜ[F] v) = 0
  rw [sandwichLin_tmul]
  exact huv

/-- Rank-nullity gives `dim ker \widetilde F_P = (n dim B)^2 - dim I(P)`. -/
lemma finrank_ker_sandwichLin [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) =
      (n * Module.finrank F B) ^ 2 - Module.finrank F (entryIdeal (F := F) P) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (sandwichLin (F := F) P)
  rw [range_sandwichLin_eq_entryIdeal, finrank_tensorVec, finrank_vec] at hsum
  rw [pow_two]
  exact Nat.eq_sub_of_add_eq' hsum

/-- The kernel of `mulMap` has dimension `n^2` times the kernel dimension of `\widetilde F_P`. -/
lemma finrank_ker_mulMap [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) =
      n * n * Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) := by
  rw [← LinearEquiv.finrank_map_eq (tensorDecompMunn (F := F) P)
    (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)))]
  change Module.finrank F (Submodule.map (td (F := F) P)
      (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)))) = _
  rw [map_ker_mulMap, ker_blockLin]
  exact finrank_piSubmodule (F := F) (n := n) (LinearMap.ker (sandwichLin (F := F) P))

/-- The image of `mulMap` has dimension `n^2 dim I(P)`. -/
lemma finrank_range_mulMap [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (LinearMap.range (mulMap (K := F) (A := MunnAlg F B n P))) =
      n * n * Module.finrank F (entryIdeal (F := F) P) := by
  rw [range_mulMap_eq_matrixIdealMunn]
  exact finrank_matrixIdealMunn (F := F) P (entryIdeal (F := F) P)

/-- The dimension of `Z_2(A)` is `n^2` times the dimension of `Z_2(F_P)`. -/
lemma finrank_Z2Algebra [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (Z2Algebra (K := F) (A := MunnAlg F B n P)) =
      n * n * Module.finrank F (Z2Sand (F := F) P) := by
  change Module.finrank F (Z2 (mulBilin (K := F) (A := MunnAlg F B n P))) = _
  rw [← LinearEquiv.finrank_map_eq (tensorDecompMunn (F := F) P)
    (Z2 (mulBilin (K := F) (A := MunnAlg F B n P)))]
  change Module.finrank F (Submodule.map (td (F := F) P)
      (Z2 (mulBilin (K := F) (A := MunnAlg F B n P)))) = _
  rw [map_Z2Algebra]
  exact finrank_piSubmodule (F := F) (n := n) (Z2Sand (F := F) P)

/-- The dimension of `T(A)` is `n^2` times the dimension of `T(F_P)`. -/
lemma finrank_TAlgebra [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P))) =
      n * n * Module.finrank F (TSand (F := F) P) := by
  rw [← LinearEquiv.finrank_map_eq (tensorDecompMunn (F := F) P)
    (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P)))]
  change Module.finrank F (Submodule.map (td (F := F) P)
      (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P)))) = _
  rw [map_TAlgebra]
  exact finrank_piSubmodule (F := F) (n := n) (TSand (F := F) P)

/-! ## Witness lifting: auxiliary linear maps -/

/-- The identity linear map from the Munn algebra carrier to matrices. -/
noncomputable def toMatLin {n : ℕ} (P : Mat n B) :
    MunnAlg F B n P →ₗ[F] Mat n B where
  toFun := toMat (P := P)
  map_add' X Y := toMat_add (F := F) (P := P) X Y
  map_smul' c X := toMat_smul (F := F) (P := P) c X

@[simp] lemma toMatLin_apply {n : ℕ} (P : Mat n B) (X : MunnAlg F B n P) :
    toMatLin (F := F) P X = toMat (P := P) X := rfl

/-- The row map `A → V` given by the `i`-th row of the matrix of `X`. -/
noncomputable def rowMunn {n : ℕ} (P : Mat n B) (i : Fin n) :
    MunnAlg F B n P →ₗ[F] Vec n B :=
  (rowProj (F := F) i).comp (toMatLin (F := F) P)

@[simp] lemma rowMunn_apply {n : ℕ} (P : Mat n B) (i : Fin n) (X : MunnAlg F B n P) :
    rowMunn (F := F) P i X = rowProj (F := F) i (toMat X) := rfl

/-- The column map `A → V` given by the `l`-th column of the matrix of `X`. -/
noncomputable def colMunn {n : ℕ} (P : Mat n B) (l : Fin n) :
    MunnAlg F B n P →ₗ[F] Vec n B :=
  (colProj (F := F) l).comp (toMatLin (F := F) P)

@[simp] lemma colMunn_apply {n : ℕ} (P : Mat n B) (l : Fin n) (X : MunnAlg F B n P) :
    colMunn (F := F) P l X = colProj (F := F) l (toMat X) := rfl

/-- The bilinear form on the Munn algebra induced from a bilinear form `ψ` on
`V` through the `(i,l)` row-column block. -/
noncomputable def phiPull {n : ℕ} (P : Mat n B) (i l : Fin n)
    (ψ : Vec n B →ₗ[F] Vec n B →ₗ[F] F) :
    MunnAlg F B n P →ₗ[F] MunnAlg F B n P →ₗ[F] F :=
  LinearMap.compl₁₂ ψ (rowMunn (F := F) P i) (colMunn (F := F) P l)

@[simp] lemma phiPull_apply {n : ℕ} (P : Mat n B) (i l : Fin n)
    (ψ : Vec n B →ₗ[F] Vec n B →ₗ[F] F) (X Y : MunnAlg F B n P) :
    phiPull (F := F) P i l ψ X Y =
      ψ (rowProj (F := F) i (toMat X)) (colProj (F := F) l (toMat Y)) := rfl

/-- The lifted tensor `W = ∑ X_r ⊗ Y_r` of a finite tensor `∑ x_r ⊗ y_r` in
`V ⊗ V`, using row `i0` for the first factor and column `i0` for the second. -/
noncomputable def liftWitness {n : ℕ} (P : Mat n B) (i0 : Fin n) {s : ℕ}
    (x y : Fin s → Vec n B) : MunnAlg F B n P ⊗[F] MunnAlg F B n P :=
  ∑ r : Fin s,
    (ofMat (F := F) (P := P) (rowEmb (F := F) i0 (x r))) ⊗ₜ[F]
      (ofMat (F := F) (P := P) (colEmb (F := F) i0 (y r)))

/-- Block components of the lifted witness tensor; only the chosen `(i0,i0)` block is nonzero and equals `∑ x_r ⊗ y_r`. -/
lemma td_liftWitness {n : ℕ} (P : Mat n B) (i0 : Fin n) {s : ℕ}
    (x y : Fin s → Vec n B) (i l : Fin n) :
    td (F := F) P (liftWitness (F := F) P i0 x y) i l =
      if i = i0 ∧ l = i0 then (∑ r : Fin s, x r ⊗ₜ[F] y r) else 0 := by
  rw [liftWitness]
  rw [map_sum]
  simp only [td_tmul_apply, toMat_ofMat, Finset.sum_apply]
  by_cases h : i = i0 ∧ l = i0
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro r _
    rw [rowProj_rowEmb, colProj_colEmb, h.1, h.2]
    simp only [ite_true]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro r _
    rw [rowProj_rowEmb, colProj_colEmb]
    by_cases hi : i = i0 <;> by_cases hl : l = i0
    · exact absurd ⟨hi, hl⟩ h
    · simp only [hi, hl, ite_true, ite_false, TensorProduct.tmul_zero]
    · simp only [hi, hl, ite_true, ite_false, TensorProduct.zero_tmul]
    · simp only [hi, hl, ite_false, TensorProduct.zero_tmul]

/-- The pulled-back separating form detects the lifted witness exactly as the original form detects the reduced tensor. -/
lemma phiPull_liftWitness {n : ℕ} (P : Mat n B) (i0 : Fin n)
    (ψ : Vec n B →ₗ[F] Vec n B →ₗ[F] F) {s : ℕ} (x y : Fin s → Vec n B) :
    TensorProduct.lift (phiPull (F := F) P i0 i0 ψ)
        (liftWitness (F := F) P i0 x y) =
      TensorProduct.lift ψ (∑ r : Fin s, x r ⊗ₜ[F] y r) := by
  rw [liftWitness]
  simp only [map_sum, TensorProduct.lift.tmul, phiPull_apply, toMat_ofMat,
    rowProj_rowEmb, colProj_colEmb]
  apply Finset.sum_congr rfl
  intro r _
  rfl

/-- The pulled-back form vanishes on all Munn zero products. -/
lemma phiPull_eq_zero_of_mul_eq_zero {n : ℕ} (P : Mat n B) (i l : Fin n)
    (ψ : Vec n B →ₗ[F] Vec n B →ₗ[F] F)
    (hψzero : ∀ t ∈ Z2Sand (F := F) P, TensorProduct.lift ψ t = 0)
    {X Y : MunnAlg F B n P} (hXY : X * Y = 0) :
    phiPull (F := F) P i l ψ X Y = 0 := by
  rw [phiPull_apply]
  have hmem : rowProj (F := F) i (toMat X) ⊗ₜ[F]
      colProj (F := F) l (toMat Y) ∈ Z2Sand (F := F) P :=
    tmul_mem_Z2Sand (F := F) P (sandwich_row_col_eq_zero hXY i l)
  have h0 := hψzero _ hmem
  rw [TensorProduct.lift.tmul] at h0
  exact h0

/-! ## Bounds and arithmetic for the defect formulas -/

lemma finrank_entryIdeal_le [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (entryIdeal (F := F) P) ≤ (n * Module.finrank F B) ^ 2 := by
  rw [← range_sandwichLin_eq_entryIdeal]
  have hsum := LinearMap.finrank_range_add_finrank_ker (sandwichLin (F := F) P)
  rw [finrank_tensorVec, finrank_vec] at hsum
  calc Module.finrank F (LinearMap.range (sandwichLin (F := F) P))
      ≤ Module.finrank F (LinearMap.range (sandwichLin (F := F) P)) +
          Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) :=
        Nat.le_add_right _ _
    _ = (n * Module.finrank F B) * (n * Module.finrank F B) := hsum
    _ = (n * Module.finrank F B) ^ 2 := (pow_two _).symm

/-- Every subspace of `V ⊗ V` has dimension at most `(n dim B)^2`. -/
lemma finrank_submodule_le_tensorVec [FiniteDimensional F B] {n : ℕ}
    (S : Submodule F (Vec n B ⊗[F] Vec n B)) :
    Module.finrank F S ≤ (n * Module.finrank F B) ^ 2 := by
  have h := Submodule.finrank_le (R := F) (M := Vec n B ⊗[F] Vec n B) S
  rw [finrank_tensorVec, finrank_vec] at h
  rw [pow_two]
  exact h

/-- Elementary arithmetic: `n^2 ((nm)^2 - d) = (n^2 m)^2 - n^2 d`. -/
lemma arith_ker_mulMap (n m d : ℕ) (hd : d ≤ (n * m) ^ 2) :
    n * n * ((n * m) ^ 2 - d) = (n ^ 2 * m) ^ 2 - n ^ 2 * d := by
  have hnn : n * n = n ^ 2 := (pow_two n).symm
  rw [hnn]
  rw [Nat.mul_sub_left_distrib]
  rw [show n ^ 2 * (n * m) ^ 2 = (n ^ 2 * m) ^ 2 by
    simp only [pow_two]
    ac_rfl]

/-- Elementary arithmetic rewriting `n^2 z` in the defect formula shape. -/
lemma arith_defect (n m z : ℕ) (hz : z ≤ (n * m) ^ 2) :
    n ^ 2 * z = (n ^ 2 * m) ^ 2 - n ^ 2 * ((n * m) ^ 2 - z) := by
  rw [show (n ^ 2 * m) ^ 2 = n ^ 2 * (n * m) ^ 2 by
    simp only [pow_two]
    ac_rfl]
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.sub_sub_self (Nat.mul_le_mul_left (n ^ 2) hz)]

/-- The dimension of `Z_2(F_P)` is at most that of `ker \widetilde F_P`. -/
lemma finrank_Z2Sand_le_ker [FiniteDimensional F B] {n : ℕ} (P : Mat n B) :
    Module.finrank F (Z2Sand (F := F) P) ≤
      Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) :=
  Submodule.finrank_mono (Z2Sand_le_ker_sandwichLin (F := F) P)

/-- The defect `δ(B,P) = dim ker \widetilde F_P - dim Z_2(F_P)`. -/
noncomputable def defect [FiniteDimensional F B] {n : ℕ} (P : Mat n B) : ℕ :=
  Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) -
    Module.finrank F (Z2Sand (F := F) P)

/-- Theorem `thm:kernel-formulas`: image and kernel dimensions of the sandwich
map and the Munn multiplication map. -/
theorem paper_thm_kernel_formulas [FiniteDimensional F B] {n : ℕ} (hn : 1 ≤ n)
    (P : Mat n B) :
    let I := entryIdeal (F := F) P
    let d := Module.finrank F I
    LinearMap.range (sandwichLin (F := F) P) = I ∧
    LinearMap.range (mulMap (K := F) (A := MunnAlg F B n P)) =
      matrixIdealMunn (F := F) P I ∧
    Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) =
      (n * Module.finrank F B) ^ 2 - d ∧
    Module.finrank F (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) =
      (n ^ 2 * Module.finrank F B) ^ 2 - n ^ 2 * d := by
  dsimp only
  -- The two range identifications are `range_sandwichLin_eq_entryIdeal` and
  -- `range_mulMap_eq_matrixIdealMunn`; kernels follow from rank-nullity and
  -- the block decomposition.
  refine ⟨range_sandwichLin_eq_entryIdeal (F := F) P,
    range_mulMap_eq_matrixIdealMunn (F := F) (P := P),
    finrank_ker_sandwichLin (F := F) P, ?_⟩
  rw [finrank_ker_mulMap, finrank_ker_sandwichLin]
  exact arith_ker_mulMap n (Module.finrank F B)
    (Module.finrank F (entryIdeal (F := F) P)) (finrank_entryIdeal_le P)

/-- Theorem `thm:defect-formulas`: dimensions of `Z_2(A)`, `T(A)` and the
lifted defect identity. -/
theorem paper_thm_defect_formulas [FiniteDimensional F B] {n : ℕ} (hn : 1 ≤ n)
    (P : Mat n B) :
    Module.finrank F (Z2Algebra (K := F) (A := MunnAlg F B n P)) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F (Z2Sand (F := F) P)) ∧
    Module.finrank F (Tspace (F := F)
        (μ := mulBilin (K := F) (A := MunnAlg F B n P))) =
      (n ^ 2 * Module.finrank F B) ^ 2 -
        n ^ 2 * ((n * Module.finrank F B) ^ 2 -
          Module.finrank F (TSand (F := F) P)) ∧
    Module.finrank F (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) -
        Module.finrank F (Z2Algebra (K := F) (A := MunnAlg F B n P)) =
      n ^ 2 * defect (F := F) P := by
  -- The dimensions of `Z_2(A)` and `T(A)` are `n^2` times the reduced ones;
  -- the two arithmetic identities put them in the paper's form.
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_Z2Algebra]
    rw [show n * n = n ^ 2 from (pow_two n).symm]
    exact arith_defect n (Module.finrank F B)
      (Module.finrank F (Z2Sand (F := F) P))
      (finrank_submodule_le_tensorVec (F := F) (n := n) (Z2Sand (F := F) P))
  · rw [finrank_TAlgebra]
    rw [show n * n = n ^ 2 from (pow_two n).symm]
    exact arith_defect n (Module.finrank F B)
      (Module.finrank F (TSand (F := F) P))
      (finrank_submodule_le_tensorVec (F := F) (n := n) (TSand (F := F) P))
  · rw [finrank_ker_mulMap, finrank_Z2Algebra]
    rw [show n * n = n ^ 2 from (pow_two n).symm]
    exact (Nat.mul_sub_left_distrib (n ^ 2)
      (Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)))
      (Module.finrank F (Z2Sand (F := F) P))).symm

/-- Lemma `lem:witness-lifting`: a defect tensor `T = ∑ x_r ⊗ y_r` in
`ker \widetilde F_P \ Z_2(F_P)` lifts to a defect tensor
`W = ∑ X_r ⊗ Y_r` in `ker μ_A \ Z_2(A)`, using row/column `⟨0, hn⟩`, and the
separating form `ψ` on `V × V` pulls back to a separating form on `A × A`. -/
theorem paper_lem_witness_lifting {n : ℕ} (hn : 1 ≤ n) (P : Mat n B)
    {s : ℕ} (x y : Fin s → Vec n B)
    (hker : sandwichLin (F := F) P (∑ r : Fin s, x r ⊗ₜ[F] y r) = 0)
    (hnot : (∑ r : Fin s, x r ⊗ₜ[F] y r) ∉ Z2Sand (F := F) P)
    (ψ : Vec n B →ₗ[F] Vec n B →ₗ[F] F)
    (hψzero : ∀ t ∈ Z2Sand (F := F) P, TensorProduct.lift ψ t = 0)
    (hψne : TensorProduct.lift ψ (∑ r : Fin s, x r ⊗ₜ[F] y r) ≠ 0) :
    liftWitness (F := F) P ⟨0, hn⟩ x y ∈
      LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)) ∧
    liftWitness (F := F) P ⟨0, hn⟩ x y ∉
      Z2Algebra (K := F) (A := MunnAlg F B n P) ∧
    (∀ X Y : MunnAlg F B n P, X * Y = 0 →
      phiPull (F := F) P ⟨0, hn⟩ ⟨0, hn⟩ ψ X Y = 0) ∧
    TensorProduct.lift (phiPull (F := F) P ⟨0, hn⟩ ⟨0, hn⟩ ψ)
        (liftWitness (F := F) P ⟨0, hn⟩ x y) =
      TensorProduct.lift ψ (∑ r : Fin s, x r ⊗ₜ[F] y r) := by
  let i0 : Fin n := ⟨0, hn⟩
  -- Step 1: the lifted tensor is in the kernel of `mulMap`, because its
  -- `(i0,i0)` component is `T` and all other components vanish.
  have hmul : mulMap (K := F) (A := MunnAlg F B n P)
      (liftWitness (F := F) P i0 x y) = 0 := by
    apply toMat_injective
    rw [toMat_zero]
    funext i l
    rw [mulMap_eq_blockLin, Matrix.zero_apply]
    change blockLin (F := F) P (td (F := F) P (liftWitness (F := F) P i0 x y)) i l = 0
    rw [blockLin_apply, td_liftWitness]
    by_cases h : i = i0 ∧ l = i0
    · rw [ite_eq_left h, hker]
    · rw [ite_eq_right h, map_zero]
  have hmem : liftWitness (F := F) P i0 x y ∈
      LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)) :=
    LinearMap.mem_ker.mpr hmul
  -- Step 2: the pulled-back form vanishes on all Munn zero products, hence
  -- on `Z_2(A)`.
  have hphi_zero : ∀ t ∈ Z2Algebra (K := F) (A := MunnAlg F B n P),
      TensorProduct.lift (phiPull (F := F) P i0 i0 ψ) t = 0 := by
    intro t ht
    change t ∈ Z2 (mulBilin (K := F) (A := MunnAlg F B n P)) at ht
    rw [Z2_mulBilin_eq_span] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨X, Y, hXY, rfl⟩
      rw [TensorProduct.lift.tmul]
      exact phiPull_eq_zero_of_mul_eq_zero (F := F) P i0 i0 ψ hψzero hXY
    | zero => rw [map_zero]
    | add t₁ t₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul c t _ ih => rw [map_smul, ih, smul_zero]
  -- Step 3: the pulled-back form takes the nonzero value `ψ(T)` on `W`, so
  -- `W` cannot lie in `Z_2(A)`.
  have hnotZ : liftWitness (F := F) P i0 x y ∉
      Z2Algebra (K := F) (A := MunnAlg F B n P) := by
    intro hWZ
    have h0 := hphi_zero _ hWZ
    have hne : TensorProduct.lift (phiPull (F := F) P i0 i0 ψ)
        (liftWitness (F := F) P i0 x y) ≠ 0 := by
      rw [phiPull_liftWitness (F := F) (P := P) i0 ψ (x := x) (y := y)]
      exact hψne
    exact hne h0
  refine ⟨hmem, hnotZ, ?_, ?_⟩
  · intro X Y hXY
    exact phiPull_eq_zero_of_mul_eq_zero (F := F) P i0 i0 ψ hψzero hXY
  · exact phiPull_liftWitness (F := F) (P := P) i0 ψ (x := x) (y := y)

/-! ## Consequences of the reduction and defect formulas -/

lemma Tspace_le_ker_mulMap {n : ℕ} (P : Mat n B) :
    Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P)) ≤
      LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P)) := by
  rw [Tspace, Submodule.span_le]
  rintro t ⟨X, Y, Z, rfl⟩
  change mulMap (K := F) (A := MunnAlg F B n P)
    ((X * Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (Y * Z)) = 0
  simp only [map_sub, mulMap_tmul]
  rw [sub_eq_zero]
  exact mul_assoc X Y Z

/-- Every tensor in `T(F_P)` is killed by `\widetilde F_P`. -/
lemma TSand_le_ker_sandwichLin {n : ℕ} (hn : 1 ≤ n) (P : Mat n B) :
    TSand (F := F) P ≤ LinearMap.ker (sandwichLin (F := F) P) := by
  have hmap : Submodule.map (td (F := F) P)
        (Tspace (F := F) (μ := mulBilin (K := F) (A := MunnAlg F B n P))) ≤
      Submodule.map (td (F := F) P)
        (LinearMap.ker (mulMap (K := F) (A := MunnAlg F B n P))) :=
    Submodule.map_mono (Tspace_le_ker_mulMap (F := F) P)
  rw [map_TAlgebra, map_ker_mulMap, ker_blockLin] at hmap
  exact (piSubmodule_le_iff (F := F) (n := n) hn).mp hmap

/-- Theorem `thm:defect-formulas` (last assertion): zero product determination
of `M(B,P)` is equivalent to the vanishing of its defect `δ(B,P)`. -/
theorem paper_cor_zpd_iff_defect_zero [FiniteDimensional F B] {n : ℕ} (hn : 1 ≤ n)
    (P : Mat n B) :
    IsZPDAlgebra (K := F) (A := MunnAlg F B n P) ↔ defect (F := F) P = 0 := by
  rw [paper_thm_reduction (F := F) hn P]
  constructor
  · intro h
    unfold defect
    rw [h, Nat.sub_self]
  · intro hdef
    unfold defect at hdef
    have hle : Z2Sand (F := F) P ≤ LinearMap.ker (sandwichLin (F := F) P) :=
      Z2Sand_le_ker_sandwichLin (F := F) P
    have hle_fin : Module.finrank F (Z2Sand (F := F) P) ≤
        Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) :=
      Submodule.finrank_mono hle
    have hge_fin : Module.finrank F (LinearMap.ker (sandwichLin (F := F) P)) ≤
        Module.finrank F (Z2Sand (F := F) P) := Nat.sub_eq_zero_iff_le.mp hdef
    exact (Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hle_fin hge_fin)).symm

/-- Zero product determination implies zero-product balancedness for a Munn
algebra (Theorem `thm:zpb-reduction` and Proposition 2.10 of Gardella--Thiel). -/
theorem paper_cor_zpd_implies_zpb {n : ℕ} (P : Mat n B)
    (h : IsZPDAlgebra (K := F) (A := MunnAlg F B n P)) :
    IsZeroProductBalanced (K := F) (A := MunnAlg F B n P) :=
  isZeroProductBalanced_of_isZPD h

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaper

section DivisionRankPeeling

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- The rank-one matrix `i j ↦ u i * v j`. -/
def outerColRow {N : ℕ} (u v : Fin N → D) : Matrix (Fin N) (Fin N) D :=
  fun i j => u i * v j

/-- The `F`-linear column map of an outer product sends `w` to
`u * (∑ j, v j * w j)`. -/
lemma mulVecLinF_outerColRow {N : ℕ} (u v w : Fin N → D) :
    mulVecLinF (F := F) (outerColRow u v) w =
      rightMulVecLin (F := F) u (∑ j : Fin N, v j * w j) := by
  funext i
  simp only [mulVecLinF, rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk,
    outerColRow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]

/-- `mulVecLinF` is additive in the matrix argument. -/
lemma mulVecLinF_sub {N : ℕ} (M Nmat : Matrix (Fin N) (Fin N) D) :
    mulVecLinF (F := F) (M - Nmat) =
      mulVecLinF (F := F) M - mulVecLinF (F := F) Nmat := by
  apply LinearMap.ext
  intro w
  funext i
  simp only [mulVecLinF, LinearMap.sub_apply, Pi.sub_apply, Matrix.sub_apply,
    LinearMap.coe_mk, AddHom.coe_mk, sub_mul, Finset.sum_sub_distrib]

/-- `mulVecLinF` is additive in the matrix argument (sum form). -/
lemma mulVecLinF_add {N : ℕ} (M Nmat : Matrix (Fin N) (Fin N) D) :
    mulVecLinF (F := F) (M + Nmat) =
      mulVecLinF (F := F) M + mulVecLinF (F := F) Nmat := by
  apply LinearMap.ext
  intro w
  funext i
  simp only [mulVecLinF, LinearMap.add_apply, Pi.add_apply, Matrix.add_apply,
    LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib]

/-- A matrix whose `F`-linear column-map range has dimension zero is zero. -/
lemma matrix_eq_zero_of_finrank_range_eq_zero {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D)
    (h : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) = 0) :
    M = 0 := by
  have hbot : LinearMap.range (mulVecLinF (F := F) M) = ⊥ :=
    (Submodule.finrank_eq_zero.mp h)
  have hmap0 : mulVecLinF (F := F) M = 0 := by
    apply LinearMap.ext
    intro w
    change mulVecLinF (F := F) M w = (0 : Fin N → D)
    have hmem : mulVecLinF (F := F) M w ∈
        LinearMap.range (mulVecLinF (F := F) M) := ⟨w, rfl⟩
    rw [hbot] at hmem
    simpa only [Submodule.mem_bot] using hmem
  ext i j
  have hval := congrFun (congrArg (fun f => f (Pi.single j (1 : D))) hmap0) i
  simp only [LinearMap.zero_apply, Pi.zero_apply] at hval
  have hsum : mulVecLinF (F := F) M (Pi.single j (1 : D)) i = M i j := by
    simp only [mulVecLinF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
    · intro k _ hkj
      simp only [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum] at hval
  exact hval

/-- Dimension drop after peeling off a nonzero pivot entry: if `M i0 j0 = a ≠ 0`,
`u i = M i j0 * a⁻¹`, `v j = M i0 j`, and `M' = M - u v`, then
`dim range M = dim range M' + dim_F D`. -/
lemma finrank_range_peel {N : ℕ} (M : Matrix (Fin N) (Fin N) D)
    (i0 j0 : Fin N) (a : D) (hM : M i0 j0 = a) (ha : a ≠ 0) :
    let u : Fin N → D := fun i => M i j0 * a⁻¹
    let v : Fin N → D := fun j => M i0 j
    let M' : Matrix (Fin N) (Fin N) D := M - outerColRow u v
    Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F (LinearMap.range (mulVecLinF (F := F) M')) +
        Module.finrank F D := by
  intro u v M'
  have hu0 : u i0 = 1 := by
    simp only [u, hM, mul_inv_cancel₀ ha]
  have hv0 : v j0 = a := by simp only [v, hM]
  -- Row `i0` and column `j0` of `M'` vanish.
  have hrow : ∀ j : Fin N, M' i0 j = 0 := by
    intro j
    simp only [M', Matrix.sub_apply, outerColRow, u, v, hu0, one_mul, sub_self]
  have hcol : ∀ i : Fin N, M' i j0 = 0 := by
    intro i
    simp only [M', Matrix.sub_apply, outerColRow, u, v, hv0]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_self]
  let U0 : Submodule F (Fin N → D) :=
    LinearMap.range (rightMulVecLin (F := F) u)
  have hU0_fin : Module.finrank F U0 = Module.finrank F D := by
    have hinj : Function.Injective (rightMulVecLin (F := F) u) := by
      intro c₁ c₂ hc
      have hval := congrFun hc i0
      simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, hu0, one_mul] at hval
      exact hval
    dsimp only [U0]
    rw [LinearMap.finrank_range_of_inj hinj]
  -- Inclusion `range M' ≤ range M`.
  have hrangeM'_le : LinearMap.range (mulVecLinF (F := F) M') ≤
      LinearMap.range (mulVecLinF (F := F) M) := by
    intro y hy
    rcases hy with ⟨w, rfl⟩
    have hdecomp : mulVecLinF (F := F) M' w =
        mulVecLinF (F := F) M w - mulVecLinF (F := F) (outerColRow u v) w := by
      change mulVecLinF (F := F) (M - outerColRow u v) w =
        mulVecLinF (F := F) M w - mulVecLinF (F := F) (outerColRow u v) w
      rw [mulVecLinF_sub]
      rfl
    rw [hdecomp]
    refine Submodule.sub_mem _ ?_ ?_
    · exact ⟨w, rfl⟩
    · rw [mulVecLinF_outerColRow]
      refine ⟨Pi.single j0 (a⁻¹ * (∑ j : Fin N, v j * w j)), ?_⟩
      funext i
      have hsum : mulVecLinF (F := F) M
          (Pi.single j0 (a⁻¹ * (∑ j : Fin N, v j * w j))) i =
        M i j0 * (a⁻¹ * (∑ j : Fin N, v j * w j)) := by
        simp only [mulVecLinF, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j0]
        · simp only [Pi.single_eq_same]
        · intro k _ hkj
          simp only [Pi.single_eq_of_ne hkj, mul_zero]
        · intro hm
          exact absurd (Finset.mem_univ j0) hm
      rw [hsum]
      simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, u]
      rw [mul_assoc]
  -- Inclusion `U0 ≤ range M`.
  have hU0_le : U0 ≤ LinearMap.range (mulVecLinF (F := F) M) := by
    intro y hy
    rcases hy with ⟨c, rfl⟩
    refine ⟨Pi.single j0 (a⁻¹ * c), ?_⟩
    funext i
    have hsum : mulVecLinF (F := F) M (Pi.single j0 (a⁻¹ * c)) i =
        M i j0 * (a⁻¹ * c) := by
      simp only [mulVecLinF, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j0]
      · simp only [Pi.single_eq_same]
      · intro k _ hkj
        simp only [Pi.single_eq_of_ne hkj, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ j0) hm
    rw [hsum]
    simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, u]
    rw [mul_assoc]
  -- Inclusion `range M ≤ range M' ⊔ U0`.
  have hrangeM_le_sup : LinearMap.range (mulVecLinF (F := F) M) ≤
      LinearMap.range (mulVecLinF (F := F) M') ⊔ U0 := by
    intro y hy
    rcases hy with ⟨w, rfl⟩
    have hdecomp : mulVecLinF (F := F) M w =
        mulVecLinF (F := F) M' w + mulVecLinF (F := F) (outerColRow u v) w := by
      have hsumM : mulVecLinF (F := F) (M' + outerColRow u v) =
          mulVecLinF (F := F) M := by
        rw [show M' + outerColRow u v = M from
          (sub_add_cancel M (outerColRow u v))]
        -- `add_sub_cancel` rewrites `a + (b - a) = b`; here order matches.
      rw [← hsumM, mulVecLinF_add]
      rfl
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨w, rfl⟩) ?_
    rw [mulVecLinF_outerColRow]
    exact Submodule.mem_sup_right ⟨∑ j : Fin N, v j * w j, rfl⟩
  have hsup_eq : LinearMap.range (mulVecLinF (F := F) M') ⊔ U0 =
      LinearMap.range (mulVecLinF (F := F) M) := by
    apply le_antisymm
    · exact sup_le hrangeM'_le hU0_le
    · exact hrangeM_le_sup
  -- The two summands intersect trivially.
  have hinf_bot : LinearMap.range (mulVecLinF (F := F) M') ⊓ U0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxM', hxU⟩
    rcases hxM' with ⟨w, rfl⟩
    rcases hxU with ⟨c, hc⟩
    have hcoord : mulVecLinF (F := F) M' w i0 = 0 := by
      simp only [mulVecLinF, LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_eq_zero
      intro j _
      rw [hrow j]
      simp only [zero_mul]
    have hcoord2 : rightMulVecLin (F := F) u c i0 = c := by
      simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, hu0, one_mul]
    have hcval : c = 0 := by
      have h := congrFun hc i0
      rw [hcoord2, hcoord] at h
      exact h
    rw [← hc, hcval]
    funext i
    simp only [rightMulVecLin, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, mul_zero,
      Pi.zero_apply]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (mulVecLinF (F := F) M'))
    (U0 : Submodule F (Fin N → D))
  rw [hsup_eq, hinf_bot, finrank_bot, add_zero] at hdim
  rw [hU0_fin] at hdim
  exact hdim

end DivisionRankPeeling

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section DivisionFactorization

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- Peeling factorization of a square matrix over a division `F`-algebra:
if the `F`-linear column-map range has `F`-dimension `r * dim_F D`, then the
matrix is a sum of `r` rank-one matrices `u s * v s` in echelon form. -/
lemma exists_echelon_factorization {N : ℕ} :
    ∀ (r : ℕ) (M : Matrix (Fin N) (Fin N) D),
      Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
        r * Module.finrank F D →
      ∃ (u v : Fin r → Fin N → D) (ρ κ : Fin r → Fin N),
        (∀ s, u s (ρ s) = 1) ∧
        (∀ s t, t < s → u s (ρ t) = 0) ∧
        (∀ s, v s (κ s) ≠ 0) ∧
        (∀ s t, t < s → v s (κ t) = 0) ∧
        (∀ i j, M i j = ∑ s : Fin r, u s i * v s j) ∧
        (∀ i, (∀ j, M i j = 0) → ∀ s, u s i = 0) ∧
        (∀ j, (∀ i, M i j = 0) → ∀ s, v s j = 0) := by
  intro r
  induction r with
  | zero =>
    intro M hM
    have hMzero : M = 0 := by
      apply matrix_eq_zero_of_finrank_range_eq_zero (F := F) M
      simpa only [Nat.zero_mul] using hM
    refine ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s,
      fun s => Fin.elim0 s, fun s => Fin.elim0 s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      exact Fin.elim0 s
    · intro s
      exact Fin.elim0 s
    · intro s
      exact Fin.elim0 s
    · intro s
      exact Fin.elim0 s
    · intro i j
      rw [hMzero]
      simp only [Matrix.zero_apply]
      rw [Fin.sum_univ_zero]
    · intro i hi s
      exact Fin.elim0 s
    · intro j hj s
      exact Fin.elim0 s
  | succ r ih =>
    intro M hM
    have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
    have hrange_pos : 0 < Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) := by
      rw [hM]
      exact Nat.mul_pos (Nat.succ_pos r) hdpos
    -- Find a nonzero pivot entry.
    have hex : ∃ i0 j0 : Fin N, M i0 j0 ≠ 0 := by
      by_contra hnone
      have hMzero : M = 0 := by
        ext i j
        by_contra hij
        exact hnone ⟨i, j, hij⟩
      have hrange0 : Module.finrank F
          (LinearMap.range (mulVecLinF (F := F) M)) = 0 := by
        rw [hMzero]
        have hmap0 : mulVecLinF (F := F) (0 : Matrix (Fin N) (Fin N) D) = 0 := by
          apply LinearMap.ext
          intro w
          funext i
          simp only [mulVecLinF, Matrix.zero_apply, LinearMap.zero_apply,
            Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
          apply Finset.sum_eq_zero
          intro j _
          simp only [zero_mul]
        rw [hmap0, LinearMap.range_zero]
        exact finrank_bot F (Fin N → D)
      exact (Nat.ne_of_gt hrange_pos) hrange0
    obtain ⟨i0, j0, hij0⟩ := hex
    let a := M i0 j0
    have ha : a ≠ 0 := hij0
    let u0 : Fin N → D := fun i => M i j0 * a⁻¹
    let v0 : Fin N → D := fun j => M i0 j
    let outer := outerColRow u0 v0
    let M' : Matrix (Fin N) (Fin N) D := M - outer
    have hu0_piv : u0 i0 = 1 := by
      simp only [u0, a, mul_inv_cancel₀ ha]
    have hv0_piv : v0 j0 = a := rfl
    have hrow' : ∀ j : Fin N, M' i0 j = 0 := by
      intro j
      simp only [M', Matrix.sub_apply, outer, outerColRow, u0, v0, hu0_piv,
        one_mul, sub_self]
    have hcol' : ∀ i : Fin N, M' i j0 = 0 := by
      intro i
      simp only [M', Matrix.sub_apply, outer, outerColRow, u0, v0, hv0_piv]
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_self]
    -- Dimension drops by `dim_F D`.
    have hpeel := finrank_range_peel (F := F) M i0 j0 a rfl ha
    dsimp only at hpeel
    have hM'rank : Module.finrank F
        (LinearMap.range (mulVecLinF (F := F) M')) = r * Module.finrank F D := by
      have hEq : r * Module.finrank F D + Module.finrank F D =
          Module.finrank F (LinearMap.range (mulVecLinF (F := F) M')) +
            Module.finrank F D := by
        calc r * Module.finrank F D + Module.finrank F D =
            (r + 1) * Module.finrank F D := (Nat.succ_mul r _).symm
          _ = Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) := hM.symm
          _ = Module.finrank F (LinearMap.range (mulVecLinF (F := F) M')) +
              Module.finrank F D := hpeel
      exact (Nat.add_right_cancel hEq).symm
    obtain ⟨u', v', ρ', κ', hu'_piv, hu'_tri, hv'_piv, hv'_tri,
      hfac', hzeroRow', hzeroCol'⟩ := ih M' hM'rank
    let uNew : Fin (r + 1) → Fin N → D := Fin.cons u0 u'
    let vNew : Fin (r + 1) → Fin N → D := Fin.cons v0 v'
    let ρNew : Fin (r + 1) → Fin N := Fin.cons i0 ρ'
    let κNew : Fin (r + 1) → Fin N := Fin.cons j0 κ'
    refine ⟨uNew, vNew, ρNew, κNew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Pivots of `u`.
      intro s
      refine Fin.cases ?_ ?_ s
      · simp only [uNew, ρNew, Fin.cons_zero, hu0_piv]
      · intro t
        simp only [uNew, ρNew, Fin.cons_succ]
        exact hu'_piv t
    · -- Triangular zeros of `u`.
      intro s t hst
      cases s using Fin.cases with
      | zero =>
        exact absurd hst (Nat.not_lt_zero _)
      | succ s' =>
        cases t using Fin.cases with
        | zero =>
          simp only [uNew, ρNew, Fin.cons_zero, Fin.cons_succ]
          exact hzeroRow' i0 hrow' s'
        | succ t' =>
          simp only [uNew, ρNew, Fin.cons_succ]
          apply hu'_tri s' t'
          exact Fin.succ_lt_succ_iff.mp hst
    · -- Pivots of `v`.
      intro s
      refine Fin.cases ?_ ?_ s
      · simp only [vNew, κNew, Fin.cons_zero, hv0_piv]
        exact ha
      · intro t
        simp only [vNew, κNew, Fin.cons_succ]
        exact hv'_piv t
    · -- Triangular zeros of `v`.
      intro s t hst
      cases s using Fin.cases with
      | zero =>
        exact absurd hst (Nat.not_lt_zero _)
      | succ s' =>
        cases t using Fin.cases with
        | zero =>
          simp only [vNew, κNew, Fin.cons_zero, Fin.cons_succ]
          exact hzeroCol' j0 hcol' s'
        | succ t' =>
          simp only [vNew, κNew, Fin.cons_succ]
          apply hv'_tri s' t'
          exact Fin.succ_lt_succ_iff.mp hst
    · -- Factorization.
      intro i j
      have hsumM : outer i j + M' i j = M i j := by
        dsimp only [M']
        exact add_sub_cancel (outer i j) (M i j)
      rw [← hsumM]
      rw [Fin.sum_univ_succ]
      simp only [uNew, vNew, Fin.cons_zero, Fin.cons_succ]
      have hfac'ij : M' i j = ∑ s : Fin r, u' s i * v' s j := hfac' i j
      rw [hfac'ij]
      rfl
    · -- Zero rows.
      intro i hi s
      have hu0i : u0 i = 0 := by
        simp only [u0, hi j0, zero_mul]
      have hM'i : ∀ j : Fin N, M' i j = 0 := by
        intro j
        simp only [M', Matrix.sub_apply, outer, outerColRow, hi j, hu0i,
          zero_mul, sub_zero]
      refine Fin.cases ?_ ?_ s
      · exact hu0i
      · intro t
        simp only [uNew, Fin.cons_succ]
        exact hzeroRow' i hM'i t
    · -- Zero columns.
      intro j hj s
      have hv0j : v0 j = 0 := by
        simp only [v0, hj i0]
      have hM'j : ∀ i : Fin N, M' i j = 0 := by
        intro i
        simp only [M', Matrix.sub_apply, outer, outerColRow, hj i, hv0j,
          mul_zero, sub_zero]
      refine Fin.cases ?_ ?_ s
      · exact hv0j
      · intro t
        simp only [vNew, Fin.cons_succ]
        exact hzeroCol' j hM'j t

end DivisionFactorization

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section TriangularSections

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- Row evaluation `c ↦ (s ↦ ∑ i, c i * u s i)` as an `F`-linear map. -/
noncomputable def rowEval {N r : ℕ} (u : Fin r → Fin N → D) :
    (Fin N → D) →ₗ[F] (Fin r → D) where
  toFun c s := ∑ i : Fin N, c i * u s i
  map_add' c d := by
    funext s
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext s
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_mul_assoc]
    rfl

/-- Column evaluation `y ↦ (s ↦ ∑ j, v s j * y j)` as an `F`-linear map. -/
noncomputable def colEval {N r : ℕ} (v : Fin r → Fin N → D) :
    (Fin N → D) →ₗ[F] (Fin r → D) where
  toFun y s := ∑ j : Fin N, v s j * y j
  map_add' y z := by
    funext s
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext s
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.mul_smul_comm]
    rfl

/-- The `F`-linear map on `Fin r → D` given by a matrix `T` acting on the
left of row vectors: `d ↦ (s ↦ ∑ t, d t * T s t)`. -/
noncomputable def triRowLin {r : ℕ} (T : Fin r → Fin r → D) :
    (Fin r → D) →ₗ[F] (Fin r → D) where
  toFun d s := ∑ t : Fin r, d t * T s t
  map_add' d₁ d₂ := by
    funext s
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a d := by
    funext s
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Algebra.smul_mul_assoc]
    rfl

/-- The `F`-linear map on `Fin r → D` given by a matrix `T` multiplying
column vectors: `d ↦ (s ↦ ∑ t, T s t * d t)`. -/
noncomputable def triColLin {r : ℕ} (T : Fin r → Fin r → D) :
    (Fin r → D) →ₗ[F] (Fin r → D) where
  toFun d s := ∑ t : Fin r, T s t * d t
  map_add' d₁ d₂ := by
    funext s
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a d := by
    funext s
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Algebra.mul_smul_comm]
    rfl

/-- Embedding a vector on the `r` pivot coordinates into all `N` coordinates. -/
noncomputable def pivotExtend {N r : ℕ} (ρ : Fin r → Fin N) :
    (Fin r → D) →ₗ[F] (Fin N → D) where
  toFun d i := ∑ t : Fin r, if ρ t = i then d t else 0
  map_add' d₁ d₂ := by
    funext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : ρ t = i <;>
      simp only [h, ite_true, ite_false, add_zero, zero_add]
  map_smul' a d := by
    funext i
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : ρ t = i <;>
      simp only [h, ite_true, ite_false, smul_zero, RingHom.id_apply]

/-- Evaluating the row map on a pivot-supported vector yields the triangular
row system. -/
lemma rowEval_pivotExtend {N r : ℕ} (u : Fin r → Fin N → D)
    (ρ : Fin r → Fin N) (d : Fin r → D) :
    rowEval (F := F) u (pivotExtend (F := F) ρ d) =
      fun s : Fin r => ∑ t : Fin r, d t * u s (ρ t) := by
  funext s
  simp only [rowEval, pivotExtend, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (ρ t)]
  · simp only [ite_true]
  · intro i _ hne
    have hnot : ¬ (ρ t = i) := fun h => hne h.symm
    simp only [hnot, ite_false, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (ρ t)) h

/-- Evaluating the column map on a pivot-supported vector yields the
triangular column system. -/
lemma colEval_pivotExtend {N r : ℕ} (v : Fin r → Fin N → D)
    (κ : Fin r → Fin N) (d : Fin r → D) :
    colEval (F := F) v (pivotExtend (F := F) κ d) =
      fun s : Fin r => ∑ t : Fin r, v s (κ t) * d t := by
  funext s
  simp only [colEval, pivotExtend, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (κ t)]
  · simp only [ite_true]
  · intro j _ hne
    have hnot : ¬ (κ t = j) := fun h => hne h.symm
    simp only [hnot, ite_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (κ t)) h

/-- A triangular matrix with diagonal entries `1` defines an injective
row-vector map. -/
lemma triRowLin_injective {r : ℕ} (T : Fin r → Fin r → D)
    (hdiag : ∀ s, T s s = 1) (htri : ∀ s t, t < s → T s t = 0) :
    Function.Injective (triRowLin (F := F) T) := by
  induction r with
  | zero =>
    intro d₁ d₂ _
    funext s
    exact Fin.elim0 s
  | succ r ih =>
    intro d₁ d₂ h
    let T' : Fin r → Fin r → D := fun s t => T s.castSucc t.castSucc
    have hdiag' : ∀ s : Fin r, T' s s = 1 := fun s => hdiag s.castSucc
    have htri' : ∀ s t : Fin r, t < s → T' s t = 0 := by
      intro s t hst
      exact htri s.castSucc t.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hst)
    have hlast : d₁ (Fin.last r) = d₂ (Fin.last r) := by
      have hval := congrFun h (Fin.last r)
      simp only [triRowLin, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hval
      have hterms : ∀ t : Fin r, T (Fin.last r) t.castSucc = 0 :=
        fun t => htri _ _ (Fin.castSucc_lt_last t)
      simp only [hterms, mul_zero, Finset.sum_const_zero, zero_add] at hval
      simpa only [hdiag (Fin.last r), mul_one] using hval
    have htrunc : triRowLin (F := F) T' (fun t : Fin r => d₁ t.castSucc) =
        triRowLin (F := F) T' (fun t : Fin r => d₂ t.castSucc) := by
      funext s
      have hval := congrFun h s.castSucc
      simp only [triRowLin, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hval
      have hlastterm : d₁ (Fin.last r) * T s.castSucc (Fin.last r) =
          d₂ (Fin.last r) * T s.castSucc (Fin.last r) := by rw [hlast]
      rw [hlastterm] at hval
      exact add_right_cancel hval
    have hfun := ih T' hdiag' htri' htrunc
    funext s
    exact Fin.reverseInduction (motive := fun s => d₁ s = d₂ s)
      hlast (fun i _ => congrFun hfun i) s

/-- A triangular matrix with nonzero diagonal entries defines an injective
column-vector map. -/
lemma triColLin_injective {r : ℕ} (T : Fin r → Fin r → D)
    (hdiag : ∀ s, T s s ≠ 0) (htri : ∀ s t, t < s → T s t = 0) :
    Function.Injective (triColLin (F := F) T) := by
  induction r with
  | zero =>
    intro d₁ d₂ _
    funext s
    exact Fin.elim0 s
  | succ r ih =>
    intro d₁ d₂ h
    let T' : Fin r → Fin r → D := fun s t => T s.castSucc t.castSucc
    have hdiag' : ∀ s : Fin r, T' s s ≠ 0 := fun s => hdiag s.castSucc
    have htri' : ∀ s t : Fin r, t < s → T' s t = 0 := by
      intro s t hst
      exact htri s.castSucc t.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hst)
    have hlast : d₁ (Fin.last r) = d₂ (Fin.last r) := by
      have hval := congrFun h (Fin.last r)
      simp only [triColLin, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hval
      have hterms : ∀ t : Fin r, T (Fin.last r) t.castSucc = 0 :=
        fun t => htri _ _ (Fin.castSucc_lt_last t)
      simp only [hterms, zero_mul, Finset.sum_const_zero, zero_add] at hval
      exact mul_left_cancel₀ (hdiag (Fin.last r)) hval
    have htrunc : triColLin (F := F) T' (fun t : Fin r => d₁ t.castSucc) =
        triColLin (F := F) T' (fun t : Fin r => d₂ t.castSucc) := by
      funext s
      have hval := congrFun h s.castSucc
      simp only [triColLin, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hval
      have hlastterm : T s.castSucc (Fin.last r) * d₁ (Fin.last r) =
          T s.castSucc (Fin.last r) * d₂ (Fin.last r) := by rw [hlast]
      rw [hlastterm] at hval
      exact add_right_cancel hval
    have hfun := ih T' hdiag' htri' htrunc
    funext s
    exact Fin.reverseInduction (motive := fun s => d₁ s = d₂ s)
      hlast (fun i _ => congrFun hfun i) s

/-- The row map associated with pivot data is surjective. -/
lemma rowEval_surjective {N r : ℕ} (u : Fin r → Fin N → D)
    (ρ : Fin r → Fin N)
    (hpiv : ∀ s, u s (ρ s) = 1)
    (htri : ∀ s t, t < s → u s (ρ t) = 0) :
    Function.Surjective (rowEval (F := F) u) := by
  let T : Fin r → Fin r → D := fun s t => u s (ρ t)
  have hinj : Function.Injective (triRowLin (F := F) T) :=
    triRowLin_injective T (fun s => hpiv s) (fun s t hst => htri s t hst)
  have hsurj : Function.Surjective (triRowLin (F := F) T) :=
    LinearMap.surjective_of_injective hinj
  intro z
  obtain ⟨d, hd⟩ := hsurj z
  refine ⟨pivotExtend (F := F) ρ d, ?_⟩
  rw [rowEval_pivotExtend]
  change (fun s : Fin r => ∑ t : Fin r, d t * T s t) = z
  simpa only [triRowLin, LinearMap.coe_mk, AddHom.coe_mk] using hd

/-- The column map associated with pivot data is surjective. -/
lemma colEval_surjective {N r : ℕ} (v : Fin r → Fin N → D)
    (κ : Fin r → Fin N)
    (hpiv : ∀ s, v s (κ s) ≠ 0)
    (htri : ∀ s t, t < s → v s (κ t) = 0) :
    Function.Surjective (colEval (F := F) v) := by
  let T : Fin r → Fin r → D := fun s t => v s (κ t)
  have hinj : Function.Injective (triColLin (F := F) T) :=
    triColLin_injective T (fun s => hpiv s) (fun s t hst => htri s t hst)
  have hsurj : Function.Surjective (triColLin (F := F) T) :=
    LinearMap.surjective_of_injective hinj
  intro z
  obtain ⟨d, hd⟩ := hsurj z
  refine ⟨pivotExtend (F := F) κ d, ?_⟩
  rw [colEval_pivotExtend]
  change (fun s : Fin r => ∑ t : Fin r, T s t * d t) = z
  simpa only [triColLin, LinearMap.coe_mk, AddHom.coe_mk] using hd

end TriangularSections

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section DivisionRankZPD

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- `dim_F D` divides the `F`-dimension of the column-map range of every
matrix over `D`. -/
lemma dvd_finrank_range_mulVecLinF {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D) :
    Module.finrank F D ∣
      Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) := by
  let P : ℕ → Prop := fun m =>
    ∀ M : Matrix (Fin N) (Fin N) D,
      Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) = m →
      Module.finrank F D ∣ m
  have hP : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro M hM
      by_cases hm0 : m = 0
      · subst hm0
        exact dvd_zero _
      · have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
        have hrange_pos : 0 <
            Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) := by
          rw [hM]
          exact Nat.pos_of_ne_zero hm0
        have hex : ∃ i0 j0 : Fin N, M i0 j0 ≠ 0 := by
          by_contra hnone
          have hMzero : M = 0 := by
            ext i j
            by_contra hij
            exact hnone ⟨i, j, hij⟩
          have hrange0 : Module.finrank F
              (LinearMap.range (mulVecLinF (F := F) M)) = 0 := by
            rw [hMzero]
            have hmap0 : mulVecLinF (F := F)
                (0 : Matrix (Fin N) (Fin N) D) = 0 := by
              apply LinearMap.ext
              intro w
              funext i
              simp only [mulVecLinF, Matrix.zero_apply, LinearMap.zero_apply,
                Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
              apply Finset.sum_eq_zero
              intro j _
              simp only [zero_mul]
            rw [hmap0, LinearMap.range_zero]
            exact finrank_bot F (Fin N → D)
          exact (Nat.ne_of_gt hrange_pos) hrange0
        obtain ⟨i0, j0, hij0⟩ := hex
        let a := M i0 j0
        have ha : a ≠ 0 := hij0
        let u0 : Fin N → D := fun i => M i j0 * a⁻¹
        let v0 : Fin N → D := fun j => M i0 j
        let outer := outerColRow u0 v0
        let M' : Matrix (Fin N) (Fin N) D := M - outer
        have hpeel := finrank_range_peel (F := F) M i0 j0 a rfl ha
        dsimp only at hpeel
        have hlt : Module.finrank F
            (LinearMap.range (mulVecLinF (F := F) M')) < m := by
          rw [← hM, hpeel]
          exact Nat.lt_add_of_pos_right hdpos
        have hdiv' := ih (Module.finrank F
          (LinearMap.range (mulVecLinF (F := F) M'))) hlt M' rfl
        rw [← hM, hpeel]
        exact dvd_add hdiv' (dvd_refl _)
  exact hP (Module.finrank F (LinearMap.range (mulVecLinF (F := F) M))) M rfl

/-- The reduced sandwich form of a matrix over `D` factors through the
triangular row and column evaluations. -/
lemma FPBilin_eq_qBilin_rowEval_colEval {N r : ℕ}
    (M : Matrix (Fin N) (Fin N) D) (u v : Fin r → Fin N → D)
    (hfac : ∀ i j, M i j = ∑ s : Fin r, u s i * v s j)
    (x y : Fin N → D) :
    sandwich (F := F) (B := D) M x y =
      Zpd.MunnPaperB.qBilin (F := F) (B := D) r
        (rowEval (F := F) u x) (colEval (F := F) v y) := by
  rw [sandwich_apply, Zpd.MunnPaperB.qBilin_apply]
  simp only [rowEval, colEval, LinearMap.coe_mk, AddHom.coe_mk, hfac]
  -- Expand both sides into iterated sums and commute the sums to match.
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  let f : Fin N → Fin N → Fin r → D :=
    fun i j s => x i * (u s i * (v s j * y j))
  change (∑ i : Fin N, ∑ j : Fin N, ∑ s : Fin r, f i j s) =
    ∑ s : Fin r, ∑ j : Fin N, ∑ i : Fin N, f i j s
  calc
    (∑ i : Fin N, ∑ j : Fin N, ∑ s : Fin r, f i j s)
        = ∑ j : Fin N, ∑ i : Fin N, ∑ s : Fin r, f i j s := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin N, ∑ s : Fin r, ∑ i : Fin N, f i j s := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
    _ = ∑ s : Fin r, ∑ j : Fin N, ∑ i : Fin N, f i j s := by
          rw [Finset.sum_comm]

/-- Every matrix over a division algebra whose column-map range has
`F`-dimension `r * dim_F D` with `r ≥ 2` yields a zero-product determined
reduced Munn bilinear form. -/
lemma isZPDBilin_FPBilin_of_rank_ge_two {N r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin N) (Fin N) D)
    (hrank : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      r * Module.finrank F D) :
    Zpd.MunnPaperB.IsZPDBilin (F := F)
      (sandwich (F := F) (B := D) M) := by
  obtain ⟨u, v, ρ, κ, hpivU, htriU, hpivV, htriV, hfac, _, _⟩ :=
    exists_echelon_factorization (F := F) r M hrank
  have hrow_surj : Function.Surjective (rowEval (F := F) u) :=
    rowEval_surjective (F := F) u ρ hpivU htriU
  have hcol_surj : Function.Surjective (colEval (F := F) v) :=
    colEval_surjective (F := F) v κ hpivV htriV
  have hrow_top : LinearMap.range (rowEval (F := F) u) = ⊤ :=
    LinearMap.range_eq_top.mpr hrow_surj
  have hcol_top : LinearMap.range (colEval (F := F) v) = ⊤ :=
    LinearMap.range_eq_top.mpr hcol_surj
  have hrow_split := LinearMap.exists_rightInverse_of_surjective
    (rowEval (F := F) u) hrow_top
  have hcol_split := LinearMap.exists_rightInverse_of_surjective
    (colEval (F := F) v) hcol_top
  obtain ⟨sRow, hsRow⟩ := hrow_split
  obtain ⟨sCol, hsCol⟩ := hcol_split
  have h₁ : ∀ z : Fin r → D, rowEval (F := F) u (sRow z) = z := by
    intro z
    have h := congrArg (fun f => f z) hsRow
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have h₂ : ∀ z : Fin r → D, colEval (F := F) v (sCol z) = z := by
    intro z
    have h := congrArg (fun f => f z) hsCol
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hcomp : Zpd.MunnPaperB.IsZPDBilin (F := F)
        (sandwich (F := F) (B := D) M) ↔
      Zpd.MunnPaperB.IsZPDBilin (F := F) (Zpd.MunnPaperB.qBilin (F := F) (B := D) r) :=
    Zpd.MunnPaperB.isZPDBilin_comp_of_sections (F := F)
      (V := Fin N → D) (X := Fin r → D) (C := D)
      (rowEval (F := F) u) (colEval (F := F) v) sRow sCol h₁ h₂
      (sandwich (F := F) (B := D) M)
      (Zpd.MunnPaperB.qBilin (F := F) (B := D) r)
      (fun x y => FPBilin_eq_qBilin_rowEval_colEval M u v hfac x y)
  exact hcomp.mpr (Zpd.MunnPaperB.isZPDBilin_qBilin hr)

end DivisionRankZPD

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section BlockIdentification

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- The block identification `M_n(M_k(D)) ≃ₐ[F] M_{n k}(D)`. -/
noncomputable def blockAlgEquiv (n k : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D) ≃ₐ[F]
      Matrix (Fin (n * k)) (Fin (n * k)) D :=
  (Matrix.compAlgEquiv (Fin n) (Fin k) D F).trans
    (Matrix.reindexAlgEquiv F D (finProdFinEquiv (m := n) (n := k)))

/-- The block algebra equivalence agrees with `blockMatrixFin`. -/
lemma blockAlgEquiv_eq_blockMatrixFin {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    blockAlgEquiv (F := F) n k P = blockMatrixFin P := by
  ext i j
  simp only [blockAlgEquiv, AlgEquiv.trans_apply, Matrix.compAlgEquiv,
    Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockMatrixFin, blockMatrix, Matrix.comp_apply]
  rfl

/-- The Munn algebra isomorphism induced by the block identification. -/
noncomputable def blockMunnLinearEquiv {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    Zpd.MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P ≃ₗ[F]
      Zpd.MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P) where
  toFun X := Zpd.MunnPaperM.MunnAlg.ofMat (F := F) (P := blockMatrixFin P)
    (blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat X))
  invFun Y := Zpd.MunnPaperM.MunnAlg.ofMat (F := F) (P := P)
    ((blockAlgEquiv (F := F) n k).symm (Zpd.MunnPaperM.MunnAlg.toMat Y))
  map_add' X Y := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    change blockAlgEquiv (F := F) n k
        (Zpd.MunnPaperM.MunnAlg.toMat (X + Y)) =
      blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat X) +
        blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat Y)
    rw [Zpd.MunnPaperM.MunnAlg.toMat_add]
    exact map_add _ _ _
  map_smul' c X := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    change blockAlgEquiv (F := F) n k
        (Zpd.MunnPaperM.MunnAlg.toMat (c • X)) =
      c • blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat X)
    rw [Zpd.MunnPaperM.MunnAlg.toMat_smul]
    exact map_smul _ _ _
  left_inv X := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    change (blockAlgEquiv (F := F) n k).symm
        (blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat X)) =
      Zpd.MunnPaperM.MunnAlg.toMat X
    exact (blockAlgEquiv (F := F) n k).symm_apply_apply _
  right_inv Y := by
    apply Zpd.MunnPaperM.MunnAlg.toMat_injective
    change blockAlgEquiv (F := F) n k
        ((blockAlgEquiv (F := F) n k).symm (Zpd.MunnPaperM.MunnAlg.toMat Y)) =
      Zpd.MunnPaperM.MunnAlg.toMat Y
    exact (blockAlgEquiv (F := F) n k).apply_symm_apply _

/-- The block linear equivalence intertwines the two Munn products. -/
lemma blockMunnLinearEquiv_mul {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (X Y : Zpd.MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P) :
    blockMunnLinearEquiv (F := F) P (X * Y) =
      blockMunnLinearEquiv (F := F) P X * blockMunnLinearEquiv (F := F) P Y := by
  apply Zpd.MunnPaperM.MunnAlg.toMat_injective
  have hL : Zpd.MunnPaperM.MunnAlg.toMat (blockMunnLinearEquiv (F := F) P (X * Y)) =
      blockAlgEquiv (F := F) n k
        (Zpd.MunnPaperM.MunnAlg.toMat (X * Y)) := rfl
  have hR : Zpd.MunnPaperM.MunnAlg.toMat
        (blockMunnLinearEquiv (F := F) P X *
          blockMunnLinearEquiv (F := F) P Y) =
      Zpd.MunnPaperM.MunnAlg.toMat (blockMunnLinearEquiv (F := F) P X) *
        blockMatrixFin P *
          Zpd.MunnPaperM.MunnAlg.toMat (blockMunnLinearEquiv (F := F) P Y) := by
    rw [Zpd.MunnPaperM.MunnAlg.mul_toMat]
  rw [hL, hR]
  change blockAlgEquiv (F := F) n k
      (Zpd.MunnPaperM.MunnAlg.toMat (X * Y)) =
    blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat X) * blockMatrixFin P *
      blockAlgEquiv (F := F) n k (Zpd.MunnPaperM.MunnAlg.toMat Y)
  rw [Zpd.MunnPaperM.MunnAlg.mul_toMat, map_mul, map_mul]
  simp only [blockAlgEquiv_eq_blockMatrixFin]

/-- Zero product determination of the two Munn algebras is equivalent under
the block identification. -/
lemma blockMunn_isZPDAlgebra_iff {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F
        (Matrix (Fin k) (Fin k) D) n P) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F D (n * k)
        (blockMatrixFin P)) := by
  have h1 : Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F
      (Matrix (Fin k) (Fin k) D) n P) ↔
      Zpd.MunnPaperB.IsZPDBilin (F := F)
        (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F
          (Matrix (Fin k) (Fin k) D) n P)) := by
    change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F
        (Matrix (Fin k) (Fin k) D) n P)) ↔ _
    rw [Research.Zpd.isZPD_iff_ker_eq, Zpd.MunnPaperB.isZPDBilin_iff_ker_eq]
    rfl
  have h2 : Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F D (n * k)
      (blockMatrixFin P)) ↔
      Zpd.MunnPaperB.IsZPDBilin (F := F)
        (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F D (n * k)
          (blockMatrixFin P))) := by
    change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F D (n * k)
        (blockMatrixFin P))) ↔ _
    rw [Research.Zpd.isZPD_iff_ker_eq, Zpd.MunnPaperB.isZPDBilin_iff_ker_eq]
    rfl
  rw [h1, h2]
  refine Zpd.MunnPaperB.isZPDBilin_congr_equiv (F := F)
    (blockMunnLinearEquiv (F := F) P) (blockMunnLinearEquiv (F := F) P)
    (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F
      (Matrix (Fin k) (Fin k) D) n P))
    (Research.Zpd.mulBilin (K := F) (A := Zpd.MunnPaperM.MunnAlg F D (n * k)
      (blockMatrixFin P))) ?_
  intro X Y
  change blockMunnLinearEquiv (F := F) P X *
      blockMunnLinearEquiv (F := F) P Y =
    blockMunnLinearEquiv (F := F) P (X * Y)
  exact (blockMunnLinearEquiv_mul (F := F) P X Y).symm

/-- The sandwich bilinear forms of our model and of the Block-A model agree
(up to commuting the double sum). -/
lemma sandwich_eq_Munn_sandwich {B : Type*} [Ring B] [Algebra F B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) B) :
    sandwich (F := F) P = Zpd.MunnPaperM.sandwich (F := F) P := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [sandwich_apply, Zpd.MunnPaperM.sandwich_apply]
  rw [Finset.sum_comm]

/-- The zero-product tensor space agrees with the Block-A model. -/
lemma Z2Of_sandwich_eq_Munn_Z2Sand {B : Type*} [Ring B] [Algebra F B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) B) :
    Z2Of (sandwich (F := F) P) = Zpd.MunnPaperM.Z2Sand (F := F) P := by
  rw [sandwich_eq_Munn_sandwich (F := F) P]
  rfl

/-- The defect of the reduced sandwich form agrees with the Block-A defect. -/
lemma defectOf_sandwich_eq_Munn_defect {B : Type*} [Ring B] [Algebra F B]
    [FiniteDimensional F B] {n : ℕ} (P : Matrix (Fin n) (Fin n) B) :
    defectOf (sandwich (F := F) P) = Zpd.MunnPaperM.defect (F := F) P := by
  dsimp only [defectOf, Zpd.MunnPaperM.defect]
  rw [Z2Of_sandwich_eq_Munn_Z2Sand]
  have hlin : linOf (sandwich (F := F) P) = Zpd.MunnPaperM.sandwichLin (F := F) P := by
    dsimp only [linOf, Zpd.MunnPaperM.sandwichLin]
    rw [sandwich_eq_Munn_sandwich]
  rw [hlin]

/-- The reduced kernel-equality criterion is equivalent to zero product
determination of the Munn algebra. -/
lemma isZPDForm_sandwich_iff_Munn_zpd {B : Type*} [Ring B] [Algebra F B]
    [FiniteDimensional F B] {n : ℕ} (hn : 1 ≤ n)
    (P : Matrix (Fin n) (Fin n) B) :
    IsZPDForm (sandwich (F := F) P) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F B n P) := by
  rw [isZPDForm_iff_defectOf_eq_zero, defectOf_sandwich_eq_Munn_defect]
  exact (Zpd.MunnPaperM.paper_cor_zpd_iff_defect_zero (F := F) hn P).symm

/-- Foundation's `IsZPDAlgebra` expressed through the bilinear-form criterion
for the ambient multiplication. -/
lemma isZPDAlgebra_iff_isZPDBilin_mul {A : Type*} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := A) ↔
      Zpd.MunnPaperB.IsZPDBilin (F := F) (Research.Zpd.mulBilin (K := F) (A := A)) := by
  change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := A)) ↔ _
  rw [Research.Zpd.isZPD_iff_ker_eq, Zpd.MunnPaperB.isZPDBilin_iff_ker_eq]
  rfl

/-- The reduced kernel-equality criterion for a matrix over `M_k(D)` agrees
with the criterion for its block matrix over `D`. -/
lemma block_isZPDForm_sandwich_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    IsZPDForm (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) ↔
      IsZPDForm (sandwich (F := F) (B := D) (blockMatrixFin P)) := by
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hnk : 1 ≤ n * k := Nat.succ_le_of_lt (Nat.mul_pos hn0 hk0)
  rw [isZPDForm_sandwich_iff_Munn_zpd (F := F)
      (B := Matrix (Fin k) (Fin k) D) hn P,
    isZPDForm_sandwich_iff_Munn_zpd (F := F) (B := D)
      (n := n * k) hnk (blockMatrixFin P)]
  exact blockMunn_isZPDAlgebra_iff (F := F) P

/-- `D`-rank zero of the block matrix. -/
def blockRankZero {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) : Prop :=
  Module.finrank F (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P))) = 0

/-- `D`-rank one of the block matrix, expressed through the `F`-dimension of
the column-map range. -/
def blockRankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) : Prop :=
  Module.finrank F (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P))) =
    Module.finrank F D

/-- `D`-rank at least two of the block matrix. -/
def blockRankGeTwo {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) : Prop :=
  2 * Module.finrank F D ≤
    Module.finrank F (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P)))

/-- The zero bilinear map satisfies the reduced zpd criterion. -/
lemma isZPDForm_zero {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] :
    IsZPDForm (0 : V →ₗ[F] V →ₗ[F] W) := by
  have hzerolin : linOf (0 : V →ₗ[F] V →ₗ[F] W) = 0 := by
    apply TensorProduct.ext'
    intro x y
    change (0 : V →ₗ[F] V →ₗ[F] W) x y = 0
    simp only [LinearMap.zero_apply]
  have hZ2 : Z2Of (0 : V →ₗ[F] V →ₗ[F] W) = ⊤ := by
    rw [Z2Of]
    have hset : zeroProductSetOf (0 : V →ₗ[F] V →ₗ[F] W) =
        {t : V ⊗[F] V | ∃ (m : V) (n : V), m ⊗ₜ[F] n = t} := by
      ext t
      constructor
      · rintro ⟨x, y, _, rfl⟩
        exact ⟨x, y, rfl⟩
      · rintro ⟨x, y, rfl⟩
        exact ⟨x, y, by simp only [LinearMap.zero_apply], rfl⟩
    rw [hset, TensorProduct.span_tmul_eq_top]
  unfold IsZPDForm
  rw [hzerolin, LinearMap.ker_zero, hZ2]

/-- The zero sandwich matrix over a unital algebra is zpd. -/
lemma isZPDForm_sandwich_zero_matrix {B : Type*} [Ring B] [Algebra F B] {n : ℕ} :
    IsZPDForm (sandwich (F := F) (B := B) (0 : Matrix (Fin n) (Fin n) B)) := by
  have hs0 : sandwich (F := F) (B := B) (0 : Matrix (Fin n) (Fin n) B) = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (sandwich (F := F) (B := B) (0 : Matrix (Fin n) (Fin n) B) x) y = 0
    rw [sandwich_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro l _
    simp only [Matrix.zero_apply, mul_zero, zero_mul]
  rw [hs0]
  exact isZPDForm_zero

/-- Rank zero implies the reduced zpd criterion over `D`. -/
lemma isZPDForm_sandwich_of_rank_zero {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D)
    (h0 : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) = 0) :
    IsZPDForm (sandwich (F := F) (B := D) M) := by
  have hM0 : M = 0 := matrix_eq_zero_of_finrank_range_eq_zero M h0
  rw [hM0]
  exact isZPDForm_sandwich_zero_matrix

/-- `IsZPDBilin` (Block-B criterion) agrees with the reduced kernel equality. -/
lemma isZPDBilin_iff_isZPDForm {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (μ : V →ₗ[F] V →ₗ[F] W) :
    Zpd.MunnPaperB.IsZPDBilin (F := F) μ ↔ IsZPDForm μ := by
  rw [Zpd.MunnPaperB.isZPDBilin_iff_ker_eq]
  rfl

/-- Rank at least two implies the reduced zpd criterion over `D`. -/
lemma isZPDForm_sandwich_of_rank_ge_two {N : ℕ}
    (M : Matrix (Fin N) (Fin N) D)
    (h2 : 2 * Module.finrank F D ≤
      Module.finrank F (LinearMap.range (mulVecLinF (F := F) M))) :
    IsZPDForm (sandwich (F := F) (B := D) M) := by
  have hdvd := dvd_finrank_range_mulVecLinF (F := F) M
  let r := Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) /
    Module.finrank F D
  have hr_eq : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      r * Module.finrank F D := (Nat.div_mul_cancel hdvd).symm
  have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
  have hr2 : 2 ≤ r := by
    rw [hr_eq] at h2
    exact Nat.le_of_mul_le_mul_right h2 hdpos
  exact (isZPDBilin_iff_isZPDForm (F := F) (sandwich (F := F) (B := D) M)).mp
    (isZPDBilin_FPBilin_of_rank_ge_two (F := F) hr2 M hr_eq)

/-- Trichotomy of the `D`-rank of a block matrix. -/
lemma block_rank_cases {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    blockRankZero (F := F) P ∨ blockRankOne (F := F) P ∨
      blockRankGeTwo (F := F) P := by
  let q := Module.finrank F
    (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P))) /
    Module.finrank F D
  have hdvd := dvd_finrank_range_mulVecLinF (F := F) (blockMatrixFin P)
  have hq_eq : Module.finrank F
      (LinearMap.range (mulVecLinF (F := F) (blockMatrixFin P))) =
      q * Module.finrank F D := (Nat.div_mul_cancel hdvd).symm
  have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
  rcases q with _ | _ | q''
  · left
    dsimp only [blockRankZero]
    rw [hq_eq]
    simp only [Nat.zero_mul]
  · right
    left
    dsimp only [blockRankOne]
    rw [hq_eq]
    rw [Nat.one_mul]
  · right
    right
    dsimp only [blockRankGeTwo]
    rw [hq_eq]
    have hle : 2 ≤ Nat.succ (Nat.succ q'') := by
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        (Nat.le_add_left 2 q'' : 2 ≤ q'' + 2)
    exact Nat.mul_le_mul_right (Module.finrank F D) hle

/-- A component over `M_k(D)` satisfies the reduced zpd criterion exactly in
the three paper cases: `D`-rank zero, rank at least two, or rank one with
`dim_F D = 1`. -/
lemma component_isZPDForm_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    IsZPDForm (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) ↔
      blockRankZero (F := F) P ∨ blockRankGeTwo (F := F) P ∨
        (blockRankOne (F := F) P ∧ Module.finrank F D = 1) := by
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  constructor
  · intro hz
    by_contra hcrit
    have hnot0 : ¬ blockRankZero (F := F) P := by
      intro h0; exact hcrit (Or.inl h0)
    have hnot2 : ¬ blockRankGeTwo (F := F) P := by
      intro h2; exact hcrit (Or.inr (Or.inl h2))
    have hnot1 : ¬ (blockRankOne (F := F) P ∧ Module.finrank F D = 1) := by
      intro h1; exact hcrit (Or.inr (Or.inr h1))
    have h1 : blockRankOne (F := F) P := by
      rcases block_rank_cases (F := F) P with h0 | h1 | h2
      · exact absurd h0 hnot0
      · exact h1
      · exact absurd h2 hnot2
    have hdne1 : Module.finrank F D ≠ 1 := fun hd1 => hnot1 ⟨h1, hd1⟩
    have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
    have hdge2 : 2 ≤ Module.finrank F D := by
      by_contra hlt
      have hlt2 : Module.finrank F D < 2 := Nat.lt_of_not_ge hlt
      have hle1 : Module.finrank F D ≤ 1 := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_iff.mp hlt2
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hle1) with h0 | h1
      · exact (Nat.ne_of_gt hdpos) h0
      · exact hdne1 h1
    have hdef := paper_lem_rank_one_block (F := F) hn0 hk0 P h1
    have hkk : 0 < k * k := Nat.mul_pos hk0 hk0
    have hkkd : 0 < k * k * Module.finrank F D := Nat.mul_pos hkk hdpos
    have hpos : 0 < k * k * Module.finrank F D * (Module.finrank F D - 1) :=
      Nat.mul_pos hkkd (Nat.sub_pos_of_lt hdge2)
    have hzero : defectOf (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) = 0 :=
      (isZPDForm_iff_defectOf_eq_zero _).mp hz
    rw [hdef] at hzero
    exact (Nat.ne_of_gt hpos) hzero
  · intro hcrit
    rcases hcrit with h0 | h2 | ⟨h1, hd1⟩
    · exact (block_isZPDForm_sandwich_iff (F := F) hn hk P).mpr
        (isZPDForm_sandwich_of_rank_zero (F := F) (blockMatrixFin P) h0)
    · exact (block_isZPDForm_sandwich_iff (F := F) hn hk P).mpr
        (isZPDForm_sandwich_of_rank_ge_two (F := F) (blockMatrixFin P) h2)
    · have hdef := paper_lem_rank_one_block (F := F) hn0 hk0 P h1
      rw [hd1] at hdef
      have hzero : defectOf (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) = 0 := by
        rw [hdef]
        simp only [Nat.sub_self, mul_zero]
      exact (isZPDForm_iff_defectOf_eq_zero _).mpr hzero

/-- The contribution of a single component to the defect: rank-one blocks
contribute `k^2 d (d-1)`, all other ranks contribute zero. -/
noncomputable def blockRankOneContribution {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) : ℕ := by
  classical
  exact if blockRankOne (F := F) P then
    k * k * Module.finrank F D * (Module.finrank F D - 1) else 0

/-- Component defect formula: rank-one blocks contribute `k^2 d (d-1)`, all
other ranks contribute zero. -/
lemma component_defect_formula {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    defectOf (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) =
      blockRankOneContribution (F := F) P := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  by_cases h1 : blockRankOne (F := F) P
  · change defectOf (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) =
      if blockRankOne (F := F) P then
        k * k * Module.finrank F D * (Module.finrank F D - 1) else 0
    rw [if_pos h1]
    exact paper_lem_rank_one_block (F := F) hn0 hk0 P h1
  · change defectOf (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) =
      if blockRankOne (F := F) P then
        k * k * Module.finrank F D * (Module.finrank F D - 1) else 0
    rw [if_neg h1]
    have hz : IsZPDForm (sandwich (F := F) (B := Matrix (Fin k) (Fin k) D) P) := by
      rcases block_rank_cases (F := F) P with h0 | h1' | h2
      · exact (block_isZPDForm_sandwich_iff (F := F) hn hk P).mpr
          (isZPDForm_sandwich_of_rank_zero (F := F) (blockMatrixFin P) h0)
      · exact absurd h1' h1
      · exact (block_isZPDForm_sandwich_iff (F := F) hn hk P).mpr
          (isZPDForm_sandwich_of_rank_ge_two (F := F) (blockMatrixFin P) h2)
    exact (isZPDForm_iff_defectOf_eq_zero _).mp hz

end BlockIdentification

end MunnPaper
end Zpd


namespace Zpd
namespace MunnPaper

section SemisimpleProduct

/-- A finite product of full matrix algebras over a family of division
`F`-algebras. -/
abbrev MatProd (ι : Type*) (D : ι → Type*) (k : ι → ℕ) : Type _ :=
  ∀ i : ι, Matrix (Fin (k i)) (Fin (k i)) (D i)

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ}

/-- A finite-dimensional unital algebra is zpd iff the defect of its
ambient multiplication bilinear map vanishes. -/
lemma isZPDAlgebra_iff_defectOf_mulBilin {A : Type*} [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := A) ↔
      defectOf (Research.Zpd.mulBilin (K := F) (A := A)) = 0 := by
  change Research.Zpd.IsZPD (Research.Zpd.mulBilin (K := F) (A := A)) ↔ _
  rw [isZPD_iff_isZPDForm, isZPDForm_iff_defectOf_eq_zero]


/-- The `i`-th component of a matrix over a product of matrix algebras. -/
def componentMatrix {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (MatProd ι D k)) (i : ι) :
    Matrix (Fin n) (Fin n) (Matrix (Fin (k i)) (Fin (k i)) (D i)) :=
  fun j l => P j l i

/-- Swapping the arguments of a function into a finite product. -/
noncomputable def funSwapEquiv (α : Type*) (β : ι → Type*)
    [∀ i, AddCommGroup (β i)] [∀ i, Module F (β i)] :
    (α → ∀ i, β i) ≃ₗ[F] (∀ i, α → β i) where
  toFun f i a := f a i
  invFun g a i := g i a
  map_add' f g := by
    funext i a
    rfl
  map_smul' c f := by
    funext i a
    rfl
  left_inv f := by
    funext a i
    rfl
  right_inv g := by
    funext i a
    rfl

/-- The sandwich form over a product of matrix algebras is the product of
the component sandwich forms after swapping the two argument indices. -/
lemma sandwich_eq_prodBilin_component {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (MatProd ι D k))
    (x y : Fin n → MatProd ι D k) :
    sandwich (F := F) P x y =
      prodBilin (fun i => sandwich (F := F) (componentMatrix P i))
        (funSwapEquiv (F := F) (Fin n) (fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) x)
        (funSwapEquiv (F := F) (Fin n) (fun i => Matrix (Fin (k i)) (Fin (k i)) (D i)) y) := by
  funext i
  simp only [sandwich_apply, prodBilin, LinearMap.mk₂_apply, componentMatrix]
  change (∑ j : Fin n, ∑ l : Fin n, x j * P j l * y l) i =
    ∑ j : Fin n, ∑ l : Fin n, (x j i) * (P j l i) * (y l i)
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rfl

/-- The reduced defect over a product of matrix algebras is the sum of the
component reduced defects. -/
lemma defectOf_sandwich_prod {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (MatProd ι D k)) :
    defectOf (sandwich (F := F) P) =
      ∑ i : ι, defectOf (sandwich (F := F) (componentMatrix P i)) := by
  let μ : ∀ i, (Fin n → Matrix (Fin (k i)) (Fin (k i)) (D i)) →ₗ[F]
      (Fin n → Matrix (Fin (k i)) (Fin (k i)) (D i)) →ₗ[F]
        Matrix (Fin (k i)) (Fin (k i)) (D i) :=
    fun i => sandwich (F := F) (componentMatrix P i)
  let e := funSwapEquiv (F := F) (Fin n)
    (fun i => Matrix (Fin (k i)) (Fin (k i)) (D i))
  have h : ∀ x y : Fin n → MatProd ι D k,
      sandwich (F := F) P x y = prodBilin μ (e x) (e y) := by
    intro x y
    exact sandwich_eq_prodBilin_component (F := F) P x y
  rw [defectOf_eq_of_linearEquiv e (sandwich (F := F) P) (prodBilin μ) h]
  exact defectOf_prodBilin (F := F) μ

/-- Zero product determination of the product Munn algebra is equivalent to
zero product determination of every component Munn algebra. -/
lemma isZPDAlgebra_Munn_prod_iff {n : ℕ} (hn : 1 ≤ n)
    (P : Matrix (Fin n) (Fin n) (MatProd ι D k)) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Zpd.MunnPaperM.MunnAlg F (MatProd ι D k) n P) ↔
      ∀ i : ι, Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (Matrix (Fin (k i)) (Fin (k i)) (D i)) n
          (componentMatrix P i)) := by
  haveI : FiniteDimensional F (MatProd ι D k) := by infer_instance
  rw [← isZPDForm_sandwich_iff_Munn_zpd (F := F) (B := MatProd ι D k) hn P]
  let μ : ∀ i, (Fin n → Matrix (Fin (k i)) (Fin (k i)) (D i)) →ₗ[F]
      (Fin n → Matrix (Fin (k i)) (Fin (k i)) (D i)) →ₗ[F]
        Matrix (Fin (k i)) (Fin (k i)) (D i) :=
    fun i => sandwich (F := F) (componentMatrix P i)
  let e := funSwapEquiv (F := F) (Fin n)
    (fun i => Matrix (Fin (k i)) (Fin (k i)) (D i))
  have h : ∀ x y : Fin n → MatProd ι D k,
      sandwich (F := F) P x y = prodBilin μ (e x) (e y) := by
    intro x y
    exact sandwich_eq_prodBilin_component (F := F) P x y
  have h1 : IsZPDForm (sandwich (F := F) P) ↔ IsZPDForm (prodBilin μ) :=
    isZPDForm_iff_of_linearEquiv e (sandwich (F := F) P) (prodBilin μ) h
  rw [h1, isZPDForm_prodBilin_iff (F := F) μ]
  apply forall_congr'
  intro i
  change IsZPDForm (sandwich (F := F) (componentMatrix P i)) ↔
    Research.Zpd.IsZPDAlgebra (K := F)
      (A := Zpd.MunnPaperM.MunnAlg F (Matrix (Fin (k i)) (Fin (k i)) (D i)) n
        (componentMatrix P i))
  exact isZPDForm_sandwich_iff_Munn_zpd (F := F) (B :=
    Matrix (Fin (k i)) (Fin (k i)) (D i)) hn (componentMatrix P i)

/-- Ambient multiplication on a product of unital algebras is the product of
the ambient multiplications. -/
lemma mulBilin_prod_eq_prodBilin {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] :
    Research.Zpd.mulBilin (K := F) (A := ∀ i, A i) =
      prodBilin (fun i => Research.Zpd.mulBilin (K := F) (A := A i)) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  funext i
  rfl

/-- A product of finite-dimensional unital algebras is zpd iff every factor
is zpd. -/
lemma isZPDAlgebra_prod_iff {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, FiniteDimensional F (A i)] :
    Research.Zpd.IsZPDAlgebra (K := F) (A := ∀ i, A i) ↔
      ∀ i : ι, Research.Zpd.IsZPDAlgebra (K := F) (A := A i) := by
  haveI : FiniteDimensional F (∀ i, A i) := by infer_instance
  rw [isZPDAlgebra_iff_defectOf_mulBilin (F := F) (A := ∀ i, A i)]
  have hdef : defectOf (Research.Zpd.mulBilin (K := F) (A := ∀ i, A i)) =
      ∑ i : ι, defectOf (Research.Zpd.mulBilin (K := F) (A := A i)) := by
    rw [mulBilin_prod_eq_prodBilin]
    exact defectOf_prodBilin (F := F) (fun i => Research.Zpd.mulBilin (K := F) (A := A i))
  rw [hdef]
  constructor
  · intro h i
    exact (isZPDAlgebra_iff_defectOf_mulBilin (F := F) (A := A i)).mpr
      ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i))
  · intro h
    apply Finset.sum_eq_zero_iff.mpr
    intro i _
    exact (isZPDAlgebra_iff_defectOf_mulBilin (F := F) (A := A i)).mp (h i)

end SemisimpleProduct

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section DivisionCriteria

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- Multiplication on a division algebra is surjective, so the linearization
of its multiplication map has full image. -/
lemma range_linOf_mulBilin_division_eq_top :
    LinearMap.range (linOf (Research.Zpd.mulBilin (K := F) (A := D))) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro z
  refine ⟨(1 : D) ⊗ₜ[F] z, ?_⟩
  change (1 : D) * z = z
  exact one_mul z

/-- The zero-product tensor span of multiplication in a division algebra is
zero, because the only zero products involve a zero factor. -/
lemma Z2Of_mulBilin_division_eq_bot :
    Z2Of (Research.Zpd.mulBilin (K := F) (A := D)) = ⊥ := by
  rw [Z2Of, Submodule.span_eq_bot]
  intro t ht
  rcases ht with ⟨x, y, hxy, rfl⟩
  rcases mul_eq_zero.mp hxy with rfl | rfl
  · exact TensorProduct.zero_tmul (R := F) (M := D) (N := D) y
  · exact TensorProduct.tmul_zero (R := F) (M := D) (N := D) x

/-- The defect of the multiplication map of a division algebra is
`d (d - 1)`. -/
lemma defectOf_mulBilin_division :
    defectOf (Research.Zpd.mulBilin (K := F) (A := D)) =
      Module.finrank F D * (Module.finrank F D - 1) := by
  let μ := Research.Zpd.mulBilin (K := F) (A := D)
  have hrange := range_linOf_mulBilin_division_eq_top (F := F) (D := D)
  have hsurj : Function.Surjective (linOf μ) :=
    LinearMap.range_eq_top.mp hrange
  have hker := finrank_ker_eq_sub_of_surjective (linOf μ) hsurj
  have hZ2 : Module.finrank F (Z2Of μ) = 0 := by
    rw [show Z2Of μ = ⊥ from Z2Of_mulBilin_division_eq_bot (F := F) (D := D)]
    exact finrank_bot F (D ⊗[F] D)
  unfold defectOf
  rw [hker, hZ2, Nat.sub_zero, Module.finrank_tensorProduct]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- A finite-dimensional division algebra is zero product determined iff its
`F`-dimension is one. -/
lemma division_isZPDForm_mulBilin_iff :
    IsZPDForm (Research.Zpd.mulBilin (K := F) (A := D)) ↔
      Module.finrank F D = 1 := by
  rw [isZPDForm_iff_defectOf_eq_zero, defectOf_mulBilin_division]
  have hdpos : 0 < Module.finrank F D := finrank_pos_of_division
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h0 | h1
    · exact absurd h0 (Nat.ne_of_gt hdpos)
    · have hle : Module.finrank F D ≤ 1 := Nat.sub_eq_zero_iff_le.mp h1
      exact le_antisymm hle (Nat.succ_le_of_lt hdpos)
  · intro hd1
    rw [hd1]

/-- A finite-dimensional division algebra is zero product determined iff its
`F`-dimension is one. -/
lemma division_isZPDAlgebra_iff_finrank_eq_one :
    Research.Zpd.IsZPDAlgebra (K := F) (A := D) ↔ Module.finrank F D = 1 := by
  rw [isZPDAlgebra_iff_isZPDBilin_mul, isZPDBilin_iff_isZPDForm,
    division_isZPDForm_mulBilin_iff]

/-- The `F`-linear equivalence `M_1(D) ≃ₗ[F] D` given by the unique entry. -/
noncomputable def matrixOneLinearEquiv :
    Matrix (Fin 1) (Fin 1) D ≃ₗ[F] D where
  toFun M := M 0 0
  invFun d := fun _ _ => d
  map_add' M N := rfl
  map_smul' c M := rfl
  left_inv M := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv d := rfl

/-- The unique-entry equivalence is multiplicative. -/
lemma matrixOneLinearEquiv_mul (M N : Matrix (Fin 1) (Fin 1) D) :
    matrixOneLinearEquiv (F := F) (M * N) =
      matrixOneLinearEquiv (F := F) M * matrixOneLinearEquiv (F := F) N := by
  change (M * N) 0 0 = M 0 0 * N 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_one]

/-- `M_1(D)` is zero product determined iff `D` is. -/
lemma matrix_one_isZPDAlgebra_iff :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Matrix (Fin 1) (Fin 1) D) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := D) := by
  rw [isZPDAlgebra_iff_isZPDBilin_mul, isZPDAlgebra_iff_isZPDBilin_mul]
  refine Zpd.MunnPaperB.isZPDBilin_congr_equiv (F := F)
    (matrixOneLinearEquiv (F := F) (D := D))
    (matrixOneLinearEquiv (F := F) (D := D))
    (Research.Zpd.mulBilin (K := F) (A := Matrix (Fin 1) (Fin 1) D))
    (Research.Zpd.mulBilin (K := F) (A := D)) ?_
  intro M N
  change matrixOneLinearEquiv (F := F) M * matrixOneLinearEquiv (F := F) N =
    matrixOneLinearEquiv (F := F) (M * N)
  exact (matrixOneLinearEquiv_mul (F := F) M N).symm

/-- A full matrix algebra `M_k(D)` over a division algebra is zpd exactly when
`k ≠ 1` or `D = F` (i.e. `dim_F D = 1`). -/
lemma matrix_isZPDAlgebra_iff (k : ℕ) (hk : 1 ≤ k) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := Matrix (Fin k) (Fin k) D) ↔
      (k = 1 → Module.finrank F D = 1) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [matrix_one_isZPDAlgebra_iff, division_isZPDAlgebra_iff_finrank_eq_one]
    constructor
    · intro h _
      exact h
    · intro h
      exact h rfl
  · have hkge2 : 2 ≤ k := by
      by_contra hlt
      have hlt' : k < 2 := Nat.lt_of_not_ge hlt
      have hle : k ≤ 1 := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_iff.mp hlt'
      exact hk1 (le_antisymm hle hk)
    constructor
    · intro _ h
      exact absurd h hk1
    · intro _
      exact Zpd.MunnPaperB.matrix_isZPDAlgebra (F := F) (A := D) (r := k) hkge2

end DivisionCriteria

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section SemisimpleMain

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ}

/-- The finite-dimensional semisimple coefficient algebra over a product of
division algebras is zpd exactly when every one-dimensional matrix factor has
scalar division component. -/
lemma MatProd_isZPDAlgebra_iff (hk : ∀ i, 1 ≤ k i) :
    Research.Zpd.IsZPDAlgebra (K := F) (A := MatProd ι D k) ↔
      ∀ i : ι, k i = 1 → Module.finrank F (D i) = 1 := by
  rw [isZPDAlgebra_prod_iff (F := F)
    (A := fun i => Matrix (Fin (k i)) (Fin (k i)) (D i))]
  apply forall_congr'
  intro i
  exact matrix_isZPDAlgebra_iff (F := F) (D := D i) (k i) (hk i)

/-- The core statements of `thm:semisimple`: the coefficient algebra criterion,
the defect formula and the Munn algebra zpd criterion. -/
theorem paper_thm_semisimple_core {n : ℕ} (hn : 1 ≤ n) (hk : ∀ i, 1 ≤ k i)
    (P : Matrix (Fin n) (Fin n) (MatProd ι D k)) :
    (Research.Zpd.IsZPDAlgebra (K := F) (A := MatProd ι D k) ↔
      ∀ i : ι, k i = 1 → Module.finrank F (D i) = 1) ∧
    (defectOf (sandwich (F := F) P) =
      ∑ i : ι, blockRankOneContribution (F := F) (componentMatrix P i)) ∧
    (Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F (MatProd ι D k) n P) ↔
      ∀ i : ι, blockRankZero (F := F) (componentMatrix P i) ∨
        blockRankGeTwo (F := F) (componentMatrix P i) ∨
        (blockRankOne (F := F) (componentMatrix P i) ∧
          Module.finrank F (D i) = 1)) := by
  refine ⟨MatProd_isZPDAlgebra_iff (F := F) (D := D) (k := k) hk, ?_, ?_⟩
  · rw [defectOf_sandwich_prod (F := F) P]
    apply Finset.sum_congr rfl
    intro i _
    exact component_defect_formula (F := F) hn (hk i) (componentMatrix P i)
  · rw [isZPDAlgebra_Munn_prod_iff (F := F) hn P]
    apply forall_congr'
    intro i
    rw [← isZPDForm_sandwich_iff_Munn_zpd (F := F) hn (componentMatrix P i)]
    exact component_isZPDForm_iff (F := F) hn (hk i) (componentMatrix P i)

end SemisimpleMain

end MunnPaper
end Zpd