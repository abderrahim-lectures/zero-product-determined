import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Research.Zpd.MunnSemisimple

open Research.Zpd

/-!
# Wedderburn–Artin transfer for `thm:semisimple`

This file records that Mathlib 4.37 contains the Wedderburn–Artin theorem
(`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite` in
`Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean`) and transfers the core
statements of `thm:semisimple` (parts (i), (ii), (iii)) from the product model
`Zpd.MunnPaper.MatProd` to an arbitrary finite-dimensional semisimple
`F`-algebra `B` equipped with an algebra equivalence
`e : B ≃ₐ[F] MatProd ι D k`.

All declarations live in `Zpd.MunnPaper` and are independent of the canonical
`Zpd.Munn`/`Zpd.MunnB` namespaces.
-/

open scoped TensorProduct Matrix
open LinearMap

set_option linter.unusedSectionVars false

universe u v w x

namespace Zpd
namespace MunnPaper

/-! ## Transport of zpd along an algebra equivalence -/

section AlgEquivZPD

variable {F : Type u} [Field F] {A A' : Type*} [Ring A] [Algebra F A]
  [Ring A'] [Algebra F A']

/-- A linear equivalence `e : A ≃ₗ[F] A'` intertwining two bilinear
multiplications transports zero product determination `IsZPD` from `A` to
`A'`. -/
lemma isZPD_of_linearEquiv_intertwine (e : A ≃ₗ[F] A')
    {μ : A →ₗ[F] A →ₗ[F] A} {μ' : A' →ₗ[F] A' →ₗ[F] A'}
    (he : ∀ x y : A, e (μ x y) = μ' (e x) (e y))
    (h : Research.Zpd.IsZPD μ) : Research.Zpd.IsZPD μ' := by
  -- Pull a bilinear form on `A'` back to `A` along `e`.
  intro φ' hφ'
  let φ : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ' (e x) (e y))
      (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add])
      (by intro c x y; simp only [map_smul, smul_eq_mul])
  -- The pulled-back form vanishes on zero products because `e` intertwines `μ`.
  have hφzero : ∀ x y : A, μ x y = 0 → φ x y = 0 := by
    intro x y hxy
    have h1 : μ' (e x) (e y) = 0 := by
      rw [← he x y, hxy, map_zero]
    exact hφ' (e x) (e y) h1
  -- Apply zpd of `μ` to obtain a functional on the image of `μ`.
  obtain ⟨τ, hτ⟩ := h φ hφzero
  refine ⟨τ.comp e.symm.toLinearMap, ?_⟩
  intro x' y'
  set x : A := e.symm x' with hxdef
  set y : A := e.symm y' with hydef
  have hx : e x = x' := e.apply_symm_apply x'
  have hy : e y = y' := e.apply_symm_apply y'
  have hval : φ x y = φ' x' y' := by
    simp only [φ, LinearMap.mk₂_apply, hx, hy]
  have heq : e.symm (μ' x' y') = μ x y := by
    rw [← hx, ← hy, ← he x y, e.symm_apply_apply]
  change φ' x' y' = τ (e.symm (μ' x' y'))
  calc φ' x' y' = φ x y := hval.symm
    _ = τ (μ x y) := hτ x y
    _ = τ (e.symm (μ' x' y')) := by rw [heq]

/-- Equivalence version of `isZPD_of_linearEquiv_intertwine`. -/
lemma isZPD_iff_linearEquiv_intertwine (e : A ≃ₗ[F] A')
    {μ : A →ₗ[F] A →ₗ[F] A} {μ' : A' →ₗ[F] A' →ₗ[F] A'}
    (he : ∀ x y : A, e (μ x y) = μ' (e x) (e y)) :
    Research.Zpd.IsZPD μ ↔ Research.Zpd.IsZPD μ' := by
  constructor
  · exact isZPD_of_linearEquiv_intertwine e he
  · -- The inverse equivalence intertwines the multiplications in the other direction.
    apply isZPD_of_linearEquiv_intertwine e.symm
    intro x' y'
    have h := he (e.symm x') (e.symm y')
    simp only [e.apply_symm_apply] at h
    rw [← h, e.symm_apply_apply]

/-- Zero product determination of a unital algebra is invariant under an
`F`-algebra equivalence. -/
lemma isZPDAlgebra_congr_algEquiv (e : A ≃ₐ[F] A') :
    Research.Zpd.IsZPDAlgebra (K := F) (A := A) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := A') := by
  -- The multiplication bilinear maps are intertwined by `map_mul`.
  exact isZPD_iff_linearEquiv_intertwine e.toLinearEquiv
    (fun x y => map_mul e x y)

end AlgEquivZPD

/-! ## Transport of the defect along a codomain equivalence -/

section DefectCodomain

variable {F : Type u} [Field F] {V W W' : Type*}
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']

/-- If a linear equivalence `L : W ≃ₗ[F] W'` identifies the values of two
bilinear maps `μ` and `μ'`, then their reduced defects agree. -/
lemma defectOf_congr_codomain (L : W ≃ₗ[F] W')
    (μ : V →ₗ[F] V →ₗ[F] W) (μ' : V →ₗ[F] V →ₗ[F] W')
    (h : ∀ x y : V, μ' x y = L (μ x y)) :
    defectOf μ = defectOf μ' := by
  -- The linearizations are related by postcomposition with `L`.
  have hlin : linOf μ' = L.toLinearMap.comp (linOf μ) := by
    apply TensorProduct.ext'
    intro x y
    change μ' x y = L (μ x y)
    exact h x y
  -- Postcomposition by an injective map preserves kernels.
  have hker : LinearMap.ker (linOf μ') = LinearMap.ker (linOf μ) := by
    ext t
    simp only [LinearMap.mem_ker, hlin, LinearMap.comp_apply]
    constructor
    · intro ht
      apply L.injective
      rw [map_zero]
      exact ht
    · intro ht
      rw [ht, map_zero]
  -- The zero-product pure tensors are the same because `L` is injective.
  have hZ2 : Z2Of μ' = Z2Of μ := by
    have hset : zeroProductSetOf μ' = zeroProductSetOf μ := by
      ext t
      simp only [zeroProductSetOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hxy, rfl⟩
        refine ⟨x, y, ?_, rfl⟩
        apply L.injective
        rw [← h x y, hxy, map_zero]
      · rintro ⟨x, y, hxy, rfl⟩
        exact ⟨x, y, by rw [h x y, hxy, map_zero], rfl⟩
    rw [Z2Of, Z2Of, hset]
  -- Combine the two invariant dimensions.
  unfold defectOf
  rw [hker, hZ2]

end DefectCodomain

/-! ## The sandwich bilinear form under a coefficient algebra equivalence -/

section SandwichAlgEquiv

variable {F : Type u} [Field F] {B B' : Type*} [Ring B] [Algebra F B]
  [Ring B'] [Algebra F B']

/-- Entrywise action of an algebra equivalence on row vectors of length `n`. -/
noncomputable def vecMapEquiv (e : B ≃ₐ[F] B') (n : ℕ) :
    (Fin n → B) ≃ₗ[F] (Fin n → B') :=
  LinearEquiv.piCongrRight (fun _ : Fin n => e.toLinearEquiv)

/-- Evaluation of `vecMapEquiv` is entrywise application of `e`. -/
@[simp] lemma vecMapEquiv_apply (e : B ≃ₐ[F] B') (n : ℕ)
    (x : Fin n → B) (j : Fin n) :
    vecMapEquiv (F := F) e n x j = e (x j) := rfl

/-- The sandwich form `F_P` is transported by an algebra equivalence of the
coefficient algebra to the sandwich form of the mapped matrix. -/
lemma sandwich_map_algEquiv {n : ℕ} (e : B ≃ₐ[F] B')
    (P : Matrix (Fin n) (Fin n) B) (x y : Fin n → B) :
    sandwich (F := F) (e.mapMatrix P) (vecMapEquiv (F := F) e n x)
        (vecMapEquiv (F := F) e n y) =
      e (sandwich (F := F) P x y) := by
  -- Expand both sandwich forms and move `e` through sums and products.
  rw [sandwich_apply, sandwich_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_mul, vecMapEquiv_apply, vecMapEquiv_apply]
  have hentry : (e.mapMatrix P) j k = e (P j k) := by
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
  rw [hentry]

/-- The reduced defect `defectOf (sandwich P)` is invariant under an algebra
equivalence of the coefficient algebra. -/
lemma defectOf_sandwich_congr_algEquiv [FiniteDimensional F B]
    [FiniteDimensional F B'] {n : ℕ} (e : B ≃ₐ[F] B')
    (P : Matrix (Fin n) (Fin n) B) :
    defectOf (sandwich (F := F) P) =
      defectOf (sandwich (F := F) (e.mapMatrix P)) := by
  -- First view `e ∘ sandwich P` as a bilinear map into `B'`.
  let μe : (Fin n → B) →ₗ[F] (Fin n → B) →ₗ[F] B' :=
    LinearMap.mk₂ F (fun x y => e (sandwich (F := F) P x y))
      (by
        intro x₁ x₂ y
        simp only [map_add, LinearMap.add_apply])
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply])
      (by
        intro x y₁ y₂
        simp only [map_add])
      (by
        intro c x y
        simp only [map_smul])
  -- The codomain equivalence `e` does not change the defect.
  have h1 : defectOf (sandwich (F := F) P) = defectOf μe :=
    defectOf_congr_codomain e.toLinearEquiv (sandwich (F := F) P) μe
      (fun x y => rfl)
  -- The row equivalence `vecMapEquiv e n` transports `μe` to `sandwich (e.mapMatrix P)`.
  have h2 : defectOf μe = defectOf (sandwich (F := F) (e.mapMatrix P)) :=
    defectOf_eq_of_linearEquiv (vecMapEquiv (F := F) e n) μe
      (sandwich (F := F) (e.mapMatrix P))
      (fun x y => (sandwich_map_algEquiv e P x y).symm)
  exact h1.trans h2

/-- The reduced kernel criterion and the zero-product property of the Munn
algebra `M(B,P)` are invariant under a coefficient algebra equivalence. -/
lemma munn_isZPDAlgebra_congr_algEquiv [FiniteDimensional F B]
    [FiniteDimensional F B'] {n : ℕ} (hn : 1 ≤ n)
    (e : B ≃ₐ[F] B') (P : Matrix (Fin n) (Fin n) B) :
    Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B' n (e.mapMatrix P)) := by
  -- Both sides are equivalent to the reduced kernel criterion, which is
  -- equivalent to vanishing of the defect, and the defect is invariant.
  have hdef := defectOf_sandwich_congr_algEquiv (F := F) e P
  have hform : IsZPDForm (sandwich (F := F) P) ↔
      IsZPDForm (sandwich (F := F) (e.mapMatrix P)) := by
    rw [isZPDForm_iff_defectOf_eq_zero, isZPDForm_iff_defectOf_eq_zero, hdef]
  rw [← isZPDForm_sandwich_iff_Munn_zpd (F := F) (B := B) hn P,
    ← isZPDForm_sandwich_iff_Munn_zpd (F := F) (B := B') hn (e.mapMatrix P)]
  exact hform

end SandwichAlgEquiv

/-! ## Wedderburn–Artin decomposition and the transfer of `thm:semisimple` -/

section SemisimpleTransfer

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]
  [FiniteDimensional F B]
  {ι : Type w} [Fintype ι] [DecidableEq ι]
  {D : ι → Type x} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ}

/-- Transfer of `thm:semisimple` (i), (ii), (iii) from the product model
`MatProd ι D k` to a coefficient algebra `B` equipped with an algebra
equivalence `e : B ≃ₐ[F] MatProd ι D k`. -/
theorem paper_thm_semisimple_of_algEquiv
    (e : B ≃ₐ[F] MatProd ι D k) (hk : ∀ i, 1 ≤ k i)
    {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) B) :
    (Research.Zpd.IsZPDAlgebra (K := F) (A := B) ↔
      ∀ i : ι, k i = 1 → Module.finrank F (D i) = 1) ∧
    (defectOf (sandwich (F := F) P) =
      ∑ i : ι, blockRankOneContribution (F := F)
        (componentMatrix (e.mapMatrix P) i)) ∧
    (Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      ∀ i : ι, blockRankZero (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        blockRankGeTwo (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        (blockRankOne (F := F) (componentMatrix (e.mapMatrix P) i) ∧
          Module.finrank F (D i) = 1)) := by
  -- Core statements already proved for the product model.
  have hcore := paper_thm_semisimple_core (F := F) (D := D) (k := k)
    hn hk (e.mapMatrix P)
  refine ⟨?_, ?_, ?_⟩
  · -- Part (i): transport `IsZPDAlgebra` along `e`.
    exact (isZPDAlgebra_congr_algEquiv (F := F) e).trans hcore.1
  · -- Part (ii): invariant defect plus the product-model defect formula.
    rw [defectOf_sandwich_congr_algEquiv (F := F) e P]
    exact hcore.2.1
  · -- Part (iii): invariant Munn zpd plus the product-model criterion.
    rw [munn_isZPDAlgebra_congr_algEquiv (F := F) hn e P]
    exact hcore.2.2

end SemisimpleTransfer

/-! ## Existence of a Wedderburn–Artin decomposition (Mathlib) -/

section WedderburnArtin

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]

/-- Every finite-dimensional semisimple `F`-algebra `B` admits a
Wedderburn–Artin decomposition as a finite product of matrix algebras over
finite-dimensional division `F`-algebras. This is Mathlib's
`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite`. -/
theorem exists_wedderburn_decomposition [IsSemisimpleRing B]
    [FiniteDimensional F B] :
    ∃ (m : ℕ) (D : Fin m → Type v) (d : Fin m → ℕ)
      (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i))
      (_ : ∀ i, FiniteDimensional F (D i)) (_ : ∀ i, NeZero (d i)),
      Nonempty (B ≃ₐ[F] MatProd (Fin m) D d) := by
  -- Direct invocation of Mathlib's Wedderburn–Artin theorem, finite case.
  obtain ⟨m, D, d, hD, hAlg, hFin, hd, he⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite (R₀ := F) (R := B)
  exact ⟨m, D, d, hD, hAlg, hFin, hd, he⟩

/-- Existential form of `thm:semisimple` (i), (ii), (iii) for every
finite-dimensional semisimple `F`-algebra `B`, obtained by combining Mathlib's
Wedderburn–Artin theorem with `paper_thm_semisimple_of_algEquiv`. -/
theorem paper_thm_semisimple_exists [IsSemisimpleRing B]
    [FiniteDimensional F B] {n : ℕ} (hn : 1 ≤ n)
    (P : Matrix (Fin n) (Fin n) B) :
    ∃ (m : ℕ) (D : Fin m → Type v) (d : Fin m → ℕ)
      (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i))
      (_ : ∀ i, FiniteDimensional F (D i)) (_ : ∀ i, 1 ≤ d i)
      (e : B ≃ₐ[F] MatProd (Fin m) D d),
      (Research.Zpd.IsZPDAlgebra (K := F) (A := B) ↔
        ∀ i : Fin m, d i = 1 → Module.finrank F (D i) = 1) ∧
      (defectOf (sandwich (F := F) P) =
        ∑ i : Fin m, blockRankOneContribution (F := F)
          (componentMatrix (e.mapMatrix P) i)) ∧
      (Research.Zpd.IsZPDAlgebra (K := F)
          (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
        ∀ i : Fin m, blockRankZero (F := F) (componentMatrix (e.mapMatrix P) i) ∨
          blockRankGeTwo (F := F) (componentMatrix (e.mapMatrix P) i) ∨
          (blockRankOne (F := F) (componentMatrix (e.mapMatrix P) i) ∧
            Module.finrank F (D i) = 1)) := by
  -- Extract a decomposition from Mathlib's Wedderburn–Artin theorem.
  obtain ⟨m, D, d, hD, hAlg, hFin, hd, ⟨e⟩⟩ :=
    exists_wedderburn_decomposition (F := F) (B := B)
  -- Register the division/algebra/finite-dimensional structure as instances;
  -- `letI` keeps the original witnesses definitionally available.
  letI : ∀ i, DivisionRing (D i) := hD
  letI : ∀ i, Algebra F (D i) := hAlg
  letI : ∀ i, FiniteDimensional F (D i) := hFin
  -- `NeZero (d i)` gives `1 ≤ d i`.
  have hk : ∀ i, 1 ≤ d i := fun i =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (d i))
  -- Apply the fixed-decomposition transfer theorem.
  exact ⟨m, D, d, hD, hAlg, hFin, hk, e,
    paper_thm_semisimple_of_algEquiv (F := F) (B := B) (D := D) (k := d) e hk hn P⟩

end WedderburnArtin

/-! ## Conditional transfer of `thm:semisimple` (iv): zero-product balancedness -/

section ZPBTransfer

variable {F : Type u} [Field F] {B B' : Type*} [Ring B] [Algebra F B]
  [Ring B'] [Algebra F B']

/-- `vecMapEquiv` commutes with left multiplication of row vectors by a matrix. -/
lemma vecMap_rowMul (e : B ≃ₐ[F] B') {n : ℕ} (u : Fin n → B)
    (M : Matrix (Fin n) (Fin n) B) :
    vecMapEquiv (F := F) e n (Zpd.MunnPaperM.rowMul u M) =
      Zpd.MunnPaperM.rowMul (vecMapEquiv (F := F) e n u) (e.mapMatrix M) := by
  -- Compare entries and push `e` through the finite sum and product.
  funext k
  simp only [vecMapEquiv_apply, Zpd.MunnPaperM.rowMul_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  have hentry : (e.mapMatrix M) j k = e (M j k) := by
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
  rw [hentry]

/-- `vecMapEquiv` commutes with right multiplication of column vectors by a matrix. -/
lemma vecMap_colMul (e : B ≃ₐ[F] B') {n : ℕ}
    (M : Matrix (Fin n) (Fin n) B) (v : Fin n → B) :
    vecMapEquiv (F := F) e n (Zpd.MunnPaperM.colMul M v) =
      Zpd.MunnPaperM.colMul (e.mapMatrix M) (vecMapEquiv (F := F) e n v) := by
  -- Compare entries and push `e` through the finite sum and product.
  funext j
  simp only [vecMapEquiv_apply, Zpd.MunnPaperM.colMul_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  have hentry : (e.mapMatrix M) j k = e (M j k) := by
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
  rw [hentry]

/-- The sandwich form in the `MunnPaperM` model is transported by `e`. -/
lemma sandwich_Munn_map_algEquiv {n : ℕ} (e : B ≃ₐ[F] B')
    (P : Matrix (Fin n) (Fin n) B) (x y : Fin n → B) :
    Zpd.MunnPaperM.sandwich (F := F) (e.mapMatrix P)
        (vecMapEquiv (F := F) e n x) (vecMapEquiv (F := F) e n y) =
      e (Zpd.MunnPaperM.sandwich (F := F) P x y) := by
  -- Rewrite the `MunnPaperM` sandwich to the `MunnPaper` sandwich.
  rw [← sandwich_eq_Munn_sandwich (F := F) P,
    ← sandwich_eq_Munn_sandwich (F := F) (e.mapMatrix P)]
  exact sandwich_map_algEquiv e P x y

/-- The zero-product tensor subspace `Z_2(F_P)` is transported along
`TensorProduct.congr (vecMapEquiv e n) (vecMapEquiv e n)`. -/
lemma map_Z2Sand_vecMapEquiv {n : ℕ} (e : B ≃ₐ[F] B')
    (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map
        (TensorProduct.congr (vecMapEquiv (F := F) e n)
          (vecMapEquiv (F := F) e n)).toLinearMap
        (Zpd.MunnPaperM.Z2Sand (F := F) P) =
      Zpd.MunnPaperM.Z2Sand (F := F) (e.mapMatrix P) := by
  let E := TensorProduct.congr (vecMapEquiv (F := F) e n)
    (vecMapEquiv (F := F) e n)
  -- `E` sends a pure tensor to the pure tensor of the mapped vectors.
  have htmul : ∀ u v : Fin n → B,
      E.toLinearMap (u ⊗ₜ[F] v) = vecMapEquiv (F := F) e n u ⊗ₜ[F]
        vecMapEquiv (F := F) e n v := by
    intro u v
    exact TensorProduct.congr_tmul (vecMapEquiv (F := F) e n)
      (vecMapEquiv (F := F) e n) u v
  -- The image of the generating set is the generating set for `e.mapMatrix P`.
  have hset : E.toLinearMap '' {t : (Fin n → B) ⊗[F] (Fin n → B) |
        ∃ u v : Fin n → B,
          Zpd.MunnPaperM.sandwich (F := F) P u v = 0 ∧ t = u ⊗ₜ[F] v} =
      {t : (Fin n → B') ⊗[F] (Fin n → B') |
        ∃ u v : Fin n → B',
          Zpd.MunnPaperM.sandwich (F := F) (e.mapMatrix P) u v = 0 ∧
            t = u ⊗ₜ[F] v} := by
    ext t
    constructor
    · rintro ⟨s, ⟨u, v, huv, rfl⟩, hst⟩
      refine ⟨vecMapEquiv (F := F) e n u, vecMapEquiv (F := F) e n v, ?_, ?_⟩
      · -- `E (u ⊗ v)` has sandwich value `e (sandwich P u v) = 0`.
        rw [sandwich_Munn_map_algEquiv e P u v, huv, map_zero]
      · rw [← hst]
        exact htmul u v
    · rintro ⟨u', v', huv, rfl⟩
      let u : Fin n → B := (vecMapEquiv (F := F) e n).symm u'
      let v : Fin n → B := (vecMapEquiv (F := F) e n).symm v'
      have hu : vecMapEquiv (F := F) e n u = u' :=
        (vecMapEquiv (F := F) e n).apply_symm_apply u'
      have hv : vecMapEquiv (F := F) e n v = v' :=
        (vecMapEquiv (F := F) e n).apply_symm_apply v'
      have hzero : Zpd.MunnPaperM.sandwich (F := F) P u v = 0 := by
        apply e.injective
        rw [map_zero, ← sandwich_Munn_map_algEquiv e P u v, hu, hv, huv]
      refine ⟨u ⊗ₜ[F] v, ⟨u, v, hzero, rfl⟩, ?_⟩
      rw [htmul, hu, hv]
  -- Unfold the spans and rewrite the image of the generating set.
  change Submodule.map E.toLinearMap
    (Submodule.span F {t : (Fin n → B) ⊗[F] (Fin n → B) |
      ∃ u v : Fin n → B,
        Zpd.MunnPaperM.sandwich (F := F) P u v = 0 ∧ t = u ⊗ₜ[F] v}) =
    Submodule.span F {t : (Fin n → B') ⊗[F] (Fin n → B') |
      ∃ u v : Fin n → B',
        Zpd.MunnPaperM.sandwich (F := F) (e.mapMatrix P) u v = 0 ∧
          t = u ⊗ₜ[F] v}
  rw [Submodule.map_span, hset]

/-- The associator tensor space `T(F_P)` is transported along
`TensorProduct.congr (vecMapEquiv e n) (vecMapEquiv e n)`. -/
lemma map_TSand_vecMapEquiv {n : ℕ} (e : B ≃ₐ[F] B')
    (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map
        (TensorProduct.congr (vecMapEquiv (F := F) e n)
          (vecMapEquiv (F := F) e n)).toLinearMap
        (Zpd.MunnPaperM.TSand (F := F) P) =
      Zpd.MunnPaperM.TSand (F := F) (e.mapMatrix P) := by
  let E := TensorProduct.congr (vecMapEquiv (F := F) e n)
    (vecMapEquiv (F := F) e n)
  -- `E` sends a pure tensor to the pure tensor of the mapped vectors.
  have htmul : ∀ u v : Fin n → B,
      E.toLinearMap (u ⊗ₜ[F] v) = vecMapEquiv (F := F) e n u ⊗ₜ[F]
        vecMapEquiv (F := F) e n v := by
    intro u v
    exact TensorProduct.congr_tmul (vecMapEquiv (F := F) e n)
      (vecMapEquiv (F := F) e n) u v
  -- The image of the generating set is the generating set for `e.mapMatrix P`.
  have hset : E.toLinearMap '' {t : (Fin n → B) ⊗[F] (Fin n → B) |
        ∃ (u v : Fin n → B) (Y : Matrix (Fin n) (Fin n) B),
          t = Zpd.MunnPaperM.rowMul (Zpd.MunnPaperM.rowMul u P) Y ⊗ₜ[F] v -
            u ⊗ₜ[F] Zpd.MunnPaperM.colMul Y (Zpd.MunnPaperM.colMul P v)} =
      {t : (Fin n → B') ⊗[F] (Fin n → B') |
        ∃ (u v : Fin n → B') (Y : Matrix (Fin n) (Fin n) B'),
          t = Zpd.MunnPaperM.rowMul (Zpd.MunnPaperM.rowMul u (e.mapMatrix P)) Y ⊗ₜ[F] v -
            u ⊗ₜ[F] Zpd.MunnPaperM.colMul Y (Zpd.MunnPaperM.colMul (e.mapMatrix P) v)} := by
    ext t
    constructor
    · rintro ⟨s, ⟨u, v, Y, rfl⟩, hst⟩
      refine ⟨vecMapEquiv (F := F) e n u, vecMapEquiv (F := F) e n v,
        e.mapMatrix Y, ?_⟩
      rw [← hst]
      -- Push `E` through the tensor difference.
      rw [map_sub, htmul, htmul,
        vecMap_rowMul, vecMap_rowMul, vecMap_colMul, vecMap_colMul]
    · rintro ⟨u', v', Y', rfl⟩
      let u : Fin n → B := (vecMapEquiv (F := F) e n).symm u'
      let v : Fin n → B := (vecMapEquiv (F := F) e n).symm v'
      let Y : Matrix (Fin n) (Fin n) B := (e.mapMatrix).symm Y'
      have hu : vecMapEquiv (F := F) e n u = u' :=
        (vecMapEquiv (F := F) e n).apply_symm_apply u'
      have hv : vecMapEquiv (F := F) e n v = v' :=
        (vecMapEquiv (F := F) e n).apply_symm_apply v'
      have hY : e.mapMatrix Y = Y' := (e.mapMatrix).apply_symm_apply Y'
      refine ⟨Zpd.MunnPaperM.rowMul (Zpd.MunnPaperM.rowMul u P) Y ⊗ₜ[F] v -
          u ⊗ₜ[F] Zpd.MunnPaperM.colMul Y (Zpd.MunnPaperM.colMul P v),
        ⟨u, v, Y, rfl⟩, ?_⟩
      rw [map_sub, htmul, htmul,
        vecMap_rowMul, vecMap_rowMul, vecMap_colMul, vecMap_colMul, hu, hv, hY]
  -- Unfold the spans and rewrite the image of the generating set.
  change Submodule.map E.toLinearMap
    (Submodule.span F {t : (Fin n → B) ⊗[F] (Fin n → B) |
      ∃ (u v : Fin n → B) (Y : Matrix (Fin n) (Fin n) B),
        t = Zpd.MunnPaperM.rowMul (Zpd.MunnPaperM.rowMul u P) Y ⊗ₜ[F] v -
          u ⊗ₜ[F] Zpd.MunnPaperM.colMul Y (Zpd.MunnPaperM.colMul P v)}) =
    Submodule.span F {t : (Fin n → B') ⊗[F] (Fin n → B') |
      ∃ (u v : Fin n → B') (Y : Matrix (Fin n) (Fin n) B'),
        t = Zpd.MunnPaperM.rowMul (Zpd.MunnPaperM.rowMul u (e.mapMatrix P)) Y ⊗ₜ[F] v -
          u ⊗ₜ[F] Zpd.MunnPaperM.colMul Y (Zpd.MunnPaperM.colMul (e.mapMatrix P) v)}
  rw [Submodule.map_span, hset]

/-- A linear equivalence reflects inclusion of submodules: `S ≤ T` iff their
images under `E` are comparable. -/
lemma submodule_le_map_iff_of_linearEquiv {M N : Type*}
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (E : M ≃ₗ[F] N) (S T : Submodule F M) :
    S ≤ T ↔ Submodule.map E.toLinearMap S ≤ Submodule.map E.toLinearMap T := by
  constructor
  · intro h
    exact Submodule.map_mono h
  · intro h x hx
    -- Transport `E x` backwards through the linear equivalence.
    have hxmap : E.toLinearMap x ∈ Submodule.map E.toLinearMap T :=
      h (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    rcases Submodule.mem_map.mp hxmap with ⟨y, hy, hxy⟩
    have hxy' : E y = E x := hxy
    have hyx : y = x := E.injective hxy'
    rw [← hyx]
    exact hy

/-- Zero-product balancedness of a Munn algebra `M(B,P)` is invariant under a
coefficient algebra equivalence. -/
lemma munn_isZPB_congr_algEquiv {n : ℕ} (hn : 1 ≤ n)
    (e : B ≃ₐ[F] B') (P : Matrix (Fin n) (Fin n) B) :
    IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B' n (e.mapMatrix P)) := by
  -- Reduce both sides to `TSand P ≤ Z2Sand P`.
  rw [Zpd.MunnPaperM.paper_thm_zpb_reduction (F := F) (B := B) hn P,
    Zpd.MunnPaperM.paper_thm_zpb_reduction (F := F) (B := B') hn (e.mapMatrix P)]
  have hTS := map_TSand_vecMapEquiv (F := F) e P
  have hZ2 := map_Z2Sand_vecMapEquiv (F := F) e P
  rw [← hTS, ← hZ2]
  exact submodule_le_map_iff_of_linearEquiv (F := F)
    (TensorProduct.congr (vecMapEquiv (F := F) e n)
      (vecMapEquiv (F := F) e n))
    (Zpd.MunnPaperM.TSand (F := F) P) (Zpd.MunnPaperM.Z2Sand (F := F) P)

end ZPBTransfer

/-! ## Transfer of the zero-product-balancedness criterion once proved for `MatProd` -/

section SemisimpleZPBTransfer

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]
  {ι : Type w} [Fintype ι] [DecidableEq ι]
  {D : ι → Type x} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ}

/-- Conditional transfer of `thm:semisimple` (iv): if the zero-product
balancedness criterion holds for the product model `MatProd ι D k`, then it
holds for every coefficient algebra `B` equipped with an algebra equivalence
`e : B ≃ₐ[F] MatProd ι D k`. -/
theorem paper_thm_semisimple_zpb_of_algEquiv
    (e : B ≃ₐ[F] MatProd ι D k)
    (hprod : ∀ {n : ℕ}, 1 ≤ n →
      ∀ Q : Matrix (Fin n) (Fin n) (MatProd ι D k),
        IsZeroProductBalanced (K := F)
            (A := Zpd.MunnPaperM.MunnAlg F (MatProd ι D k) n Q) ↔
          ∀ i : ι,
            blockRankZero (F := F) (componentMatrix Q i) ∨
            blockRankGeTwo (F := F) (componentMatrix Q i) ∨
            (blockRankOne (F := F) (componentMatrix Q i) ∧
              Module.finrank F (D i) = 1))
    {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) B) :
    IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      ∀ i : ι,
        blockRankZero (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        blockRankGeTwo (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        (blockRankOne (F := F) (componentMatrix (e.mapMatrix P) i) ∧
          Module.finrank F (D i) = 1) := by
  -- Transport zero-product balancedness along `e` and apply the product criterion.
  rw [munn_isZPB_congr_algEquiv (F := F) hn e P]
  exact hprod hn (e.mapMatrix P)

/-- Packaged form of `thm:semisimple` (i), (ii), (iii) and the conditional
(iv) for a fixed decomposition `e : B ≃ₐ[F] MatProd ι D k`. -/
theorem paper_thm_semisimple_of_algEquiv_full [FiniteDimensional F B]
    (e : B ≃ₐ[F] MatProd ι D k) (hk : ∀ i, 1 ≤ k i)
    (hprod : ∀ {n : ℕ}, 1 ≤ n →
      ∀ Q : Matrix (Fin n) (Fin n) (MatProd ι D k),
        IsZeroProductBalanced (K := F)
            (A := Zpd.MunnPaperM.MunnAlg F (MatProd ι D k) n Q) ↔
          ∀ i : ι,
            blockRankZero (F := F) (componentMatrix Q i) ∨
            blockRankGeTwo (F := F) (componentMatrix Q i) ∨
            (blockRankOne (F := F) (componentMatrix Q i) ∧
              Module.finrank F (D i) = 1))
    {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) B) :
    (Research.Zpd.IsZPDAlgebra (K := F) (A := B) ↔
      ∀ i : ι, k i = 1 → Module.finrank F (D i) = 1) ∧
    (defectOf (sandwich (F := F) P) =
      ∑ i : ι, blockRankOneContribution (F := F)
        (componentMatrix (e.mapMatrix P) i)) ∧
    (Research.Zpd.IsZPDAlgebra (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      ∀ i : ι, blockRankZero (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        blockRankGeTwo (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        (blockRankOne (F := F) (componentMatrix (e.mapMatrix P) i) ∧
          Module.finrank F (D i) = 1)) ∧
    (IsZeroProductBalanced (K := F)
        (A := Zpd.MunnPaperM.MunnAlg F B n P) ↔
      ∀ i : ι, blockRankZero (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        blockRankGeTwo (F := F) (componentMatrix (e.mapMatrix P) i) ∨
        (blockRankOne (F := F) (componentMatrix (e.mapMatrix P) i) ∧
          Module.finrank F (D i) = 1)) := by
  -- Combine the fixed-decomposition transfer of (i)-(iii) with the conditional
  -- transfer of (iv).
  have h123 := paper_thm_semisimple_of_algEquiv (F := F) (B := B) (D := D)
    (k := k) e hk hn P
  exact ⟨h123.1, h123.2.1, h123.2.2,
    paper_thm_semisimple_zpb_of_algEquiv (F := F) (B := B) (D := D)
      (k := k) e hprod hn P⟩

end SemisimpleZPBTransfer

end MunnPaper
end Zpd