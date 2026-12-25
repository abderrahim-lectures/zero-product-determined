import Research.Zpd.ZadLocal
import Research.Zpd.ZadProd
import Mathlib.RingTheory.Artinian.Module

open Research.Zpd

/-!
# Products of algebras and zero action determined modules

This file develops the finite-product part of the commutative classification
(`cor:commutative-modules` and `cor:commutative-all` in
`papers/zpd-zad-modules.tex`).

Given a finite family of unital `K`-algebras `B i`, a module over their product
`C = ∀ i, B i` decomposes into components `e_i V` fixed by the orthogonal
idempotents `e_i = Pi.single i 1`.  We prove that `V` is zero action determined
over `C` exactly when each `B i`-module component `e_i V` is zero action
determined over `B i`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace Zpd
namespace Zad
namespace Comm

universe u

variable {K : Type u} [Field K]

/-! ## Idempotents and additive single functions in dependent products -/

section PiHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- The idempotent in the product algebra supported at `i` (value `1` at `i`
and `0` elsewhere). -/
noncomputable def piIdem (i : ι) : (∀ j, B j) := Pi.single i (1 : B i)

/-- Evaluation of `piIdem` at its own index. -/
lemma piIdem_apply_same (i : ι) : piIdem B i i = 1 := Pi.single_eq_same i 1

/-- Evaluation of `piIdem` away from its own index. -/
lemma piIdem_apply_of_ne {i j : ι} (h : j ≠ i) : piIdem B i j = 0 :=
  Pi.single_eq_of_ne h 1

/-- `piIdem i` is idempotent. -/
lemma piIdem_mul_self (i : ι) : piIdem B i * piIdem B i = piIdem B i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mul_apply, piIdem_apply_same, one_mul]
  · simp only [Pi.mul_apply, piIdem_apply_of_ne (B := B) hj, mul_zero]

/-- Distinct idempotents in the product algebra have zero product. -/
lemma piIdem_mul_of_ne {i j : ι} (h : i ≠ j) :
    piIdem B i * piIdem B j = 0 := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp only [Pi.mul_apply, piIdem_apply_same, piIdem_apply_of_ne (B := B) h,
      mul_zero, Pi.zero_apply]
  · simp only [Pi.mul_apply, piIdem_apply_of_ne (B := B) hk, zero_mul, Pi.zero_apply]

/-- The sum of all coordinate idempotents is the unit of the product algebra. -/
lemma sum_piIdem : (∑ i, piIdem B i) = 1 := by
  ext j
  rw [Finset.sum_apply, Pi.one_apply]
  rw [Finset.sum_eq_single j]
  · exact piIdem_apply_same B j
  · intro i _ hij
    exact piIdem_apply_of_ne B (Ne.symm hij)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Multiplication of `piIdem i` by a product-algebra element reads off the
`i`-th coordinate. -/
lemma piIdem_mul_apply (i : ι) (a : ∀ j, B j) :
    piIdem B i * a = Pi.single i (a i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mul_apply, piIdem_apply_same, Pi.single_eq_same, one_mul]
  · simp only [Pi.mul_apply, piIdem_apply_of_ne (B := B) hj,
      Pi.single_eq_of_ne hj, zero_mul]

/-- The multiplicative product of two single functions supported at the same
index is the single function of the product. -/
lemma piSingle_mul_piSingle (i : ι) (a b : B i) :
    (Pi.single i a : (j : ι) → B j) * Pi.single i b = Pi.single i (a * b) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mul_apply, Pi.single_eq_same]
  · simp only [Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero]

/-- `piIdem i` is a left identity for the single function supported at `i`. -/
lemma piIdem_mul_piSingle (i : ι) (b : B i) :
    piIdem B i * (Pi.single i b : (j : ι) → B j) = Pi.single i b := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mul_apply, piIdem_apply_same, Pi.single_eq_same, one_mul]
  · simp only [Pi.mul_apply, piIdem_apply_of_ne (B := B) hj,
      Pi.single_eq_of_ne hj, zero_mul]

/-- The single function supported at `i` is a right identity for `piIdem i`. -/
lemma piSingle_mul_piIdem (i : ι) (b : B i) :
    (Pi.single i b : (j : ι) → B j) * piIdem B i = Pi.single i b := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.mul_apply, piIdem_apply_same, Pi.single_eq_same, mul_one]
  · simp only [Pi.mul_apply, piIdem_apply_of_ne (B := B) hj,
      Pi.single_eq_of_ne hj, mul_zero]

end PiHelpers

/-! ## Scalar commutation and components -/

section Components

variable {A : Type*} [Ring A] [Algebra K A]
variable {V : Type u} [AddCommGroup V] [Module K V] [Module A V]
  [IsScalarTower K A V]

/-- Scalar multiplication by `K` commutes with the action of any `K`-algebra
element on a module. -/
lemma smul_K_comm_A (e : A) (c : K) (v : V) :
    e • (c • v) = c • (e • v) := by
  calc e • (c • v)
      = e • ((algebraMap K A) c • v) := by
          rw [← IsScalarTower.algebraMap_smul A c v]
    _ = (e * (algebraMap K A) c) • v := by
          rw [← mul_smul]
    _ = ((algebraMap K A) c * e) • v := by
          rw [← Algebra.commutes]
    _ = (algebraMap K A) c • (e • v) := by
          rw [mul_smul]
    _ = c • (e • v) := by
          rw [IsScalarTower.algebraMap_smul A c (e • v)]

end Components

section PiComponents

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
variable {V : Type u} [AddCommGroup V] [Module K V]
  [Module ((i : ι) → B i) V] [IsScalarTower K ((i : ι) → B i) V]

/-- Scalar multiplication by `K` commutes with the action of the product
algebra on a module. -/
lemma smul_K_comm_pi (e : (i : ι) → B i) (c : K) (v : V) :
    e • (c • v) = c • (e • v) :=
  smul_K_comm_A (A := (i : ι) → B i) (V := V) e c v

/-- The fixed subspace of the coordinate idempotent `piIdem B i`. -/
noncomputable def fixedComp (i : ι) : Submodule K V where
  carrier := {v : V | piIdem B i • v = v}
  zero_mem' := by
    change piIdem B i • (0 : V) = 0
    exact smul_zero _
  add_mem' := by
    intro x y hx hy
    change piIdem B i • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change piIdem B i • (c • x) = c • x
    rw [smul_K_comm_pi, hx]

/-- The product algebra element `Pi.single i b` acts on the `i`-th component
as `b`, preserving the fixed subspace. -/
lemma piSingle_smul_mem_fixedComp (i : ι) (b : B i) (x : fixedComp (K := K) (V := V) B i) :
    Pi.single i b • (x : V) ∈ fixedComp (K := K) (V := V) B i := by
  change piIdem B i • ((Pi.single i b : (j : ι) → B j) • (x : V)) = (Pi.single i b : (j : ι) → B j) • (x : V)
  rw [← mul_smul, piIdem_mul_piSingle]

/-- The `B i`-module structure on the component `fixedComp B i V`, induced by
the embedding `B i → ∏ j, B j` at the `i`-th coordinate. -/
noncomputable instance fixedCompModule (i : ι) : Module (B i) (fixedComp (K := K) (V := V) B i) where
  smul b x :=
    ⟨(Pi.single i b : (j : ι) → B j) • (x : V), piSingle_smul_mem_fixedComp B i b x⟩
  one_smul := by
    intro x
    apply Subtype.ext
    change piIdem B i • (x : V) = (x : V)
    exact x.property
  mul_smul := by
    intro a b x
    apply Subtype.ext
    change (Pi.single i (a * b) : (j : ι) → B j) • (x : V) =
      (Pi.single i a : (j : ι) → B j) • ((Pi.single i b : (j : ι) → B j) • (x : V))
    rw [← mul_smul, piSingle_mul_piSingle]
  smul_zero := by
    intro a
    apply Subtype.ext
    change (Pi.single i a : (j : ι) → B j) • ((0 : V)) = 0
    exact smul_zero _
  smul_add := by
    intro a x y
    apply Subtype.ext
    change (Pi.single i a : (j : ι) → B j) • ((x : V) + (y : V)) =
      (Pi.single i a : (j : ι) → B j) • (x : V) +
        (Pi.single i a : (j : ι) → B j) • (y : V)
    exact smul_add _ _ _
  add_smul := by
    intro a b x
    apply Subtype.ext
    change (Pi.single i (a + b) : (j : ι) → B j) • (x : V) =
      (Pi.single i a : (j : ι) → B j) • (x : V) +
        (Pi.single i b : (j : ι) → B j) • (x : V)
    rw [Pi.single_add, add_smul]
  zero_smul := by
    intro x
    apply Subtype.ext
    change (Pi.single i (0 : B i) : (j : ι) → B j) • (x : V) = 0
    rw [Pi.single_zero, zero_smul]

/-- Single functions commute with scalar multiplication by `K`. -/
lemma piSingle_smul_K (i : ι) (c : K) (x : B i) :
    (Pi.single i (c • x) : (j : ι) → B j) = c • Pi.single i x := by
  ext j
  change Pi.single i (c • x) j = c • Pi.single i x j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hj, smul_zero]

/-- Compatibility of the `K`-scalar action and the `B i`-action on the
component `fixedComp B i V`. -/
noncomputable instance fixedCompIsScalarTower (i : ι) :
    IsScalarTower K (B i) (fixedComp (K := K) (V := V) B i) where
  smul_assoc := by
    intro c a x
    apply Subtype.ext
    change (Pi.single i (c • a) : (j : ι) → B j) • (x : V) =
      c • ((Pi.single i a : (j : ι) → B j) • (x : V))
    rw [piSingle_smul_K]
    exact smul_assoc c (Pi.single i a : (j : ι) → B j) (x : V)

/-- The additive single function on a finite dependent product. -/
lemma piSingle_smulK_dep {α : ι → Type u} [∀ i, AddCommGroup (α i)]
    [∀ i, Module K (α i)] (i : ι) (c : K) (x : α i) :
    (Pi.single i (c • x) : (j : ι) → α j) = c • Pi.single i x := by
  ext j
  change Pi.single i (c • x) j = c • Pi.single i x j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hj, smul_zero]

/-- The coordinate action of a product algebra on single-supported functions. -/
lemma smul_piSingle_dep {W : ι → Type u} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (B i) (W i)]
    (a : (j : ι) → B j) (i : ι) (w : W i) :
    a • (Pi.single i w : (j : ι) → W j) = Pi.single i (a i • w) := by
  ext j
  change a j • Pi.single i w j = Pi.single i (a i • w) j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hj, smul_zero]

end PiComponents

/-! ## Decomposition of a product-algebra module -/

section ProductCriterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
variable {V : Type u} [AddCommGroup V] [Module K V]
  [Module ((i : ι) → B i) V] [IsScalarTower K ((i : ι) → B i) V]

/-- The scalar `K`-action and the product-algebra action on the product of the
components form a scalar tower. -/
noncomputable instance fixedCompPiIsScalarTower :
    IsScalarTower K ((i : ι) → B i) (∀ i, fixedComp (K := K) (V := V) B i) where
  smul_assoc := by
    intro c a w
    funext i
    change ((c • a) i) • (w i) = c • (a i • (w i))
    rw [Pi.smul_apply]
    exact smul_assoc c (a i) (w i)

/-- The canonical `K`-linear decomposition of a product-algebra module into
its idempotent components. -/
noncomputable def decompEquiv :
    V ≃ₗ[K] (∀ i, fixedComp (K := K) (V := V) B i) where
  toFun v := fun i =>
    ⟨piIdem B i • v, by
      change piIdem B i • (piIdem B i • v) = piIdem B i • v
      rw [← mul_smul, piIdem_mul_self]⟩
  invFun w := ∑ i, (w i : V)
  map_add' := by
    intro x y
    funext i
    apply Subtype.ext
    change piIdem B i • (x + y) = piIdem B i • x + piIdem B i • y
    rw [smul_add]
  map_smul' := by
    intro c x
    funext i
    apply Subtype.ext
    change piIdem B i • (c • x) = c • (piIdem B i • x)
    rw [smul_K_comm_pi]
  left_inv := by
    intro v
    simp only
    rw [← Finset.sum_smul, sum_piIdem, one_smul]
  right_inv := by
    intro w
    funext i
    apply Subtype.ext
    change piIdem B i • (∑ j, (w j : V)) = (w i : V)
    rw [Finset.smul_sum]
    rw [Finset.sum_eq_single i]
    · exact (w i).property
    · intro j _ hji
      have hne : i ≠ j := Ne.symm hji
      rw [← (w j).property, ← mul_smul, piIdem_mul_of_ne (B := B) hne, zero_smul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- The decomposition equivalence intertwines the module action on `V` with
the coordinatewise action on the product of the components. -/
lemma decompEquiv_intertwine (a : (j : ι) → B j) (v : V) :
    decompEquiv (K := K) (V := V) B (moduleAct K ((j : ι) → B j) V a v) =
      moduleAct K ((j : ι) → B j) (∀ i, fixedComp (K := K) (V := V) B i) a
        (decompEquiv (K := K) (V := V) B v) := by
  funext i
  apply Subtype.ext
  change piIdem B i • (a • v) =
    (Pi.single i (a i) : (j : ι) → B j) • (piIdem B i • v)
  calc piIdem B i • (a • v)
      = (piIdem B i * a) • v := (mul_smul (piIdem B i) a v).symm
    _ = (Pi.single i (a i) : (j : ι) → B j) • v := by rw [piIdem_mul_apply]
    _ = ((Pi.single i (a i) : (j : ι) → B j) * piIdem B i) • v := by
          rw [piSingle_mul_piIdem]
    _ = (Pi.single i (a i) : (j : ι) → B j) • (piIdem B i • v) :=
          mul_smul (Pi.single i (a i) : (j : ι) → B j) (piIdem B i) v

/-- The coordinate subspace of the product of the components: elements whose
coordinates outside `i` vanish. -/
noncomputable def coordSubmodule (i : ι) :
    Submodule ((j : ι) → B j) (∀ j, fixedComp (K := K) (V := V) B j) where
  carrier := {w : ∀ j, fixedComp (K := K) (V := V) B j | ∀ j, j ≠ i → w j = 0}
  zero_mem' := by
    intro j hj
    rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro a x hx j hj
    change a j • x j = 0
    rw [hx j hj, smul_zero]

/-- The coordinate submodules span the whole product of components. -/
lemma coordSubmodule_iSup_top :
    (⨆ i, coordSubmodule (K := K) (V := V) B i) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ i, (Pi.single i (w i) : ∀ j, fixedComp (K := K) (V := V) B j) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact (Pi.single_eq_same (M := fun k => fixedComp (K := K) (V := V) B k) j (w j)).symm
    · intro i _ hij
      rw [Pi.single_eq_of_ne (M := fun k => fixedComp (K := K) (V := V) B k) (Ne.symm hij)]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hmem : ∀ i, (Pi.single i (w i) : ∀ j, fixedComp (K := K) (V := V) B j) ∈
      coordSubmodule (K := K) (V := V) B i := by
    intro i j hj
    exact Pi.single_eq_of_ne (M := fun k => fixedComp (K := K) (V := V) B k) hj (w i)
  rw [hw]
  exact Submodule.sum_mem (⨆ i, coordSubmodule (K := K) (V := V) B i) (fun i _ =>
    le_iSup (fun i => coordSubmodule (K := K) (V := V) B i) i (hmem i))

/-- A single factor being zero action determined implies that its coordinate
submodule in the product module is zero action determined. -/
lemma isZADModule_coord_of_factor (i : ι)
    (hBi : IsZADModule K (B i) (fixedComp (K := K) (V := V) B i)) :
    IsZADModule K ((j : ι) → B j) (coordSubmodule (K := K) (V := V) B i) := by
  have hproj_surj : Function.Surjective
      (LinearMap.proj (R := K) (φ := B) i) := by
    intro b
    refine ⟨Pi.single i b, ?_⟩
    exact Pi.single_eq_same i b
  let actV : ((j : ι) → B j) →ₗ[K] (fixedComp (K := K) (V := V) B i) →ₗ[K] (fixedComp (K := K) (V := V) B i) :=
    (moduleAct K (B i) (fixedComp (K := K) (V := V) B i)).comp
      (LinearMap.proj (R := K) (φ := B) i)
  let π : fixedComp (K := K) (V := V) B i →ₗ[K] coordSubmodule (K := K) (V := V) B i :=
    { toFun := fun x =>
        ⟨(Pi.single i x : ∀ j, fixedComp (K := K) (V := V) B j), by
          intro j hj
          exact Pi.single_eq_of_ne (M := fun k => fixedComp (K := K) (V := V) B k) hj x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact Pi.single_add (f := fun k => fixedComp (K := K) (V := V) B k) i x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact piSingle_smulK_dep (K := K)
          (α := fun k => fixedComp (K := K) (V := V) B k) i c x }
  have hπ_surj : Function.Surjective π := by
    intro u
    refine ⟨u.1 i, ?_⟩
    apply Subtype.ext
    funext j
    apply Subtype.ext
    change (Pi.single i (u.1 i) : ∀ k, fixedComp (K := K) (V := V) B k) j = (u.1 j : V)
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same]
    · have hzj : (Pi.single i (u.1 i) :
          ∀ k, fixedComp (K := K) (V := V) B k) j = 0 :=
        Pi.single_eq_of_ne (M := fun k => fixedComp (K := K) (V := V) B k) hj (u.1 i)
      rw [hzj]
      exact congrArg Subtype.val (u.2 j hj).symm
  have hπ_equiv : ∀ (a : (j : ι) → B j) (x : fixedComp (K := K) (V := V) B i),
      π (actV a x) = moduleAct K ((j : ι) → B j) (coordSubmodule (K := K) (V := V) B i) a (π x) := by
    intro a x
    apply Subtype.ext
    change (Pi.single i (moduleAct K (B i) (fixedComp (K := K) (V := V) B i) (a i) x) :
        ∀ j, fixedComp (K := K) (V := V) B j) =
      a • (Pi.single i x : ∀ j, fixedComp (K := K) (V := V) B j)
    rw [moduleAct_apply]
    exact (smul_piSingle_dep (B := B) (W := fun j => fixedComp (K := K) (V := V) B j) a i x).symm
  have hactV : IsZAD actV :=
    (Zpd.Zad.Semi.isZAD_comp_of_surjective (K := K) (B := B i)
      (LinearMap.proj (R := K) (φ := B) i) hproj_surj
      (moduleAct K (B i) (fixedComp (K := K) (V := V) B i))).mpr hBi
  unfold IsZADModule
  refine isZAD_of_surjective (actV := actV)
    (actU := moduleAct K ((j : ι) → B j) (coordSubmodule (K := K) (V := V) B i))
    (π := π) hπ_surj hπ_equiv (1 : (j : ι) → B j) ?_ ?_ hactV
  · apply LinearMap.ext
    intro x
    change moduleAct K (B i) (fixedComp (K := K) (V := V) B i) ((1 : (j : ι) → B j) i) x = x
    rw [Pi.one_apply, moduleAct_apply, one_smul]
  · exact moduleAct_one K ((j : ι) → B j) (coordSubmodule (K := K) (V := V) B i)

/-- Conversely, if the whole product module is zero action determined then each
factor module is zero action determined. -/
lemma factor_isZADModule_of_pi
    (hW : IsZADModule K ((j : ι) → B j) (∀ j, fixedComp (K := K) (V := V) B j)) (i : ι) :
    IsZADModule K (B i) (fixedComp (K := K) (V := V) B i) := by
  have hproj_surj : Function.Surjective
      (LinearMap.proj (R := K) (φ := B) i) := by
    intro b
    refine ⟨Pi.single i b, ?_⟩
    exact Pi.single_eq_same i b
  have hpi_surj : Function.Surjective
      (LinearMap.proj (R := K) (φ := fun j => fixedComp (K := K) (V := V) B j) i) := by
    intro x
    refine ⟨Pi.single i x, ?_⟩
    exact Pi.single_eq_same (M := fun j => fixedComp (K := K) (V := V) B j) i x
  let actU : ((j : ι) → B j) →ₗ[K] (fixedComp (K := K) (V := V) B i) →ₗ[K] (fixedComp (K := K) (V := V) B i) :=
    (moduleAct K (B i) (fixedComp (K := K) (V := V) B i)).comp
      (LinearMap.proj (R := K) (φ := B) i)
  have hactU : IsZAD actU := by
    unfold IsZADModule at hW
    refine isZAD_of_surjective (actV := moduleAct K ((j : ι) → B j)
        (∀ j, fixedComp (K := K) (V := V) B j))
      (actU := actU)
      (π := LinearMap.proj (R := K) (φ := fun j => fixedComp (K := K) (V := V) B j) i)
      hpi_surj ?_ (1 : (j : ι) → B j) ?_ ?_ hW
    · intro a w
      change (a • w) i = actU a (LinearMap.proj (R := K)
        (φ := fun j => fixedComp (K := K) (V := V) B j) i w)
      change a i • w i =
        (moduleAct K (B i) (fixedComp (K := K) (V := V) B i) (a i)) (w i)
      rw [moduleAct_apply]
    · exact moduleAct_one K ((j : ι) → B j)
        (∀ j, fixedComp (K := K) (V := V) B j)
    · apply LinearMap.ext
      intro x
      change moduleAct K (B i) (fixedComp (K := K) (V := V) B i) ((1 : (j : ι) → B j) i) x = x
      rw [Pi.one_apply, moduleAct_apply, one_smul]
  have hcomp : IsZAD actU := hactU
  exact (Zpd.Zad.Semi.isZAD_comp_of_surjective (K := K) (B := B i)
    (LinearMap.proj (R := K) (φ := B) i) hproj_surj
    (moduleAct K (B i) (fixedComp (K := K) (V := V) B i))).mp hcomp

/-- Product criterion: a module over a finite product of unital algebras is
zero action determined exactly when all its idempotent components are zero
action determined over the individual factors. -/
theorem isZADModule_pi_iff :
    IsZADModule K ((j : ι) → B j) V ↔
      ∀ i, IsZADModule K (B i) (fixedComp (K := K) (V := V) B i) := by
  have h1 : IsZADModule K ((j : ι) → B j) V ↔
      IsZADModule K ((j : ι) → B j) (∀ j, fixedComp (K := K) (V := V) B j) := by
    unfold IsZADModule
    exact Zpd.Zad.Semi.isZAD_congr_of_linearEquiv (decompEquiv (K := K) (V := V) B)
      (moduleAct K ((j : ι) → B j) V)
      (moduleAct K ((j : ι) → B j) (∀ j, fixedComp (K := K) (V := V) B j))
      (fun a v => decompEquiv_intertwine (K := K) (V := V) B a v)
  have h2 : IsZADModule K ((j : ι) → B j) (∀ j, fixedComp (K := K) (V := V) B j) ↔
      ∀ i, IsZADModule K (B i) (fixedComp (K := K) (V := V) B i) := by
    constructor
    · intro hW i
      exact factor_isZADModule_of_pi (K := K) (V := V) B hW i
    · intro hfac
      exact isZADModule_of_iSup_eq_top (coordSubmodule (K := K) (V := V) B)
        (fun i => isZADModule_coord_of_factor (K := K) (V := V) B i (hfac i))
        (coordSubmodule_iSup_top (K := K) (V := V) B)
  exact h1.trans h2

end ProductCriterion


/-! ## Components attached to an algebra equivalence with a product -/

section CompSubmodule

variable {A : Type u} [Ring A] [Algebra K A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
variable {V : Type u} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- The central idempotent in `A` corresponding to the `i`-th coordinate
idempotent under an algebra equivalence `e : A ≃ₐ[K] ∏ j, B j`. -/
noncomputable def idemOf (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) : A :=
  e.symm (piIdem B i)

/-- The idempotent `idemOf B e i` is idempotent. -/
lemma idemOf_mul_self (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) :
    idemOf B e i * idemOf B e i = idemOf B e i := by
  rw [idemOf, ← map_mul, piIdem_mul_self]

/-- `idemOf B e i` is a left identity for the embedded copy of `B i` in `A`. -/
lemma idemOf_mul_single (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) (b : B i) :
    idemOf B e i * e.symm (Pi.single i b : (j : ι) → B j) =
      e.symm (Pi.single i b : (j : ι) → B j) := by
  rw [idemOf, ← map_mul, piIdem_mul_piSingle]

/-- `idemOf B e i` is a right identity for the embedded copy of `B i` in `A`. -/
lemma single_mul_idemOf (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) (b : B i) :
    e.symm (Pi.single i b : (j : ι) → B j) * idemOf B e i =
      e.symm (Pi.single i b : (j : ι) → B j) := by
  rw [idemOf, ← map_mul, piSingle_mul_piIdem]

/-- The `i`-th idempotent component `e_i V` of an `A`-module `V` under an
identification `e : A ≃ₐ[K] ∏ j, B j`. -/
noncomputable def compSubmodule (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) : Submodule K V where
  carrier := {v : V | idemOf B e i • v = v}
  zero_mem' := by
    change idemOf B e i • (0 : V) = 0
    exact smul_zero _
  add_mem' := by
    intro x y hx hy
    change idemOf B e i • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change idemOf B e i • (c • x) = c • x
    rw [smul_K_comm_A, hx]

/-- The `B i`-module structure on the component `compSubmodule (K := K) (V := V) B e i`. -/
noncomputable instance compSubmoduleModule (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) :
    Module (B i) (compSubmodule (K := K) (V := V) B e i) where
  smul b x :=
    ⟨e.symm (Pi.single i b : (j : ι) → B j) • (x : V), by
      change idemOf B e i • (e.symm (Pi.single i b : (j : ι) → B j) • (x : V)) =
        e.symm (Pi.single i b : (j : ι) → B j) • (x : V)
      rw [← mul_smul, idemOf_mul_single]⟩
  one_smul := by
    intro x
    apply Subtype.ext
    change idemOf B e i • (x : V) = (x : V)
    exact x.property
  mul_smul := by
    intro a b x
    apply Subtype.ext
    change e.symm (Pi.single i (a * b) : (j : ι) → B j) • (x : V) =
      e.symm (Pi.single i a : (j : ι) → B j) •
        (e.symm (Pi.single i b : (j : ι) → B j) • (x : V))
    rw [← mul_smul, ← map_mul, piSingle_mul_piSingle]
  smul_zero := by
    intro a
    apply Subtype.ext
    change e.symm (Pi.single i a : (j : ι) → B j) • (0 : V) = 0
    exact smul_zero _
  smul_add := by
    intro a x y
    apply Subtype.ext
    change e.symm (Pi.single i a : (j : ι) → B j) • ((x : V) + (y : V)) =
      e.symm (Pi.single i a : (j : ι) → B j) • (x : V) +
        e.symm (Pi.single i a : (j : ι) → B j) • (y : V)
    exact smul_add _ _ _
  add_smul := by
    intro a b x
    apply Subtype.ext
    change e.symm (Pi.single i (a + b) : (j : ι) → B j) • (x : V) =
      e.symm (Pi.single i a : (j : ι) → B j) • (x : V) +
        e.symm (Pi.single i b : (j : ι) → B j) • (x : V)
    rw [Pi.single_add, map_add, add_smul]
  zero_smul := by
    intro x
    apply Subtype.ext
    change e.symm (Pi.single i (0 : B i) : (j : ι) → B j) • (x : V) = 0
    rw [Pi.single_zero, map_zero, zero_smul]

/-- Scalar tower compatibility for the `B i`-module structure on the
component `compSubmodule (K := K) (V := V) B e i`. -/
noncomputable instance compSubmoduleIsScalarTower (e : A ≃ₐ[K] (∀ j, B j)) (i : ι) :
    IsScalarTower K (B i) (compSubmodule (K := K) (V := V) B e i) where
  smul_assoc := by
    intro c b x
    apply Subtype.ext
    change e.symm (Pi.single i (c • b) : (j : ι) → B j) • (x : V) =
      c • (e.symm (Pi.single i b : (j : ι) → B j) • (x : V))
    rw [piSingle_smul_K, map_smul]
    exact smul_assoc c (e.symm (Pi.single i b : (j : ι) → B j)) (x : V)

end CompSubmodule

/-! ## Local classification of the components -/

section LocalComponent

variable {A : Type u} [Ring A] [Algebra K A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- Local classification for a module over one factor `B i`: it is zero action
determined exactly when it is zero, or its residue quotient has `K`-dimension
one and the radical `J` acts by zero. -/
lemma local_component_isZADModule_iff
    {i : ι} {W : Type u} [AddCommGroup W] [Module K W] [Module (B i) W]
    [IsScalarTower K (B i) W] [FiniteDimensional K W]
    (J : Ideal (B i)) (hDiv : DivisionRing (B i ⧸ J))
    (hunit : ∀ b : B i, b ∉ J → IsUnit b) [FiniteDimensional K (B i)] :
    IsZADModule K (B i) W ↔
      Subsingleton W ∨
        (Module.finrank K (B i ⧸ J) = 1 ∧
          ∀ j ∈ J, ∀ w : W, j • w = 0) := by
  classical
  letI : DivisionRing (B i ⧸ J) := hDiv
  haveI : FiniteDimensional K (B i ⧸ J) := inferInstance
  have hdpos : 0 < Module.finrank K (B i ⧸ J) := by
    haveI : Nontrivial (B i ⧸ J) := inferInstance
    exact Module.finrank_pos
  constructor
  · intro hz
    by_cases hsub : Subsingleton W
    · exact Or.inl hsub
    right
    have hnontriv : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    haveI : Nontrivial W := hnontriv
    have hnotgt : ¬ 1 < Module.finrank K (B i ⧸ J) := fun hgt =>
      (local_not_isZADModule_of_finrank_residue_gt_one (K := K) (A := B i)
        (V := W) (J := J) hunit hgt hnontriv) hz
    have hle : Module.finrank K (B i ⧸ J) ≤ 1 := Nat.le_of_not_lt hnotgt
    have hge : 1 ≤ Module.finrank K (B i ⧸ J) := Nat.succ_le_of_lt hdpos
    have hd1 : Module.finrank K (B i ⧸ J) = 1 := le_antisymm hle hge
    refine ⟨hd1, ?_⟩
    exact (local_isZADModule_iff_J_smul_zero_of_finrank_one (K := K) (A := B i)
      (V := W) J hunit hd1).mp hz
  · intro h
    rcases h with hsub | ⟨hd1, hJ⟩
    · haveI : Subsingleton W := hsub
      unfold IsZADModule
      intro f hf
      refine ⟨0, ?_⟩
      intro a w
      have hw : w = 0 := Subsingleton.elim w 0
      rw [hw]
      change f a 0 = (0 : W →ₗ[K] K) (moduleAct K (B i) W a 0)
      rw [LinearMap.zero_apply]
      exact (f a).map_zero
    · exact (local_isZADModule_iff_J_smul_zero_of_finrank_one (K := K) (A := B i)
        (V := W) J hunit hd1).mpr hJ

end LocalComponent

/-! ## The commutative module criterion -/

section CommutativeCriterion

/-- Reindexing module zero-action-determinedness along an algebra
equivalence, when the target algebra action agrees with the source action. -/
lemma isZADModule_congr_of_algEquiv
    {A C : Type*} [Ring A] [Algebra K A] [Ring C] [Algebra K C]
    (e : A ≃ₐ[K] C) (V : Type u) [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [Module C V] [IsScalarTower K C V]
    (hC : ∀ (a : A) (v : V), (e a) • v = a • v) :
    IsZADModule K A V ↔ IsZADModule K C V := by
  unfold IsZADModule
  have hmod : (moduleAct K C V).comp (e.toLinearMap : A →ₗ[K] C) =
      moduleAct K A V := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, moduleAct_apply, moduleAct_apply]
    exact hC a v
  have hsurj : Function.Surjective (e.toLinearMap : A →ₗ[K] C) := e.surjective
  have hiff := (Zpd.Zad.Semi.isZAD_comp_of_surjective (K := K) (A := A) (B := C)
    (V := V) (e.toLinearMap : A →ₗ[K] C) hsurj (moduleAct K C V))
  rw [hmod] at hiff
  exact hiff

/-- The module form of `cor:commutative-modules`: for a decomposition of a
finite-dimensional commutative algebra as a finite product of local factors
`B i` with radicals `J i`, a module is zero action determined exactly when
every nonzero component has residue dimension one and is annihilated by the
corresponding radical. -/
theorem isZADModule_comm_iff_of_decomp
    {A : Type u} [Ring A] [Algebra K A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    [∀ i, FiniteDimensional K (B i)]
    (J : ∀ i, Ideal (B i))
    (hDiv : ∀ i, DivisionRing (B i ⧸ J i))
    (hunit : ∀ i (b : B i), b ∉ J i → IsUnit b)
    (e : A ≃ₐ[K] (∀ i, B i))
    (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V] :
    IsZADModule K A V ↔
      ∀ i, Subsingleton (compSubmodule (K := K) (V := V) B e i) ∨
        (Module.finrank K (B i ⧸ J i) = 1 ∧
          ∀ j ∈ J i, ∀ w : compSubmodule (K := K) (V := V) B e i, j • w = 0) := by
  classical
  letI modC : Module ((j : ι) → B j) V := Module.compHom V e.symm.toRingHom
  haveI towerC : IsScalarTower K ((j : ι) → B j) V := by
    refine ⟨?_⟩
    intro c a v
    change e.symm (c • a) • v = c • (e.symm a • v)
    rw [map_smul]
    exact smul_assoc c (e.symm a) v
  have hA : IsZADModule K A V ↔ IsZADModule K ((j : ι) → B j) V := by
    refine isZADModule_congr_of_algEquiv (K := K) (A := A)
      (C := (j : ι) → B j) e V ?_
    intro a v
    change e.symm (e a) • v = a • v
    rw [e.symm_apply_apply]
  have hPi : IsZADModule K ((j : ι) → B j) V ↔
      ∀ i, IsZADModule K (B i) (fixedComp (K := K) (V := V) B i) :=
    isZADModule_pi_iff (K := K) B (V := V)
  have hcomp_iff : ∀ i, IsZADModule K (B i) (fixedComp (K := K) (V := V) B i) ↔
      IsZADModule K (B i) (compSubmodule (K := K) (V := V) B e i) := by
    intro i
    let φ : fixedComp (K := K) (V := V) B i ≃ₗ[K] compSubmodule (K := K) (V := V) B e i :=
      { toFun := fun x =>
          ⟨x.1, by
            have hx : piIdem B i • (x.1 : V) = (x.1 : V) := x.2
            change e.symm (piIdem B i) • (x.1 : V) = (x.1 : V)
            exact hx⟩
        invFun := fun y =>
          ⟨y.1, by
            have hy : e.symm (piIdem B i) • (y.1 : V) = (y.1 : V) := y.2
            change piIdem B i • (y.1 : V) = (y.1 : V)
            exact hy⟩
        map_add' := by
          intro x y
          apply Subtype.ext
          rfl
        map_smul' := by
          intro c x
          apply Subtype.ext
          rfl
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro y
          rfl }
    unfold IsZADModule
    refine Zpd.Zad.Semi.isZAD_congr_of_linearEquiv φ
      (moduleAct K (B i) (fixedComp (K := K) (V := V) B i))
      (moduleAct K (B i) (compSubmodule (K := K) (V := V) B e i)) ?_
    intro b x
    apply Subtype.ext
    change e.symm (Pi.single i b : (j : ι) → B j) • (x : V) =
      e.symm (Pi.single i b : (j : ι) → B j) • (x : V)
    rfl
  rw [hA, hPi]
  refine forall_congr' (fun i => (hcomp_iff i).trans ?_)
  exact local_component_isZADModule_iff (K := K) (B := B) (i := i) (J := J i)
    (hDiv i) (hunit i)

end CommutativeCriterion

/-! ## Existence of the local factor decomposition for commutative algebras -/

section CanonicalFactors

variable {A : Type u} [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- A positive nilpotence exponent for the nilradical of a finite-dimensional
commutative algebra. -/
noncomputable def nilradicalExp : ℕ :=
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  Classical.choose (IsArtinianRing.isNilpotent_nilradical A) + 1

/-- The nilradical raised to `nilradicalExp` vanishes. -/
lemma nilradical_pow_nilradicalExp :
    nilradical A ^ nilradicalExp (K := K) (A := A) = ⊥ := by
  unfold nilradicalExp
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hspec := Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical A)
  rw [pow_succ, hspec, zero_mul]
  exact Ideal.zero_eq_bot

/-- The maximal ideal of the factor `A ⧸ m^e` corresponding to a maximal
ideal `m`. -/
noncomputable def localFactorIdeal (m : ℕ) (I : MaximalSpectrum A) :
    Ideal (A ⧸ I.asIdeal ^ m) :=
  Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ m)) I.asIdeal

/-- The residue quotient of a local factor is the residue field at the
maximal ideal (as a ring isomorphism, independent of the base field). -/
noncomputable def localFactorRingEquiv (m : ℕ) (hm : m ≠ 0) (I : MaximalSpectrum A) :
    (A ⧸ I.asIdeal) ≃+* ((A ⧸ I.asIdeal ^ m) ⧸ localFactorIdeal m I) :=
  (DoubleQuot.quotQuotEquivQuotOfLE (I := I.asIdeal ^ m)
    (J := I.asIdeal) (Ideal.pow_le_self (I := I.asIdeal) hm)).symm

/-- The residue quotient of a local factor is the residue field at the
maximal ideal, as an algebra isomorphism. -/
noncomputable def localFactorAlgEquiv (m : ℕ) (hm : m ≠ 0) (I : MaximalSpectrum A) :
    (A ⧸ I.asIdeal) ≃ₐ[K]
      ((A ⧸ I.asIdeal ^ m) ⧸ localFactorIdeal m I) :=
  (DoubleQuot.quotQuotEquivQuotOfLEₐ (R := K) (I := I.asIdeal ^ m)
    (J := I.asIdeal) (Ideal.pow_le_self (I := I.asIdeal) hm)).symm

/-- The residue quotient of every local factor is a field. -/
noncomputable def localFactorField (m : ℕ) (hm : m ≠ 0) (I : MaximalSpectrum A) :
    Field ((A ⧸ I.asIdeal ^ m) ⧸ localFactorIdeal m I) := by
  classical
  let e := localFactorRingEquiv m hm I
  letI : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  refine IsField.toField ?_
  refine ⟨?_, ?_, ?_⟩
  · -- Nontriviality transferred from the residue field.
    refine ⟨e 0, e 1, ?_⟩
    intro h01
    have h' : (0 : A ⧸ I.asIdeal) = 1 := e.injective (by simpa only [map_zero, map_one] using h01)
    exact zero_ne_one h'
  · intro x y
    exact mul_comm x y
  · -- Every nonzero element is the image of a nonzero residue-field element.
    intro a ha
    let r : A ⧸ I.asIdeal := e.symm a
    have hr : r ≠ 0 := by
      intro hr0
      apply ha
      have h0 : a = e 0 := by
        calc a = e (e.symm a) := (e.apply_symm_apply a).symm
          _ = e r := rfl
          _ = e 0 := by rw [hr0]
      simpa only [map_zero] using h0
    refine ⟨e r⁻¹, ?_⟩
    rw [show a = e r from (e.apply_symm_apply a).symm]
    rw [← map_mul, mul_inv_cancel₀ hr, map_one]

/-- Every element outside the radical of a local factor is a unit. -/
lemma localFactor_hunit (m : ℕ) (hm : m ≠ 0) (I : MaximalSpectrum A)
    (b : A ⧸ I.asIdeal ^ m)
    (hb : b ∉ localFactorIdeal m I) : IsUnit b := by
  classical
  let B := A ⧸ I.asIdeal ^ m
  let J : Ideal B := localFactorIdeal m I
  let e := localFactorRingEquiv m hm I
  letI : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have hpowJ : J ^ m = ⊥ := by
    change (Ideal.map (Ideal.Quotient.mk (I.asIdeal ^ m)) I.asIdeal) ^ m = ⊥
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self (I.asIdeal ^ m)
  let q : B ⧸ J := Ideal.Quotient.mk J b
  have hq : q ≠ 0 := by
    intro hq0
    exact hb ((Ideal.Quotient.eq_zero_iff_mem).mp hq0)
  -- In the residue field `A ⧸ I`, take the inverse of the image of `q`.
  let r : A ⧸ I.asIdeal := e.symm q
  have hr : r ≠ 0 := by
    intro hr0
    apply hq
    have h0 : q = e 0 := by
      calc q = e (e.symm q) := (e.apply_symm_apply q).symm
        _ = e r := rfl
        _ = e 0 := by rw [hr0]
    simpa only [map_zero] using h0
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := J) (e r⁻¹)
  have hyb : Ideal.Quotient.mk J (y * b) = 1 := by
    rw [map_mul, hy]
    change e r⁻¹ * q = 1
    have hqeq : q = e r := by
      calc q = e (e.symm q) := (e.apply_symm_apply q).symm
        _ = e r := rfl
    rw [hqeq]
    change e r⁻¹ * e r = 1
    rw [← map_mul, inv_mul_cancel₀ hr, map_one]
  let d : B := y * b - 1
  have hdJ : d ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change Ideal.Quotient.mk J (y * b - 1) = 0
    rw [map_sub, hyb, map_one, sub_self]
  have hdnil : IsNilpotent d := by
    refine ⟨m, ?_⟩
    have hdm : d ^ m ∈ J ^ m := Ideal.pow_mem_pow hdJ m
    rw [hpowJ] at hdm
    simpa only [Ideal.mem_bot] using hdm
  have hyb_unit : IsUnit (y * b) := by
    have h1 : IsUnit (1 - (-d)) := hdnil.neg.isUnit_one_sub
    have heq : (1 : B) - (-d) = y * b := by
      change 1 - (-(y * b - 1)) = y * b
      ring
    rwa [heq] at h1
  rcases hyb_unit with ⟨u, hu⟩
  refine IsUnit.of_mul_eq_one (y * (↑u⁻¹ : B)) ?_
  calc b * (y * (↑u⁻¹ : B))
      = (b * y) * (↑u⁻¹ : B) := by rw [mul_assoc]
    _ = (y * b) * (↑u⁻¹ : B) := by rw [mul_comm b y]
    _ = (u : B) * (↑u⁻¹ : B) := by rw [← hu]
    _ = 1 := Units.mul_inv u

/-- Chinese remainder decomposition of a finite-dimensional commutative
algebra into its local factors `A ⧸ m^e`. -/
noncomputable def canonicalFactorEquiv :
    A ≃ₐ[K] (∀ I : MaximalSpectrum A,
      A ⧸ I.asIdeal ^ nilradicalExp (K := K) (A := A)) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  let m := nilradicalExp (K := K) (A := A)
  have hnil := nilradical_pow_nilradicalExp (K := K) (A := A)
  let eQuot : (A ⧸ nilradical A ^ m) ≃ₐ[K] A :=
    (Ideal.quotientEquivAlgOfEq K hnil).trans (AlgEquiv.quotientBot K A)
  let ePow : (A ⧸ nilradical A ^ m) ≃ₐ[K]
      (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal ^ m) :=
    (IsArtinianRing.quotNilradicalPowEquivPi A m).restrictScalars K
  exact eQuot.symm.trans ePow

end CanonicalFactors

/-! ## The all-modules criterion for commutative algebras -/

section CommutativeAll

variable {A : Type u} [CommRing A] [Algebra K A]

/-- Every finite-dimensional `A`-module is zero action determined. -/
def AllModulesZAD (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V], IsZADModule K A V

/-- Every module over a field is zero action determined. -/
lemma isZADModule_field (W : Type u) [AddCommGroup W] [Module K W] :
    IsZADModule K K W := by
  unfold IsZADModule
  exact Zpd.Zad.isZAD_of_division_finrank_one (moduleAct K K W)
    (moduleAct_one K K W) (Module.finrank_self K)

/-- If `A ≃ₐ[K] F^r`, then every finite-dimensional `A`-module is zero action
determined. -/
theorem allModulesZAD_of_equiv_pi_field
    (r : ℕ) (e : A ≃ₐ[K] (Fin r → K)) : AllModulesZAD K A := by
  unfold AllModulesZAD
  intro V _ _ _ _ _
  classical
  letI modC : Module (Fin r → K) V := Module.compHom V e.symm.toRingHom
  haveI towerC : IsScalarTower K (Fin r → K) V := by
    refine ⟨?_⟩
    intro c a v
    change e.symm (c • a) • v = c • (e.symm a • v)
    rw [map_smul]
    exact smul_assoc c (e.symm a) v
  have hA : IsZADModule K A V ↔ IsZADModule K (Fin r → K) V := by
    refine isZADModule_congr_of_algEquiv (K := K) (A := A)
      (C := Fin r → K) e V ?_
    intro a v
    change e.symm (e a) • v = a • v
    rw [e.symm_apply_apply]
  rw [hA]
  have hPi := isZADModule_pi_iff (K := K) (ι := Fin r) (B := fun _ : Fin r => K) (V := V)
  rw [hPi]
  intro i
  unfold IsZADModule
  apply Zpd.Zad.isZAD_of_division_finrank_one (K := K) (D := K)
    (V := fixedComp (K := K) (V := V) (fun _ : Fin r => K) i)
  · apply LinearMap.ext
    intro x
    letI : Module K (fixedComp (K := K) (V := V) (fun _ : Fin r => K) i) :=
      fixedCompModule (K := K) (V := V) (fun _ : Fin r => K) i
    simp only [moduleAct_apply, one_smul, LinearMap.id_apply]
  · exact Module.finrank_self K

/-- If every finite-dimensional `A`-module is zero action determined, then
`A` is a finite product of copies of `K`. -/
theorem allModulesZAD_imp_equiv_pi_field [FiniteDimensional K A]
    (hall : AllModulesZAD K A) :
    ∃ r : ℕ, Nonempty (A ≃ₐ[K] (Fin r → K)) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let m := nilradicalExp (K := K) (A := A)
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  let B : MaximalSpectrum A → Type u := fun I => A ⧸ I.asIdeal ^ m
  let J : ∀ I : MaximalSpectrum A, Ideal (B I) := fun I => localFactorIdeal m I
  have hfield : ∀ I, Field (B I ⧸ J I) := fun I =>
    localFactorField (A := A) m hm I
  have hDiv : ∀ I, DivisionRing (B I ⧸ J I) := fun I => by
    letI : Field (B I ⧸ J I) := hfield I
    infer_instance
  have hunit : ∀ I (b : B I), b ∉ J I → IsUnit b := fun I =>
    localFactor_hunit (A := A) m hm I
  have hFinB : ∀ I, FiniteDimensional K (B I) := fun I => inferInstance
  haveI : ∀ I, FiniteDimensional K (B I) := hFinB
  have eAlg : A ≃ₐ[K] (∀ I : MaximalSpectrum A, B I) :=
    canonicalFactorEquiv (K := K) (A := A)
  have hreg : IsZADModule K A A := hall A
  have hcrit := (isZADModule_comm_iff_of_decomp (K := K) (A := A) (B := B)
    (J := J) hDiv hunit eAlg (V := A)).mp hreg
  have hmem_idem : ∀ I, idemOf B eAlg I ∈ compSubmodule (K := K) (V := A) B eAlg I := by
    intro I
    change idemOf B eAlg I * idemOf B eAlg I = idemOf B eAlg I
    exact idemOf_mul_self B eAlg I
  have hnon : ∀ I, ¬ Subsingleton (compSubmodule (K := K) (V := A) B eAlg I) := by
    intro I hsub
    have hval_eq := Subsingleton.elim
      (⟨idemOf B eAlg I, hmem_idem I⟩ : compSubmodule (K := K) (V := A) B eAlg I) 0
    have hidem0 : idemOf B eAlg I = 0 := congrArg Subtype.val hval_eq
    have hpi0 : piIdem B I = 0 := by
      calc piIdem B I = eAlg (eAlg.symm (piIdem B I)) :=
            (eAlg.apply_symm_apply (piIdem B I)).symm
        _ = eAlg (idemOf B eAlg I) := rfl
        _ = eAlg 0 := by rw [hidem0]
        _ = 0 := map_zero eAlg
    have h1eq0 : (1 : B I) = 0 := by
      have h := congrFun hpi0 I
      simpa only [piIdem_apply_same, Pi.zero_apply] using h
    have hnontriv : Nontrivial (B I) := by
      rw [Ideal.Quotient.nontrivial_iff]
      intro htop
      have hle : I.asIdeal ^ m ≤ I.asIdeal := Ideal.pow_le_self hm
      exact (I.isMaximal).ne_top (le_antisymm le_top (by rwa [htop] at hle))
    exact one_ne_zero h1eq0
  have hgood : ∀ I, Module.finrank K (B I ⧸ J I) = 1 ∧
      ∀ j ∈ J I, ∀ w : compSubmodule (K := K) (V := A) B eAlg I, j • w = 0 := by
    intro I
    rcases hcrit I with hsub | hgood
    · exact absurd hsub (hnon I)
    · exact hgood
  have hJbot : ∀ I, J I = ⊥ := by
    intro I
    rw [eq_bot_iff]
    intro j hj
    let w0 : compSubmodule (K := K) (V := A) B eAlg I :=
      ⟨idemOf B eAlg I, hmem_idem I⟩
    have hw0 : j • w0 = 0 := (hgood I).2 j hj w0
    have hval : ((j • w0 : compSubmodule (K := K) (V := A) B eAlg I) : A) = 0 := by
      rw [hw0]
      rfl
    have hcalc : ((j • w0 : compSubmodule (K := K) (V := A) B eAlg I) : A) =
        eAlg.symm (Pi.single I j) := by
      change eAlg.symm (Pi.single I j) * eAlg.symm (piIdem B I) =
        eAlg.symm (Pi.single I j)
      rw [← map_mul, piSingle_mul_piIdem]
    have hsingle0 : (Pi.single I j : (J' : MaximalSpectrum A) → B J') = 0 := by
      have h := congrArg eAlg (hcalc.symm.trans hval)
      rw [eAlg.apply_symm_apply, map_zero] at h
      exact h
    have hj0 : j = 0 := by
      have h := congrFun hsingle0 I
      simpa only [Pi.single_eq_same, Pi.zero_apply] using h
    rw [hj0]
    exact Ideal.zero_mem _
  have hrankBI : ∀ I, Module.finrank K (B I) = 1 := by
    intro I
    have hd : Module.finrank K (B I ⧸ (⊥ : Ideal (B I))) = 1 := by
      rw [← hJbot I]
      exact (hgood I).1
    let ebot := AlgEquiv.quotientBot K (B I)
    rw [← LinearEquiv.finrank_eq ebot.toLinearEquiv]
    exact hd
  have eBI : ∀ I, B I ≃ₐ[K] K := by
    intro I
    haveI : Module.Free K (B I) := Module.Free.of_divisionRing K (B I)
    have hbij : Function.Bijective (algebraMap K (B I)) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp (hrankBI I)
    exact (AlgEquiv.ofBijective (Algebra.ofId K (B I)) hbij).symm
  let eProd : (∀ I : MaximalSpectrum A, B I) ≃ₐ[K]
      (∀ I : MaximalSpectrum A, K) :=
    AlgEquiv.piCongrRight (fun I => eBI I)
  let ePiFin : (∀ I : MaximalSpectrum A, K) ≃ₐ[K]
      (Fin (Fintype.card (MaximalSpectrum A)) → K) :=
    AlgEquiv.piCongrLeft' (R := K)
      (A₁ := fun _ : MaximalSpectrum A => K)
      (Fintype.equivFin (MaximalSpectrum A))
  refine ⟨Fintype.card (MaximalSpectrum A), ⟨eAlg.trans (eProd.trans ePiFin)⟩⟩

/-- `cor:commutative-all`: every finite-dimensional module over a
finite-dimensional commutative algebra is zero action determined exactly when
the algebra is a finite product of copies of the base field. -/
theorem commutative_all_iff [FiniteDimensional K A] :
    AllModulesZAD K A ↔
      ∃ r : ℕ, Nonempty (A ≃ₐ[K] (Fin r → K)) := by
  constructor
  · exact allModulesZAD_imp_equiv_pi_field
  · rintro ⟨r, ⟨e⟩⟩
    exact allModulesZAD_of_equiv_pi_field (K := K) (A := A) r e

end CommutativeAll

/-! ## Canonical local-factor statement of `cor:commutative-modules` -/

section CanonicalCommutativeModules

variable {A V : Type u} [CommRing A] [Algebra K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
  [FiniteDimensional K V]

/-- The family of local factors `A ⧸ m^e` of a finite-dimensional commutative
algebra, indexed by its maximal ideals, where `e = nilradicalExp`. -/
noncomputable abbrev canonicalFactors : MaximalSpectrum A → Type u :=
  fun I => A ⧸ I.asIdeal ^ nilradicalExp (K := K) (A := A)

/-- The radical `m ⧸ m^e` of the canonical local factor at a maximal ideal. -/
noncomputable abbrev canonicalRadical : ∀ I : MaximalSpectrum A,
    Ideal (canonicalFactors (K := K) (A := A) I) :=
  fun I => localFactorIdeal (nilradicalExp (K := K) (A := A)) I

/-- The `I`-th idempotent component `e_I V` of an `A`-module under the
canonical local-factor decomposition, with a classical decidable equality on
the (finite) maximal spectrum. -/
noncomputable abbrev canonicalComp (I : MaximalSpectrum A) : Submodule K V := by
  classical
  exact compSubmodule (K := K) (V := V) (canonicalFactors (K := K) (A := A))
    (canonicalFactorEquiv (K := K) (A := A)) I

/-- The `canonicalFactors I`-module structure on the idempotent component
`canonicalComp I`, induced by the projection onto the `I`-th factor. -/
noncomputable abbrev canonicalCompModule (I : MaximalSpectrum A) :
    Module (canonicalFactors (K := K) (A := A) I)
      (canonicalComp (K := K) (A := A) (V := V) I) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  change Module (canonicalFactors (K := K) (A := A) I)
    (compSubmodule (K := K) (V := V) (canonicalFactors (K := K) (A := A))
      (canonicalFactorEquiv (K := K) (A := A)) I)
  exact compSubmoduleModule (K := K) (V := V)
    (canonicalFactors (K := K) (A := A))
    (canonicalFactorEquiv (K := K) (A := A)) I

attribute [instance] canonicalCompModule

/-- `cor:commutative-modules` in canonical local-factor form: a finite-dimensional
module over a finite-dimensional commutative algebra decomposes along the
canonical idempotents `e_i` (given by `canonicalFactorEquiv`), and it is zero
action determined exactly when every nonzero component has one-dimensional
residue field and is annihilated by the radical of its local factor. -/
theorem commutative_modules_iff :
    IsZADModule K A V ↔
      ∀ I : MaximalSpectrum A,
        Subsingleton (canonicalComp (K := K) (A := A) (V := V) I) ∨
        (Module.finrank K (canonicalFactors (K := K) (A := A) I ⧸
              canonicalRadical (K := K) (A := A) I) = 1 ∧
          ∀ j ∈ canonicalRadical (K := K) (A := A) I,
            ∀ w : canonicalComp (K := K) (A := A) (V := V) I, j • w = 0) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let m := nilradicalExp (K := K) (A := A)
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  let B : MaximalSpectrum A → Type u := fun I => A ⧸ I.asIdeal ^ m
  let J : ∀ I : MaximalSpectrum A, Ideal (B I) := fun I => localFactorIdeal m I
  have hfield : ∀ I, Field (B I ⧸ J I) := fun I => localFactorField (A := A) m hm I
  have hDiv : ∀ I, DivisionRing (B I ⧸ J I) := fun I => by
    letI : Field (B I ⧸ J I) := hfield I
    infer_instance
  have hunit : ∀ I (b : B I), b ∉ J I → IsUnit b := fun I =>
    localFactor_hunit (A := A) m hm I
  have h := isZADModule_comm_iff_of_decomp (K := K) (A := A) (B := B)
    (J := J) hDiv hunit (canonicalFactorEquiv (K := K) (A := A)) (V := V)
  exact h

/-- `cor:commutative-modules` in the paper's phrasing: for every component
`e_i V` that is nonzero, one has `[k_i : F] = 1` and `m_i (e_i V) = 0`. -/
theorem commutative_modules_iff_of_ne_bot :
    IsZADModule K A V ↔
      ∀ I : MaximalSpectrum A,
        canonicalComp (K := K) (A := A) (V := V) I ≠ ⊥ →
          (Module.finrank K (canonicalFactors (K := K) (A := A) I ⧸
                canonicalRadical (K := K) (A := A) I) = 1 ∧
            ∀ j ∈ canonicalRadical (K := K) (A := A) I,
              ∀ w : canonicalComp (K := K) (A := A) (V := V) I, j • w = 0) := by
  rw [commutative_modules_iff]
  constructor
  · intro h I hbot
    rcases h I with hsub | hgood
    · exact absurd (Submodule.subsingleton_iff_eq_bot.mp hsub) hbot
    · exact hgood
  · intro h I
    by_cases hbot : canonicalComp (K := K) (A := A) (V := V) I = ⊥
    · exact Or.inl (Submodule.subsingleton_iff_eq_bot.mpr hbot)
    · exact Or.inr (h I hbot)

/-- The residue field `k_I = A_I / m_I` of a canonical local factor has
`K`-dimension one if and only if it is isomorphic to the base field `K`. -/
theorem canonicalResidue_finrank_one_iff (I : MaximalSpectrum A) :
    Module.finrank K (canonicalFactors (K := K) (A := A) I ⧸
        canonicalRadical (K := K) (A := A) I) = 1 ↔
      Nonempty ((canonicalFactors (K := K) (A := A) I ⧸
          canonicalRadical (K := K) (A := A) I) ≃ₐ[K] K) := by
  let R := canonicalFactors (K := K) (A := A) I ⧸
    canonicalRadical (K := K) (A := A) I
  constructor
  · intro hd
    haveI : Module.Free K R := Module.Free.of_divisionRing K R
    have hbij : Function.Bijective (algebraMap K R) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hd
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K R) hbij).symm⟩
  · rintro ⟨e⟩
    have h := LinearEquiv.finrank_eq e.toLinearEquiv
    rw [h, Module.finrank_self]

end CanonicalCommutativeModules


end Comm
end Zad
end Zpd

/-! ## Paper-facing wrappers -/

namespace Zpd.PaperZadModules

/-- Corollary `cor:commutative-modules`: for a finite-dimensional commutative
unital `K`-algebra `A`, with canonical local factors `A ⧸ m^e` and residue
fields `A ⧸ m`, a finite-dimensional `A`-module `V` decomposes along the
canonical idempotents `e_i` and is zero action determined exactly when every
nonzero component `e_i V` has one-dimensional residue field and is annihilated
by the corresponding radical. -/
theorem paper_cor_commutative_modules {K A V : Type u} [Field K] [CommRing A]
    [Algebra K A] [FiniteDimensional K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [FiniteDimensional K V] :
    Zpd.Zad.IsZADModule K A V ↔
      ∀ I : MaximalSpectrum A,
        Zpd.Zad.Comm.canonicalComp (K := K) (A := A) (V := V) I ≠ ⊥ →
          (Module.finrank K (Zpd.Zad.Comm.canonicalFactors (K := K) (A := A) I ⧸
                Zpd.Zad.Comm.canonicalRadical (K := K) (A := A) I) = 1 ∧
            ∀ j ∈ Zpd.Zad.Comm.canonicalRadical (K := K) (A := A) I,
              ∀ w : Zpd.Zad.Comm.canonicalComp (K := K) (A := A) (V := V) I,
                j • w = 0) :=
  Zpd.Zad.Comm.commutative_modules_iff_of_ne_bot

/-- Corollary `cor:commutative-all`: every finite-dimensional module over a
finite-dimensional commutative unital `K`-algebra `A` is zero action
determined exactly when `A` is a finite product of copies of `K`. -/
theorem paper_cor_commutative_all {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [FiniteDimensional K A] :
    Zpd.Zad.Comm.AllModulesZAD K A ↔
      ∃ r : ℕ, Nonempty (A ≃ₐ[K] (Fin r → K)) :=
  Zpd.Zad.Comm.commutative_all_iff

end Zpd.PaperZadModules