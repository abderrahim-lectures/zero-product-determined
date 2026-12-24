import Research.Zpd.Foundation

open Research.Zpd

/-!
# Concrete coordinate framework for `zpd-zad-modules.tex`

This file sets up a coordinate model for finite-dimensional algebras presented
by structure constants and their finite-dimensional modules.

For an algebra `A` with basis `e_i` (`i : Fin d`) and a module `V` with basis
`f_j` (`j : Fin n`), the action table is `act i j l` with
`e_i · f_j = ∑_l act i j l • f_l`.

The file defines the multiplication map `μ : A ⊗ V → V`, the tensor kernel
`K(A,V) = ker μ`, the span `Z(A,V)` of pure zero-action tensors `a ⊗ v` with
`a·v = 0`, the zero action determined predicate `IsZad`, and the defect
`δ(A,V) = dim K - dim Z`.  The tensor product is identified with the coordinate
space `Fin d × Fin n → K` through the standard basis; all dimension statements
are proved in this coordinate model and transferred back along the linear
equivalence `tensorCoordEquiv`.

The main reusable results are:
* `Zsub_le_Ksub` : `Z(A,V) ⊆ K(A,V)`.
* `finrank_KsubCoord_of_unit` : if some basis element acts as the identity then
  `dim K = (d - 1) * n`.
* `finrank_Zsub_of_coordZero` : if `Z(A,V)` is the coordinate subspace cut out
  by a finset `S` of pairs, then `dim Z = S.card`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace ZadConcrete

variable {K : Type*} [Field K]

/-! ## Tables and the linear action -/

/-- A module action table: `act i j l` is the coefficient of the `l`-th basis
vector of `e_i · f_j`.  No axioms are built into the structure; concrete
instances are checked directly where needed. -/
structure ModTable (K : Type*) [Field K] (d n : ℕ) where
  act : Fin d → Fin n → Fin n → K

namespace ModTable

variable {d n : ℕ} (M : ModTable K d n)

/-- The action `a · v` of an algebra coordinate vector `a` on a module coordinate
vector `v`. -/
noncomputable def actVec (a : Fin d → K) (v : Fin n → K) : Fin n → K :=
  fun l => ∑ i : Fin d, ∑ j : Fin n, a i * v j * M.act i j l

@[simp] lemma actVec_apply (a : Fin d → K) (v : Fin n → K) (l : Fin n) :
    M.actVec a v l = ∑ i : Fin d, ∑ j : Fin n, a i * v j * M.act i j l := rfl

/-- Additivity of the action in the algebra variable. -/
lemma actVec_add_left (a b : Fin d → K) (v : Fin n → K) :
    M.actVec (a + b) v = M.actVec a v + M.actVec b v := by
  funext l
  simp only [actVec_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Homogeneity of the action in the algebra variable. -/
lemma actVec_smul_left (c : K) (a : Fin d → K) (v : Fin n → K) :
    M.actVec (c • a) v = c • M.actVec a v := by
  funext l
  simp only [actVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Additivity of the action in the module variable. -/
lemma actVec_add_right (a : Fin d → K) (v w : Fin n → K) :
    M.actVec a (v + w) = M.actVec a v + M.actVec a w := by
  funext l
  simp only [actVec_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of the action in the module variable. -/
lemma actVec_smul_right (a : Fin d → K) (c : K) (v : Fin n → K) :
    M.actVec a (c • v) = c • M.actVec a v := by
  funext l
  simp only [actVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The bilinear action map `A × V → V`, bundled as a linear map in the first
variable whose values are linear maps in the second variable. -/
noncomputable def actBilin : (Fin d → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun a :=
    { toFun := fun v => M.actVec a v
      map_add' := fun v w => M.actVec_add_right a v w
      map_smul' := fun c v => M.actVec_smul_right a c v }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    exact M.actVec_add_left a b v
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro v
    exact M.actVec_smul_left c a v

/-- The actual multiplication map `μ_{A,V} : A ⊗[K] V → V`, obtained from the
bilinear action by the universal property of the tensor product. -/
noncomputable def muActual : (Fin d → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  TensorProduct.lift M.actBilin

@[simp] lemma muActual_tmul (a : Fin d → K) (v : Fin n → K) :
    M.muActual (a ⊗ₜ[K] v) = M.actVec a v := by
  simp [muActual, actBilin]

/-- `K(A,V) = ker μ_{A,V}`. -/
noncomputable def Ksub : Submodule K ((Fin d → K) ⊗[K] (Fin n → K)) :=
  LinearMap.ker M.muActual

/-- `Z(A,V)` is the span of the pure tensors `a ⊗ v` with `a · v = 0`. -/
noncomputable def Zsub : Submodule K ((Fin d → K) ⊗[K] (Fin n → K)) :=
  Submodule.span K {X | ∃ a v, M.actVec a v = 0 ∧ X = a ⊗ₜ[K] v}

/-- `V` is zero action determined when `K(A,V) = Z(A,V)`. -/
noncomputable def IsZad : Prop := M.Ksub = M.Zsub

/-- The defect `δ(A,V) = dim K(A,V) - dim Z(A,V)`. -/
noncomputable def defect : ℕ :=
  Module.finrank K M.Ksub - Module.finrank K M.Zsub

/-- Every zero-action pure tensor lies in `Z(A,V)`. -/
lemma tmul_mem_Zsub {a : Fin d → K} {v : Fin n → K} (h : M.actVec a v = 0) :
    a ⊗ₜ[K] v ∈ M.Zsub := by
  apply Submodule.subset_span
  exact ⟨a, v, h, rfl⟩

/-- `Z(A,V) ⊆ K(A,V)`. -/
lemma Zsub_le_Ksub : M.Zsub ≤ M.Ksub := by
  apply Submodule.span_le.mpr
  rintro X ⟨a, v, h, rfl⟩
  change M.muActual (a ⊗ₜ[K] v) = 0
  rw [muActual_tmul]
  exact h

/-- If `Z(A,V) = K(A,V)` then the defect vanishes. -/
lemma defect_eq_zero_of_isZad (h : M.IsZad) : M.defect = 0 := by
  change Module.finrank K M.Ksub - Module.finrank K M.Zsub = 0
  rw [h]
  exact Nat.sub_self _

/-! ## Coordinate model of the tensor product -/

/-- The standard basis identification
`(Fin d → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin d × Fin n → K)`. -/
noncomputable def tensorCoordEquiv (K : Type*) [Field K] (d n : ℕ) :
    (Fin d → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin d × Fin n → K) :=
  (Module.Basis.tensorProduct (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin n))).equivFun

/-- Coordinate vector of a pure tensor: `(a ⊗ v) (i,j) = a_i v_j`. -/
def pureTensor {d n : ℕ} (a : Fin d → K) (v : Fin n → K) : Fin d × Fin n → K :=
  fun p => a p.1 * v p.2

@[simp] lemma tensorCoordEquiv_tmul {d n : ℕ} (a : Fin d → K) (v : Fin n → K) :
    tensorCoordEquiv K d n (a ⊗ₜ[K] v) = pureTensor a v := by
  funext p
  change ((Module.Basis.tensorProduct (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin n))).repr
      (a ⊗ₜ[K] v)) p = a p.1 * v p.2
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_repr, smul_eq_mul]
  ring

/-- The multiplication map in coordinates. -/
noncomputable def muCoord : (Fin d × Fin n → K) →ₗ[K] (Fin n → K) where
  toFun T l := ∑ p : Fin d × Fin n, T p * M.act p.1 p.2 l
  map_add' := by
    intro S T
    funext l
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c T
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

@[simp] lemma muCoord_pureTensor (a : Fin d → K) (v : Fin n → K) :
    muCoord M (pureTensor a v) = M.actVec a v := by
  funext l
  simp only [muCoord, LinearMap.coe_mk, AddHom.coe_mk, pureTensor, actVec_apply]
  rw [Fintype.sum_prod_type]

/-- `K(A,V)` in coordinates: the kernel of `muCoord`. -/
noncomputable def KsubCoord : Submodule K (Fin d × Fin n → K) :=
  LinearMap.ker M.muCoord

/-- `Z(A,V)` in coordinates: the span of pure tensors `a ⊗ v` with `a·v = 0`. -/
noncomputable def ZsubCoord : Submodule K (Fin d × Fin n → K) :=
  Submodule.span K {T | ∃ a v, M.actVec a v = 0 ∧ T = pureTensor a v}

/-- Transfer of the kernel along the standard basis identification. -/
lemma map_Ksub_eq : M.Ksub.map (tensorCoordEquiv K d n : (Fin d → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin d × Fin n → K)) = M.KsubCoord := by
  ext T
  constructor
  · rintro ⟨X, hX, rfl⟩
    have h : ∀ X : (Fin d → K) ⊗[K] (Fin n → K),
        M.muActual X = muCoord M (tensorCoordEquiv K d n X) := by
      intro X
      induction X using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => simp [hx, hy]
    have hX' : M.muActual X = 0 := hX
    change muCoord M (tensorCoordEquiv K d n X) = 0
    rw [← h, hX']
  · intro hT
    have h : ∀ X : (Fin d → K) ⊗[K] (Fin n → K),
        M.muActual X = muCoord M (tensorCoordEquiv K d n X) := by
      intro X
      induction X using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => simp [hx, hy]
    refine ⟨(tensorCoordEquiv K d n).symm T, ?_, by simp⟩
    change M.muActual ((tensorCoordEquiv K d n).symm T) = 0
    rw [h, LinearEquiv.apply_symm_apply]
    exact hT

/-- Transfer of `Z` along the standard basis identification. -/
lemma map_Zsub_eq : M.Zsub.map (tensorCoordEquiv K d n : (Fin d → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin d × Fin n → K)) = M.ZsubCoord := by
  have hset : (tensorCoordEquiv K d n) '' {X | ∃ a v, M.actVec a v = 0 ∧ X = a ⊗ₜ[K] v}
      = {T | ∃ a v, M.actVec a v = 0 ∧ T = pureTensor a v} := by
    ext T
    constructor
    · rintro ⟨X, ⟨a, v, h0, rfl⟩, rfl⟩
      exact ⟨a, v, h0, by simp⟩
    · rintro ⟨a, v, h0, rfl⟩
      exact ⟨a ⊗ₜ[K] v, ⟨a, v, h0, rfl⟩, by simp⟩
  rw [Zsub, ZsubCoord, ← hset]
  exact Submodule.map_span _ _

/-- Dimensions agree with the coordinate model. -/
lemma finrank_Ksub_eq : Module.finrank K M.Ksub = Module.finrank K M.KsubCoord := by
  rw [← M.map_Ksub_eq]
  exact (LinearEquiv.finrank_map_eq (tensorCoordEquiv K d n) M.Ksub).symm

lemma finrank_Zsub_eq : Module.finrank K M.Zsub = Module.finrank K M.ZsubCoord := by
  rw [← M.map_Zsub_eq]
  exact (LinearEquiv.finrank_map_eq (tensorCoordEquiv K d n) M.Zsub).symm

lemma isZad_iff_coord : M.IsZad ↔ M.KsubCoord = M.ZsubCoord := by
  constructor
  · intro h
    rw [← M.map_Ksub_eq, ← M.map_Zsub_eq, h]
  · intro h
    change M.Ksub = M.Zsub
    apply (Submodule.eq_of_le_of_finrank_eq M.Zsub_le_Ksub ?_).symm
    rw [M.finrank_Ksub_eq, M.finrank_Zsub_eq, h]

lemma defect_eq_coord :
    M.defect = Module.finrank K M.KsubCoord - Module.finrank K M.ZsubCoord := by
  simp only [defect, M.finrank_Ksub_eq, M.finrank_Zsub_eq]

/-! ## Dimension of `K(A,V)` -/

/-- The finrank of the coordinate tensor space is `d * n`. -/
lemma finrank_tensorCoord (K : Type*) [Field K] (d n : ℕ) :
    Module.finrank K (Fin d × Fin n → K) = d * n := by
  rw [Module.finrank_pi]
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- If `u : Fin d` acts as the identity on the module
(`M.act u j l = if j = l then 1 else 0`), then `μ_{A,V}` is surjective, hence
`dim K(A,V) = d * n - n`. -/
lemma finrank_KsubCoord_of_unit (u : Fin d)
    (hun : ∀ j l : Fin n, M.act u j l = if j = l then (1 : K) else 0) :
    Module.finrank K M.KsubCoord = d * n - n := by
  have hrange : LinearMap.range M.muCoord = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨pureTensor (Pi.single u 1) v, ?_⟩
    rw [muCoord_pureTensor]
    funext l
    simp only [actVec_apply, Pi.single_apply]
    have hinner : ∀ i : Fin d,
        ∑ j : Fin n, (if i = u then (1 : K) else 0) * v j * M.act i j l =
          if i = u then ∑ j : Fin n, v j * M.act u j l else 0 := by
      intro i
      by_cases hi : i = u
      · subst hi; simp
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    rw [Finset.sum_eq_single u]
    · simp only [ite_true, hun]
      rw [Finset.sum_eq_single l]
      · simp only [↓reduceIte, mul_one]
      · intro j _ hj; simp [hj]
      · intro h; simp at h
    · intro i _ hi; simp [hi]
    · intro h; simp at h
  have hrank := LinearMap.finrank_range_add_finrank_ker M.muCoord
  have hdim : Module.finrank K (Fin d × Fin n → K) = d * n := finrank_tensorCoord K d n
  have hcod : Module.finrank K (Fin n → K) = n := by simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hrange, finrank_top, hcod, hdim] at hrank
  change Module.finrank K (LinearMap.ker M.muCoord) = d * n - n
  rw [← hrank]
  exact (Nat.add_sub_cancel_left n (Module.finrank K (LinearMap.ker M.muCoord))).symm

/-- The range of `muCoord` is the span of the column vectors
`actVec (Pi.single i 1) (Pi.single j 1)`. -/
lemma range_muCoord_eq_span :
    LinearMap.range M.muCoord =
      Submodule.span K (Set.range fun p : Fin d × Fin n =>
        M.actVec (Pi.single p.1 1) (Pi.single p.2 1)) := by
  have hbasis : ∀ p : Fin d × Fin n,
      M.muCoord (Pi.single p (1 : K)) =
        M.actVec (Pi.single p.1 1) (Pi.single p.2 1) := by
    intro p
    have hpt : (Pi.single p (1 : K) : Fin d × Fin n → K) =
        pureTensor (Pi.single p.1 (1 : K)) (Pi.single p.2 (1 : K)) := by
      funext q
      rcases q with ⟨q1, q2⟩
      simp only [Pi.single_apply, pureTensor, Prod.ext_iff]
      by_cases h1 : q1 = p.1 <;> by_cases h2 : q2 = p.2 <;> simp [h1, h2]
    rw [hpt, muCoord_pureTensor]
  apply le_antisymm
  · intro X hX
    rw [LinearMap.mem_range] at hX
    obtain ⟨T, rfl⟩ := hX
    have hT : T = ∑ p : Fin d × Fin n, T p • (Pi.single p (1 : K) : Fin d × Fin n → K) := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, mul_one]
      · intro p _ hp; simp [Ne.symm hp]
      · intro h; simp at h
    rw [hT, map_sum]
    apply Submodule.sum_mem
    intro p _
    rw [map_smul, hbasis p]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact LinearMap.mem_range.mpr ⟨Pi.single p (1 : K), by rw [hbasis]⟩

/-! ## Coordinate subspaces of the tensor model -/

/-- The coordinate subspace of `ι → K` supported on a finset `S`: all functions
vanishing outside `S`. -/
def coordZeroSubmodule (K : Type*) [Field K] (ι : Type*) [DecidableEq ι] (S : Finset ι) :
    Submodule K (ι → K) where
  carrier := {T | ∀ p, p ∉ S → T p = 0}
  zero_mem' := by intro p _; rfl
  add_mem' := by
    intro x y hx hy p hp
    simp only [Pi.add_apply, hx p hp, hy p hp, add_zero]
  smul_mem' := by
    intro c x hx p hp
    simp only [Pi.smul_apply, hx p hp, smul_eq_mul, mul_zero]

@[simp] lemma mem_coordZeroSubmodule (K : Type*) [Field K] {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {T : ι → K} :
    T ∈ coordZeroSubmodule K ι S ↔ ∀ p, p ∉ S → T p = 0 := Iff.rfl

/-- A linear equivalence between a coordinate subspace and functions on `S`. -/
noncomputable def coordZeroEquiv (K : Type*) [Field K] (ι : Type*) [DecidableEq ι] [Fintype ι]
    (S : Finset ι) : coordZeroSubmodule K ι S ≃ₗ[K] (S → K) where
  toFun T := fun p => T.1 p.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  invFun f :=
    ⟨fun p => if h : p ∈ S then f ⟨p, h⟩ else 0, by
      intro p hp
      simp [hp]⟩
  left_inv := by
    intro T
    ext p
    by_cases hp : p ∈ S
    · simp [hp]
    · simp [hp, T.2 p hp]
  right_inv := by
    intro f
    funext p
    simp [p.2]

/-- The coordinate subspace supported on `S` has dimension `S.card`. -/
lemma finrank_coordZeroSubmodule (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (S : Finset ι) :
    Module.finrank K (coordZeroSubmodule K ι S) = S.card := by
  rw [LinearEquiv.finrank_eq (coordZeroEquiv K ι S)]
  rw [Module.finrank_pi]
  simp only [Fintype.card_coe]

/-- Characterization of membership in `Z(A,V)` by coordinates, via the
coordinate subspace supported on `S`. -/
lemma ZsubCoord_le_coordZeroSubmodule (S : Finset (Fin d × Fin n))
    (h : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    M.ZsubCoord ≤ coordZeroSubmodule K (Fin d × Fin n) S := by
  apply Submodule.span_le.mpr
  rintro T ⟨a, v, h0, rfl⟩
  exact (mem_coordZeroSubmodule K).mpr (h a v h0)

/-- `ZsubCoord` contains pure tensors with zero action. -/
lemma tmul_mem_ZsubCoord {a : Fin d → K} {v : Fin n → K} (h : M.actVec a v = 0) :
    pureTensor a v ∈ M.ZsubCoord := by
  apply Submodule.subset_span
  exact ⟨a, v, h, rfl⟩

/-- Conversely, if every basis tensor indexed by `S` has zero action, then the
coordinate subspace supported on `S` lies in `Z(A,V)`. -/
lemma coordZeroSubmodule_le_ZsubCoord (S : Finset (Fin d × Fin n))
    (h : ∀ p ∈ S, M.act p.1 p.2 = 0) :
    coordZeroSubmodule K (Fin d × Fin n) S ≤ M.ZsubCoord := by
  intro T hT
  have hTsum : T = ∑ p ∈ S, T p • (Pi.single p (1 : K) : Fin d × Fin n → K) := by
    funext q
    by_cases hq : q ∈ S
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, mul_one]
      · intro p _ hp
        have hpq : q ≠ p := fun h => hp h.symm
        simp [hpq]
      · intro hnot; exact absurd hq hnot
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_zero]
      · exact (mem_coordZeroSubmodule K).mp hT q hq
      · intro p hp
        have hqp : q ≠ p := fun h => hq (h ▸ hp)
        simp [hqp]
  rw [hTsum]
  apply Submodule.sum_mem
  intro p hp
  apply Submodule.smul_mem
  have hpt : (Pi.single p (1 : K) : Fin d × Fin n → K) =
      pureTensor (Pi.single p.1 (1 : K)) (Pi.single p.2 (1 : K)) := by
    funext q
    rcases q with ⟨q1, q2⟩
    simp only [Pi.single_apply, pureTensor, Prod.ext_iff]
    by_cases h1 : q1 = p.1 <;> by_cases h2 : q2 = p.2 <;> simp [h1, h2]
  rw [hpt]
  apply M.tmul_mem_ZsubCoord
  funext l
  simp only [actVec_apply, Pi.single_apply]
  have hinner : ∀ i : Fin d,
      ∑ j : Fin n, (if i = p.1 then (1 : K) else 0) *
          (if j = p.2 then (1 : K) else 0) * M.act i j l =
        if i = p.1 then M.act p.1 p.2 l else 0 := by
    intro i
    by_cases hi : i = p.1
    · subst hi
      simp only [ite_true]
      rw [Finset.sum_eq_single p.2]
      · simp only [↓reduceIte, mul_one, one_mul]
      · intro j _ hj; simp [hj]
      · intro hnot; simp at hnot
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true]
    exact congrFun (h p hp) l
  · intro i _ hi; simp [hi]
  · intro hnot; simp at hnot

/-- If `Z(A,V)` is cut out by the coordinate finset `S`, its dimension is `S.card`. -/
lemma finrank_ZsubCoord_of_coordZero (S : Finset (Fin d × Fin n))
    (hzero : ∀ p ∈ S, M.act p.1 p.2 = 0)
    (hspan : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    Module.finrank K M.ZsubCoord = S.card := by
  have heq : M.ZsubCoord = coordZeroSubmodule K (Fin d × Fin n) S :=
    le_antisymm (M.ZsubCoord_le_coordZeroSubmodule S hspan)
      (M.coordZeroSubmodule_le_ZsubCoord S hzero)
  rw [heq, finrank_coordZeroSubmodule]

/-- If `Z(A,V)` is cut out by the coordinate finset `S`, then so is `Z(A,V)`
in the tensor-product model and its dimension is `S.card`. -/
lemma finrank_Zsub_of_coordZero (S : Finset (Fin d × Fin n))
    (hzero : ∀ p ∈ S, M.act p.1 p.2 = 0)
    (hspan : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    Module.finrank K M.Zsub = S.card := by
  rw [M.finrank_Zsub_eq]
  exact M.finrank_ZsubCoord_of_coordZero S hzero hspan

/-! ## Linear independence via coordinates -/

/-- A family of `m` vectors in a coordinate space is linearly independent if its
values at selected coordinates form the identity matrix. -/
lemma linearIndependent_of_coord_eval {ι : Type*} [DecidableEq ι] {m : ℕ}
    (v : Fin m → ι → K) (coord : Fin m → ι)
    (hmat : ∀ r r' : Fin m, v r (coord r') = if r = r' then 1 else 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hsum := congrFun hg (coord r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  have hterm : ∀ r' : Fin m, v r' (coord r) = if r' = r then 1 else 0 := by
    intro r'
    simpa [eq_comm] using hmat r' r
  rw [Finset.sum_congr rfl (fun r' _ => by rw [hterm r'])] at hsum
  simpa using hsum

/-- Coordinate version of `Z(A,V) ⊆ K(A,V)`. -/
lemma ZsubCoord_le_KsubCoord : M.ZsubCoord ≤ M.KsubCoord := by
  apply Submodule.span_le.mpr
  rintro T ⟨a, v, h0, rfl⟩
  change M.muCoord (pureTensor a v) = 0
  rw [muCoord_pureTensor]
  exact h0

/-- A standard basis tensor supported at a pair `p` with zero action belongs to
`Z(A,V)`. -/
lemma single_mem_ZsubCoord {p : Fin d × Fin n} (h : M.act p.1 p.2 = 0) :
    (Pi.single p (1 : K) : Fin d × Fin n → K) ∈ M.ZsubCoord := by
  have hpt : (Pi.single p (1 : K) : Fin d × Fin n → K) =
      pureTensor (Pi.single p.1 (1 : K)) (Pi.single p.2 (1 : K)) := by
    funext q
    rcases q with ⟨q1, q2⟩
    simp only [Pi.single_apply, pureTensor, Prod.ext_iff]
    by_cases h1 : q1 = p.1 <;> by_cases h2 : q2 = p.2 <;> simp [h1, h2]
  rw [hpt]
  apply M.tmul_mem_ZsubCoord
  funext l
  simp only [actVec_apply, Pi.single_apply]
  have hinner : ∀ i : Fin d,
      ∑ j : Fin n, (if i = p.1 then (1 : K) else 0) *
          (if j = p.2 then (1 : K) else 0) * M.act i j l =
        if i = p.1 then M.act p.1 p.2 l else 0 := by
    intro i
    by_cases hi : i = p.1
    · subst hi
      simp only [ite_true]
      rw [Finset.sum_eq_single p.2]
      · simp only [↓reduceIte, mul_one, one_mul]
      · intro j _ hj; simp [hj]
      · intro hnot; simp at hnot
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true]
    exact congrFun h l
  · intro i _ hi; simp [hi]
  · intro hnot; simp at hnot

/-- If the values at selected coordinates form an upper triangular matrix with
diagonal entries one, the family is linearly independent. -/
lemma linearIndependent_of_coord_triangular {ι : Type*} [DecidableEq ι] {m : ℕ}
    (v : Fin m → ι → K) (coord : Fin m → ι)
    (hdiag : ∀ r : Fin m, v r (coord r) = 1)
    (hlower : ∀ r r' : Fin m, r < r' → v r' (coord r) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hval_nat : ∀ k (hk : k < m), g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set r : Fin m := ⟨k, hk⟩
      have hsum := congrFun hg (coord r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
      rw [Finset.sum_eq_single r] at hsum
      · simpa [r, hdiag r] using hsum
      · intro r' _ hr'
        by_cases hlt : r'.val < k
        · have hzero : g r' = 0 := ih r'.val hlt r'.isLt
          rw [hzero]; simp
        · have hne : r'.val ≠ k := by
            intro h
            apply hr'
            ext
            simpa [r] using h
          have hgt : k < r'.val :=
            lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne h.symm)
          have hltFin : r < r' := by
            change r.val < r'.val
            simpa [r] using hgt
          rw [hlower r r' hltFin]; simp
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
  intro r
  exact hval_nat r.val r.isLt

/-- If `m` linearly independent zero-action tensors lie in `Z(A,V)` and
`dim K(A,V) = m`, then `Z(A,V) = K(A,V)` and `V` is zero action determined. -/
lemma isZad_of_linearIndependent_span {m : ℕ} {v : Fin m → (Fin d × Fin n → K)}
    (hv_ind : LinearIndependent K v)
    (hv_mem : ∀ r, v r ∈ M.ZsubCoord)
    (hK : Module.finrank K M.KsubCoord = m) :
    M.IsZad := by
  rw [M.isZad_iff_coord]
  have hspan_le : Submodule.span K (Set.range v) ≤ M.ZsubCoord := by
    apply Submodule.span_le.mpr
    rintro X ⟨r, rfl⟩
    exact hv_mem r
  have hdim_span : Module.finrank K (Submodule.span K (Set.range v)) = m := by
    have h := finrank_span_eq_card hv_ind
    simpa using h
  have hZdim : Module.finrank K M.ZsubCoord = m := by
    apply le_antisymm
    · rw [← hK]
      exact Submodule.finrank_mono M.ZsubCoord_le_KsubCoord
    · rw [← hdim_span]
      exact Submodule.finrank_mono hspan_le
  exact (Submodule.eq_of_le_of_finrank_eq M.ZsubCoord_le_KsubCoord
    (by rw [hZdim, hK])).symm

lemma actVec_single_single (i : Fin d) (j : Fin n) (l : Fin n) :
    M.actVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) l = M.act i j l := by
  simp only [actVec_apply, Pi.single_apply]
  have hinner : ∀ i' : Fin d,
      ∑ j' : Fin n, (if i' = i then (1 : K) else 0) *
          (if j' = j then (1 : K) else 0) * M.act i' j' l =
        if i' = i then M.act i j l else 0 := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      simp only [ite_true]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, one_mul]
      · intro j' _ hj'; simp [hj']
      · intro hnot; simp at hnot
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i' _ => hinner i')]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro i' _ hi'; simp [hi']
  · intro hnot; simp at hnot

/-- Rank–nullity formula for `K(A,V)` in terms of the rank of `μ`. -/
lemma finrank_KsubCoord_of_finrank_range (r : ℕ)
    (hr : Module.finrank K (LinearMap.range M.muCoord) = r) :
    Module.finrank K M.KsubCoord = d * n - r := by
  have hrank := LinearMap.finrank_range_add_finrank_ker M.muCoord
  have hdim : Module.finrank K (Fin d × Fin n → K) = d * n := finrank_tensorCoord K d n
  rw [hr, hdim] at hrank
  change Module.finrank K (LinearMap.ker M.muCoord) = d * n - r
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hrank)

/-- The range of `μ` is the coordinate subspace on `S` when all columns vanish
outside `S` and each coordinate in `S` occurs as a column. -/
lemma range_muCoord_eq_coordZero (S : Finset (Fin n))
    (hcol : ∀ i j l, l ∉ S → M.act i j l = 0)
    (hsurj : ∀ l ∈ S, ∃ i j, ∀ l', M.act i j l' = if l' = l then (1 : K) else 0) :
    LinearMap.range M.muCoord = coordZeroSubmodule K (Fin n) S := by
  rw [M.range_muCoord_eq_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    apply (mem_coordZeroSubmodule K).mpr
    intro l hl
    simp only [M.actVec_single_single]
    exact hcol p.1 p.2 l hl
  · intro T hT
    have hTsum : T = ∑ l ∈ S, T l • (Pi.single l (1 : K) : Fin n → K) := by
      funext q
      by_cases hq : q ∈ S
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, mul_one]
        · intro l _ hl
          have hql : q ≠ l := fun h => hl h.symm
          simp [hql]
        · intro hnot; exact absurd hq hnot
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_zero]
        · exact (mem_coordZeroSubmodule K).mp hT q hq
        · intro l hlS
          have hql : q ≠ l := fun h => hq (h ▸ hlS)
          simp [hql]
    rw [hTsum]
    apply Submodule.sum_mem
    intro l hl
    apply Submodule.smul_mem
    obtain ⟨i, j, hij⟩ := hsurj l hl
    have hvec : (Pi.single l (1 : K) : Fin n → K) =
        M.actVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) := by
      funext l'
      rw [Pi.single_apply, M.actVec_single_single]
      exact (hij l').symm
    rw [hvec]
    exact Submodule.subset_span ⟨(i, j), rfl⟩


end ModTable

end ZadConcrete
end Zpd

namespace Zpd
namespace ZadConcrete
namespace N2

open ModTable

variable {K : Type*} [Field K]

/-! ## The modules `M₄` and `W₅` -/

/-- Action table of `M₄`: basis `q₀,q₁,w₀,w₁`; `x q₀ = w₀`, `x q₁ = w₁`,
`y q₀ = w₁`. -/
noncomputable def actM4 (K : Type*) [Field K] (i : Fin 2) (j : Fin 4) (l : Fin 4) : K :=
  if i = 0 ∧ ((j = 0 ∧ l = 2) ∨ (j = 1 ∧ l = 3)) then 1
  else if i = 1 ∧ j = 0 ∧ l = 3 then 1
  else 0

/-- The `N₂`-module `M₄`. -/
noncomputable def modM4 (K : Type*) [Field K] : ModTable K 2 4 := ⟨actM4 K⟩

/-- Action table of `W₅`: basis `q₀,q₁,w₀,w₁,p`; `x q₀ = w₀`, `x q₁ = w₁`,
`x p = w₀`, `y q₀ = w₁`. -/
noncomputable def actW5 (K : Type*) [Field K] (i : Fin 2) (j : Fin 5) (l : Fin 5) : K :=
  if i = 0 ∧ ((j = 0 ∧ l = 2) ∨ (j = 1 ∧ l = 3) ∨ (j = 4 ∧ l = 2)) then 1
  else if i = 1 ∧ j = 0 ∧ l = 3 then 1
  else 0

/-- The `N₂`-module `W₅`. -/
noncomputable def modW5 (K : Type*) [Field K] : ModTable K 2 5 := ⟨actW5 K⟩

/-! ## The rank of `μ` on `M₄` and `W₅` -/

/-- The range of `μ` on `M₄` is the coordinate subspace spanned by `w₀,w₁`. -/
lemma range_muCoord_M4 :
    LinearMap.range (modM4 K).muCoord = coordZeroSubmodule K (Fin 4) {2, 3} := by
  apply ModTable.range_muCoord_eq_coordZero
  · intro i j l hl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [modM4, actM4]
  · intro l hl
    fin_cases l
    · simp at hl
    · simp at hl
    · exact ⟨0, 0, by intro l'; fin_cases l' <;> simp [modM4, actM4]⟩
    · exact ⟨0, 1, by intro l'; fin_cases l' <;> simp [modM4, actM4]⟩

/-- The range of `μ` on `W₅` is the coordinate subspace spanned by `w₀,w₁`. -/
lemma range_muCoord_W5 :
    LinearMap.range (modW5 K).muCoord = coordZeroSubmodule K (Fin 5) {2, 3} := by
  apply ModTable.range_muCoord_eq_coordZero
  · intro i j l hl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [modW5, actW5]
  · intro l hl
    fin_cases l
    · simp at hl
    · simp at hl
    · exact ⟨0, 0, by intro l'; fin_cases l' <;> simp [modW5, actW5]⟩
    · exact ⟨0, 1, by intro l'; fin_cases l' <;> simp [modW5, actW5]⟩
    · simp at hl

/-- `dim K(N₂, M₄) = 6`. -/
lemma finrank_Ksub_M4 : Module.finrank K (modM4 K).KsubCoord = 6 := by
  have hrange : Module.finrank K (LinearMap.range (modM4 K).muCoord) = 2 := by
    rw [range_muCoord_M4]
    rw [finrank_coordZeroSubmodule]
    simp only [Fin.isValue, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd]
  have h := (modM4 K).finrank_KsubCoord_of_finrank_range 2 hrange
  simpa using h

/-- `dim K(N₂, W₅) = 8`. -/
lemma finrank_Ksub_W5 : Module.finrank K (modW5 K).KsubCoord = 8 := by
  have hrange : Module.finrank K (LinearMap.range (modW5 K).muCoord) = 2 := by
    rw [range_muCoord_W5]
    rw [finrank_coordZeroSubmodule]
    simp only [Fin.isValue, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Nat.reduceAdd]
  have h := (modW5 K).finrank_KsubCoord_of_finrank_range 2 hrange
  simpa using h

/-! ## `Z(N₂, M₄)`: dimension 5 and defect 1 -/

/-- Coordinate finset supporting `Z(N₂, M₄)`:
`x⊗w₀, x⊗w₁, y⊗w₀, y⊗w₁, y⊗q₁`. -/
def SZ4 : Finset (Fin 2 × Fin 4) := {(0, 2), (0, 3), (1, 2), (1, 3), (1, 1)}

/-- Coordinate equations for a zero-action tensor on `M₄`. -/
lemma actVec_M4_coords (a : Fin 2 → K) (v : Fin 4 → K)
    (h0 : (modM4 K).actVec a v = 0) :
    a 0 * v 0 = 0 ∧ a 0 * v 1 + a 1 * v 0 = 0 := by
  constructor
  · have h := congrFun h0 2
    simp only [ModTable.actVec_apply, modM4, actM4, Fin.sum_univ_two,
      Fin.sum_univ_four] at h
    simpa using h
  · have h := congrFun h0 3
    simp only [ModTable.actVec_apply, modM4, actM4, Fin.sum_univ_two,
      Fin.sum_univ_four] at h
    simpa using h

/-- `Z(N₂, M₄)` is the coordinate subspace supported on `SZ4`. -/
lemma finrank_Zsub_M4 : Module.finrank K (modM4 K).ZsubCoord = 5 := by
  have hzero : ∀ p ∈ SZ4, (modM4 K).act p.1 p.2 = 0 := by
    intro p hp
    rcases p with ⟨i, j⟩
    simp only [SZ4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      funext l
      fin_cases l <;> simp [modM4, actM4]
  have hspan : ∀ a v, (modM4 K).actVec a v = 0 → ∀ p, p ∉ SZ4 → a p.1 * v p.2 = 0 := by
    intro a v h0 p hp
    obtain ⟨h00, h01⟩ := actVec_M4_coords a v h0
    have ha0v1 : a 0 * v 1 = 0 := by
      by_cases ha0 : a 0 = 0
      · simp [ha0]
      · have hv0 : v 0 = 0 := by
          rcases mul_eq_zero.mp h00 with h | h
          · exact absurd h ha0
          · exact h
        simpa [hv0] using h01
    have ha1v0 : a 1 * v 0 = 0 := by
      by_cases ha0 : a 0 = 0
      · simpa [ha0] using h01
      · have hv0 : v 0 = 0 := by
          rcases mul_eq_zero.mp h00 with h | h
          · exact absurd h ha0
          · exact h
        simp [hv0]
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp_all [SZ4]
  rw [(modM4 K).finrank_ZsubCoord_of_coordZero SZ4 hzero hspan]
  simp [SZ4]

/-- `δ(N₂, M₄) = 1`. -/
lemma defect_M4 : (modM4 K).defect = 1 := by
  rw [(modM4 K).defect_eq_coord, finrank_Ksub_M4, finrank_Zsub_M4]

/-- `M₄` is not zero action determined. -/
lemma not_isZad_M4 : ¬ (modM4 K).IsZad := by
  intro h
  have h0 := (modM4 K).defect_eq_zero_of_isZad h
  rw [defect_M4] at h0
  exact absurd h0 (by norm_num)

/-! ## The eight zero-action tensors of `W₅` -/

/-- Eight explicit zero-action tensors on `W₅`, in triangular order. -/
noncomputable def w5vec (K : Type*) [Field K] (r : Fin 8) : Fin 2 × Fin 5 → K :=
  match r with
  | 0 => pureTensor (Pi.single 0 (1 : K) : Fin 2 → K) (Pi.single 2 (1 : K) : Fin 5 → K)
  | 1 => pureTensor (Pi.single 0 (1 : K) : Fin 2 → K) (Pi.single 3 (1 : K) : Fin 5 → K)
  | 2 => pureTensor (Pi.single 1 (1 : K) : Fin 2 → K) (Pi.single 2 (1 : K) : Fin 5 → K)
  | 3 => pureTensor (Pi.single 1 (1 : K) : Fin 2 → K) (Pi.single 3 (1 : K) : Fin 5 → K)
  | 4 => pureTensor ((Pi.single 0 (1 : K) : Fin 2 → K) + Pi.single 1 (1 : K))
      ((Pi.single 0 (1 : K) : Fin 5 → K) - Pi.single 1 (1 : K) - Pi.single 4 (1 : K))
  | 5 => pureTensor (Pi.single 1 (1 : K) : Fin 2 → K) (Pi.single 1 (1 : K) : Fin 5 → K)
  | 6 => pureTensor (Pi.single 1 (1 : K) : Fin 2 → K) (Pi.single 4 (1 : K) : Fin 5 → K)
  | 7 => pureTensor (Pi.single 0 (1 : K) : Fin 2 → K)
      ((Pi.single 0 (1 : K) : Fin 5 → K) - Pi.single 4 (1 : K))

/-- Each `w5vec r` is a zero-action tensor. -/
lemma w5vec_mem_ZsubCoord (r : Fin 8) : w5vec K r ∈ (modW5 K).ZsubCoord := by
  fin_cases r
  all_goals
    apply (modW5 K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;>
      simp [ModTable.actVec_apply, modW5, actW5, Fin.sum_univ_two, Fin.sum_univ_five]

/-- The eight tensors are linearly independent (triangular coordinates). -/
lemma w5vec_linearIndependent : LinearIndependent K (w5vec K) := by
  apply linearIndependent_of_coord_triangular
    (coord := fun r : Fin 8 =>
      match r with
      | 0 => ((0 : Fin 2), (2 : Fin 5))
      | 1 => ((0 : Fin 2), (3 : Fin 5))
      | 2 => ((1 : Fin 2), (2 : Fin 5))
      | 3 => ((1 : Fin 2), (3 : Fin 5))
      | 4 => ((1 : Fin 2), (0 : Fin 5))
      | 5 => ((1 : Fin 2), (1 : Fin 5))
      | 6 => ((1 : Fin 2), (4 : Fin 5))
      | 7 => ((0 : Fin 2), (0 : Fin 5)))
  · intro r
    fin_cases r <;> simp [w5vec, pureTensor, Pi.single_apply]
  · intro r r' hrr'
    fin_cases r <;> fin_cases r' <;> simp_all [w5vec, pureTensor, Pi.single_apply]

/-- `W₅` is zero action determined. -/
lemma isZad_W5 : (modW5 K).IsZad := by
  exact (modW5 K).isZad_of_linearIndependent_span (v := w5vec K)
    (w5vec_linearIndependent (K := K)) (fun r => w5vec_mem_ZsubCoord r) finrank_Ksub_W5

/-- `δ(N₂, W₅) = 0`, so `dim Z(N₂,W₅) = 8`. -/
lemma finrank_Zsub_W5 : Module.finrank K (modW5 K).ZsubCoord = 8 := by
  have h := (modW5 K).isZad_iff_coord.mp isZad_W5
  rw [← h, finrank_Ksub_W5]

/-- `δ(N₂, W₅) = 0`. -/
lemma defect_W5 : (modW5 K).defect = 0 :=
  (modW5 K).defect_eq_zero_of_isZad isZad_W5

/-! ## `M₄` is an invariant submodule of `W₅` -/

/-- The inclusion `M₄ ↪ W₅` (adding the fifth basis vector `p`). -/
noncomputable def inclV (K : Type*) [Field K] : (Fin 4 → K) →ₗ[K] (Fin 5 → K) where
  toFun v l := if h : l.val < 4 then v ⟨l.val, h⟩ else 0
  map_add' := by
    intro v w
    funext l
    by_cases h : l.val < 4 <;> simp [h]
  map_smul' := by
    intro c v
    funext l
    by_cases h : l.val < 4 <;> simp [h]

/-- `M₄` is invariant under the `N₂`-action of `W₅`. -/
lemma inclV_actVec (i : Fin 2) (v : Fin 4 → K) :
    inclV K ((modM4 K).actVec (Pi.single i (1 : K)) v) =
      (modW5 K).actVec (Pi.single i (1 : K)) (inclV K v) := by
  funext l
  fin_cases i <;> fin_cases l <;>
    simp [inclV, ModTable.actVec_apply, modM4, modW5, actM4, actW5,
      Fin.sum_univ_four, Fin.sum_univ_five]
  all_goals try ring

/-! ## Packaged statements -/

/-- Proposition `prop:n2-supermodule`: `M₄` is an invariant submodule of `W₅`
and `W₅` is zero action determined (defect `0`, `dim K = dim Z = 8`). -/
theorem prop_n2_supermodule :
    (∀ i : Fin 2, ∀ v : Fin 4 → K,
      inclV K ((modM4 K).actVec (Pi.single i (1 : K)) v) =
        (modW5 K).actVec (Pi.single i (1 : K)) (inclV K v)) ∧
    Module.finrank K (modW5 K).KsubCoord = 8 ∧
    Module.finrank K (modW5 K).ZsubCoord = 8 ∧
    (modW5 K).defect = 0 ∧
    (modW5 K).IsZad :=
  ⟨fun i v => inclV_actVec i v, finrank_Ksub_W5, finrank_Zsub_W5, defect_W5, isZad_W5⟩

/-- The explicit part of `prop:n2-first-failure`: the four-dimensional module
`M₄` is not zero action determined and has defect `1`. -/
theorem prop_n2_first_failure_explicit :
    Module.finrank K (modM4 K).KsubCoord = 6 ∧
    Module.finrank K (modM4 K).ZsubCoord = 5 ∧
    (modM4 K).defect = 1 ∧
    ¬ (modM4 K).IsZad :=
  ⟨finrank_Ksub_M4, finrank_Zsub_M4, defect_M4, not_isZad_M4⟩

end N2

end ZadConcrete
end Zpd

/-!
# `prop:end-criterion-fails`

Explicit counterexample to the naive endomorphism-dimension criterion for
zero action determined modules.

The algebra `A_NC = F⟨x,y⟩/(x², y², xy)` has dimension four with basis
`1, x, y, z = yx`; the module `V` has dimension three with basis
`w₀, w₁, w₂` and action `x w₀ = w₁`, `y w₁ = w₂`, `z w₀ = w₂`, all other
radical actions zero.

We prove over every field `K`:
* `dim K(A_NC, V) = 9`;
* `dim Z(A_NC, V) = 7`;
* `δ(A_NC, V) = 2`, so `V` is not zero action determined;
* `dim_K End_{A_NC}(V) = 2` with explicit basis `{Id, T₀}` where
  `T₀ w₀ = w₂` and `T₀ w₁ = T₀ w₂ = 0`;
* `dim V = 3 > 2 = dim End`, so the endomorphism criterion fails.
-/

namespace Zpd
namespace ZadConcrete
namespace NC4

open ModTable

variable {K : Type*} [Field K]

/-! ## The action table -/

/-- Action table of the `A_NC`-module `V`:
`e₀ = 1`, `e₁ = x`, `e₂ = y`, `e₃ = z = yx`; module basis `w₀, w₁, w₂`.
The radical acts by `x·w₀ = w₁`, `y·w₁ = w₂`, `z·w₀ = w₂`. -/
noncomputable def act (K : Type*) [Field K] (i : Fin 4) (j : Fin 3) (l : Fin 3) : K :=
  if i = 0 ∧ j = l then 1
  else if i = 1 ∧ j = 0 ∧ l = 1 then 1
  else if i = 2 ∧ j = 1 ∧ l = 2 then 1
  else if i = 3 ∧ j = 0 ∧ l = 2 then 1
  else 0

/-- The `A_NC`-module table. -/
noncomputable def mod (K : Type*) [Field K] : ModTable K 4 3 := ⟨act K⟩

/-- Coordinate formula for the action of a general algebra vector. -/
lemma actVec_coords (a : Fin 4 → K) (v : Fin 3 → K) :
    (mod K).actVec a v 0 = a 0 * v 0 ∧
    (mod K).actVec a v 1 = a 0 * v 1 + a 1 * v 0 ∧
    (mod K).actVec a v 2 = a 0 * v 2 + a 2 * v 1 + a 3 * v 0 := by
  simp only [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.isValue, and_self, ↓reduceIte, mul_one, one_ne_zero, and_false, zero_ne_one, Fin.reduceEq, mul_zero, add_zero, and_true, zero_add]

/-- The unit basis element acts as the identity on `V`. -/
lemma act_unit (j l : Fin 3) : act K (0 : Fin 4) j l = if j = l then (1 : K) else 0 := by
  simp only [act]
  by_cases h : j = l <;> simp [h]

/-- `dim K(A_NC, V) = 9`. -/
lemma finrank_Ksub : Module.finrank K (mod K).KsubCoord = 9 := by
  have h := (mod K).finrank_KsubCoord_of_unit (0 : Fin 4) (fun j l => act_unit (K := K) j l)
  simpa [mod] using h

/-! ## The subspace `W` containing `Z(A_NC, V)` -/

/-- The codimension-five coordinate subspace
`{T : T₀₀ = T₀₁ = T₀₂ = T₁₀ = 0, T₂₁ + T₃₀ = 0}` containing `Z(A,N)`. -/
def W : Submodule K (Fin 4 × Fin 3 → K) where
  carrier := {T | T (0, 0) = 0 ∧ T (0, 1) = 0 ∧ T (0, 2) = 0 ∧
    T (1, 0) = 0 ∧ T (2, 1) + T (3, 0) = 0}
  zero_mem' := by simp only [Fin.isValue, Set.mem_ofPred_eq, Pi.zero_apply, add_zero, and_self]
  add_mem' := by
    rintro S T ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, h1, k1, add_zero]
    · simp only [Pi.add_apply, h2, k2, add_zero]
    · simp only [Pi.add_apply, h3, k3, add_zero]
    · simp only [Pi.add_apply, h4, k4, add_zero]
    · simp only [Pi.add_apply]
      have hsum : S (2, 1) + T (2, 1) + (S (3, 0) + T (3, 0)) =
          (S (2, 1) + S (3, 0)) + (T (2, 1) + T (3, 0)) := by ring
      rw [hsum, h5, k5, add_zero]
  smul_mem' := by
    rintro c S ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, h2, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, h3, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, h4, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_add, h5, mul_zero]

/-- `Z(A_NC, V) ⊆ W`. -/
lemma ZsubCoord_le_W : (mod K).ZsubCoord ≤ W := by
  apply Submodule.span_le.mpr
  rintro T ⟨a, v, h0, rfl⟩
  have hc := actVec_coords a v
  have e0 : a 0 * v 0 = 0 := by
    have h := congrFun h0 0
    rw [hc.1] at h
    simpa using h
  have e1 : a 0 * v 1 + a 1 * v 0 = 0 := by
    have h := congrFun h0 1
    rw [hc.2.1] at h
    simpa using h
  have e2 : a 0 * v 2 + a 2 * v 1 + a 3 * v 0 = 0 := by
    have h := congrFun h0 2
    rw [hc.2.2] at h
    simpa using h
  show pureTensor a v (0, 0) = 0 ∧ pureTensor a v (0, 1) = 0 ∧
    pureTensor a v (0, 2) = 0 ∧ pureTensor a v (1, 0) = 0 ∧
    pureTensor a v (2, 1) + pureTensor a v (3, 0) = 0
  simp only [pureTensor]
  by_cases ha0 : a 0 = 0
  · refine ⟨by simp [ha0], by simp [ha0], by simp [ha0], ?_, ?_⟩
    · have h10 : a 1 * v 0 = 0 := by
        simpa [ha0] using e1
      simpa using h10
    · have : a 2 * v 1 + a 3 * v 0 = 0 := by
        simpa [ha0] using e2
      simpa using this
  · have hv0 : v 0 = 0 := by
      rcases mul_eq_zero.mp e0 with h | h
      · exact absurd h ha0
      · exact h
    have hv1 : v 1 = 0 := by
      rcases mul_eq_zero.mp (by simpa [hv0] using e1 : a 0 * v 1 = 0) with h | h
      · exact absurd h ha0
      · exact h
    have hv2 : v 2 = 0 := by
      have h : a 0 * v 2 = 0 := by simpa [hv0, hv1] using e2
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' ha0
      · exact h'
    simp [hv0, hv1, hv2]

/-! ## Seven independent tensors spanning `W` -/

/-- The seven zero-action tensors spanning `Z(A_NC, V)`. -/
noncomputable def zvec (r : Fin 7) : Fin 4 × Fin 3 → K :=
  match r with
  | 0 => pureTensor (Pi.single 1 (1 : K)) (Pi.single 1 (1 : K))   -- x ⊗ w₁
  | 1 => pureTensor (Pi.single 1 (1 : K)) (Pi.single 2 (1 : K))   -- x ⊗ w₂
  | 2 => pureTensor ((Pi.single 2 (1 : K) : Fin 4 → K) - Pi.single 3 (1 : K))
      ((Pi.single 0 (1 : K) : Fin 3 → K) + Pi.single 1 (1 : K))   -- (y-z)⊗(w₀+w₁)
  | 3 => pureTensor (Pi.single 3 (1 : K)) (Pi.single 1 (1 : K))   -- z ⊗ w₁
  | 4 => pureTensor (Pi.single 2 (1 : K)) (Pi.single 2 (1 : K))   -- y ⊗ w₂
  | 5 => pureTensor (Pi.single 3 (1 : K)) (Pi.single 2 (1 : K))   -- z ⊗ w₂
  | 6 => pureTensor (Pi.single 2 (1 : K)) (Pi.single 0 (1 : K))   -- y ⊗ w₀

@[simp] lemma zvec_zero : zvec (K := K) 0 =
    pureTensor (Pi.single 1 (1 : K)) (Pi.single 1 (1 : K)) := rfl
@[simp] lemma zvec_one : zvec (K := K) 1 =
    pureTensor (Pi.single 1 (1 : K)) (Pi.single 2 (1 : K)) := rfl
@[simp] lemma zvec_two : zvec (K := K) 2 =
    pureTensor ((Pi.single 2 (1 : K) : Fin 4 → K) - Pi.single 3 (1 : K))
      ((Pi.single 0 (1 : K) : Fin 3 → K) + Pi.single 1 (1 : K)) := rfl
@[simp] lemma zvec_three : zvec (K := K) 3 =
    pureTensor (Pi.single 3 (1 : K)) (Pi.single 1 (1 : K)) := rfl
@[simp] lemma zvec_four : zvec (K := K) 4 =
    pureTensor (Pi.single 2 (1 : K)) (Pi.single 2 (1 : K)) := rfl
@[simp] lemma zvec_five : zvec (K := K) 5 =
    pureTensor (Pi.single 3 (1 : K)) (Pi.single 2 (1 : K)) := rfl
@[simp] lemma zvec_six : zvec (K := K) 6 =
    pureTensor (Pi.single 2 (1 : K)) (Pi.single 0 (1 : K)) := rfl

/-- Each of the seven tensors has zero action. -/
lemma zvec_mem_ZsubCoord (r : Fin 7) : zvec (K := K) r ∈ (mod K).ZsubCoord := by
  fin_cases r
  · -- 0: x ⊗ w₁
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 1: x ⊗ w₂
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 2: z ⊗ w₁
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 3: y ⊗ w₂
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 4: (y-z) ⊗ (w₀+w₁)
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 5: z ⊗ w₂
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]
  · -- 6: y ⊗ w₀
    apply (mod K).tmul_mem_ZsubCoord
    funext l
    fin_cases l <;> simp [ModTable.actVec_apply, mod, act, Fin.sum_univ_four, Fin.sum_univ_three]

/-- The seven tensors are linearly independent (triangular coordinate
extraction). -/
lemma zvec_linearIndependent : LinearIndependent K (zvec (K := K)) := by
  apply linearIndependent_of_coord_triangular
    (coord := fun r : Fin 7 =>
      match r with
      | 0 => ((1 : Fin 4), (1 : Fin 3))
      | 1 => ((1 : Fin 4), (2 : Fin 3))
      | 2 => ((2 : Fin 4), (1 : Fin 3))
      | 3 => ((3 : Fin 4), (1 : Fin 3))
      | 4 => ((2 : Fin 4), (2 : Fin 3))
      | 5 => ((3 : Fin 4), (2 : Fin 3))
      | 6 => ((2 : Fin 4), (0 : Fin 3)))
  · intro r
    fin_cases r <;> simp [zvec, pureTensor, Pi.single_apply]
  · intro r r' hrr'
    fin_cases r <;> fin_cases r' <;> simp_all [zvec, pureTensor, Pi.single_apply]

/-- The span of the seven tensors is all of `W`. -/
lemma W_le_span_zvec : W ≤ Submodule.span K (Set.range (zvec (K := K))) := by
  intro T hT
  obtain ⟨h00, h01, h02, h10, h23⟩ := hT
  have h30 : T (3, 0) = - T (2, 1) := eq_neg_of_add_eq_zero_right h23
  have hsum : T = T (1, 1) • zvec 0 + T (1, 2) • zvec 1 + T (2, 1) • zvec 2 +
      (T (3, 1) + T (2, 1)) • zvec 3 + T (2, 2) • zvec 4 + T (3, 2) • zvec 5 +
      (T (2, 0) - T (2, 1)) • zvec 6 := by
    funext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [zvec, pureTensor, Pi.single_apply, h00, h01, h02, h10, h23, h30]
    all_goals try ring
  rw [hsum]
  repeat' apply Submodule.add_mem
  all_goals apply Submodule.smul_mem
  all_goals exact Submodule.subset_span ⟨_, rfl⟩

/-- `dim Z(A_NC, V) = 7`. -/
lemma finrank_Zsub : Module.finrank K (mod K).ZsubCoord = 7 := by
  apply le_antisymm
  · have hle : (mod K).ZsubCoord ≤ W := ZsubCoord_le_W
    -- dim W ≤ 7 via the seven spanning tensors
    have hspan : W ≤ Submodule.span K (Set.range (zvec (K := K))) := W_le_span_zvec
    have hdim_span : Module.finrank K (Submodule.span K (Set.range (zvec (K := K)))) = 7 := by
      have h := finrank_span_eq_card (zvec_linearIndependent (K := K))
      simpa using h
    calc Module.finrank K (mod K).ZsubCoord ≤ Module.finrank K W := Submodule.finrank_mono hle
      _ ≤ Module.finrank K (Submodule.span K (Set.range (zvec (K := K)))) :=
          Submodule.finrank_mono hspan
      _ = 7 := hdim_span
  · have hle : Submodule.span K (Set.range (zvec (K := K))) ≤ (mod K).ZsubCoord := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      exact zvec_mem_ZsubCoord r
    have hdim_span : Module.finrank K (Submodule.span K (Set.range (zvec (K := K)))) = 7 := by
      have h := finrank_span_eq_card (zvec_linearIndependent (K := K))
      simpa using h
    calc (7 : ℕ) = Module.finrank K (Submodule.span K (Set.range (zvec (K := K)))) := hdim_span.symm
      _ ≤ Module.finrank K (mod K).ZsubCoord := Submodule.finrank_mono hle

/-- The defect of the counterexample is 2. -/
lemma defect_eq : (mod K).defect = 2 := by
  rw [(mod K).defect_eq_coord, finrank_Ksub, finrank_Zsub]

/-- The module is not zero action determined. -/
lemma not_isZad : ¬ (mod K).IsZad := by
  intro h
  have h0 := (mod K).defect_eq_zero_of_isZad h
  rw [defect_eq] at h0
  exact absurd h0 (by norm_num)

/-! ## The endomorphism space `End_{A_NC}(V)` -/

/-- The action of a basis element `e_i` (`1, x, y, z`) as a linear endomorphism
of the module `V`. -/
noncomputable def actLin (i : Fin 4) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v l := ∑ j : Fin 3, v j * act K i j l
  map_add' := by
    intro v w
    funext l
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The operator `T₀` with `T₀ w₀ = w₂` and `T₀ w₁ = T₀ w₂ = 0`. -/
noncomputable def T0op : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v := fun l => if l = 2 then v 0 else 0
  map_add' := by
    intro v w
    funext l
    by_cases h : l = 2 <;> simp [h]
  map_smul' := by
    intro c v
    funext l
    by_cases h : l = 2 <;> simp [h]

/-- The space of `A_NC`-linear endomorphisms of `V`: linear maps commuting with
all four basis actions. -/
noncomputable def EndSpace : Submodule K (Module.End K (Fin 3 → K)) where
  carrier := {T | ∀ i : Fin 4, ∀ v : Fin 3 → K, T (actLin i v) = actLin i (T v)}
  zero_mem' := by intro i v; simp
  add_mem' := by
    intro S T hS hT i v
    simp only [LinearMap.add_apply, hS i v, hT i v]
    exact (map_add (actLin i) (S v) (T v)).symm
  smul_mem' := by
    intro c S hS i v
    simp only [LinearMap.smul_apply, hS i v]
    exact (map_smul (actLin i) c (S v)).symm

/-- The identity operator belongs to `EndSpace`. -/
lemma id_mem_EndSpace : (LinearMap.id : (Fin 3 → K) →ₗ[K] (Fin 3 → K)) ∈ EndSpace := by
  intro i v
  rfl

/-- `T₀` commutes with all basis actions. -/
lemma T0op_mem_EndSpace : T0op (K := K) ∈ EndSpace := by
  intro i v
  funext l
  fin_cases i <;> fin_cases l <;>
    simp [T0op, actLin, act, Fin.sum_univ_three]

/-- The two-element family `Id, T₀` of endomorphisms. -/
noncomputable def endFamily (r : Fin 2) : Module.End K (Fin 3 → K) :=
  match r with
  | 0 => LinearMap.id
  | 1 => T0op

/-- Each member of `endFamily` is `A_NC`-linear. -/
lemma endFamily_mem_EndSpace (r : Fin 2) : endFamily (K := K) r ∈ EndSpace := by
  fin_cases r
  · exact id_mem_EndSpace
  · exact T0op_mem_EndSpace

/-- Any `A_NC`-linear endomorphism of `V` is a linear combination of `Id` and
`T₀`. -/
lemma endSpace_le_span :
    EndSpace (K := K) ≤ Submodule.span K (Set.range (endFamily (K := K))) := by
  intro T hT
  set w0 : Fin 3 → K := Pi.single 0 (1 : K)
  set c0 : K := T w0 0
  set c2 : K := T w0 2
  -- Component `1` of `T w₀` vanishes because `y w₀ = 0` and `y v = v₁ w₂`.
  have h01 : T w0 1 = 0 := by
    have h := congrFun (hT 2 w0) 2
    have h' : actLin (2 : Fin 4) w0 = 0 := by
      funext l
      fin_cases l <;> simp [actLin, act, Fin.sum_univ_three, w0]
    rw [h'] at h
    have hz : T (0 : Fin 3 → K) 2 = 0 := by simp only [Fin.isValue, map_zero, Pi.zero_apply]
    rw [hz] at h
    have h2 : actLin (2 : Fin 4) (T w0) 2 = T w0 1 := by
      simp [actLin, act, Fin.sum_univ_three]
    rw [h2] at h
    exact h.symm
  -- `T w₀ = c₀ w₀ + c₂ w₂`.
  have hw0 : T w0 = c0 • (Pi.single 0 (1 : K) : Fin 3 → K) +
      c2 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
    funext l
    fin_cases l
    · simp [c0]
    · simp [h01]
    · simp [c2]
  -- `T w₁ = x (T w₀) = c₀ w₁`.
  have hw1 : T (Pi.single 1 (1 : K)) = c0 • (Pi.single 1 (1 : K) : Fin 3 → K) := by
    have h := hT 1 w0
    rw [hw0] at h
    have hx0 : actLin (1 : Fin 4) w0 = (Pi.single 1 (1 : K) : Fin 3 → K) := by
      funext l
      fin_cases l <;> simp [actLin, act, Fin.sum_univ_three, w0]
    have hx1 : actLin (1 : Fin 4)
        (c0 • (Pi.single 0 (1 : K) : Fin 3 → K) + c2 • (Pi.single 2 (1 : K) : Fin 3 → K)) =
        c0 • (Pi.single 1 (1 : K) : Fin 3 → K) := by
      funext l
      fin_cases l <;> simp [actLin, act, Fin.sum_univ_three]
      all_goals ring
    rw [hx0, hx1] at h
    exact h
  -- `T w₂ = y (T w₁) = c₀ w₂`.
  have hw2 : T (Pi.single 2 (1 : K)) = c0 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
    have h := hT 2 (Pi.single 1 (1 : K))
    rw [hw1] at h
    have hy1 : actLin (2 : Fin 4) (Pi.single 1 (1 : K)) = (Pi.single 2 (1 : K) : Fin 3 → K) := by
      funext l
      fin_cases l <;> simp [actLin, act, Fin.sum_univ_three]
    have hy2 : actLin (2 : Fin 4) (c0 • (Pi.single 1 (1 : K) : Fin 3 → K)) =
        c0 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
      funext l
      fin_cases l <;> simp [actLin, act, Fin.sum_univ_three]
      all_goals ring
    rw [hy1, hy2] at h
    exact h
  -- Compare on the standard basis.
  let Rop : Module.End K (Fin 3 → K) :=
    c0 • (LinearMap.id : Module.End K (Fin 3 → K)) + c2 • endFamily (K := K) 1
  have hTeq : T = Rop := by
    apply (Pi.basisFun K (Fin 3)).ext
    intro j
    fin_cases j
    · change T ((Pi.basisFun K (Fin 3)) (0 : Fin 3)) =
        Rop ((Pi.basisFun K (Fin 3)) (0 : Fin 3))
      rw [show (Pi.basisFun K (Fin 3)) (0 : Fin 3) = w0 by simp [w0]]
      rw [hw0]
      have hR : Rop w0 = c0 • (Pi.single 0 (1 : K) : Fin 3 → K) +
          c2 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
        funext l
        fin_cases l <;> simp [Rop, endFamily, T0op, w0, Pi.single_apply]
        all_goals ring
      exact hR.symm
    · change T ((Pi.basisFun K (Fin 3)) (1 : Fin 3)) =
        Rop ((Pi.basisFun K (Fin 3)) (1 : Fin 3))
      rw [show (Pi.basisFun K (Fin 3)) (1 : Fin 3) =
        (Pi.single 1 (1 : K) : Fin 3 → K) by simp]
      rw [hw1]
      have hR : Rop (Pi.single 1 (1 : K) : Fin 3 → K) =
          c0 • (Pi.single 1 (1 : K) : Fin 3 → K) := by
        funext l
        fin_cases l <;> simp [Rop, endFamily, T0op, Pi.single_apply]
        all_goals ring
      exact hR.symm
    · change T ((Pi.basisFun K (Fin 3)) (2 : Fin 3)) =
        Rop ((Pi.basisFun K (Fin 3)) (2 : Fin 3))
      rw [show (Pi.basisFun K (Fin 3)) (2 : Fin 3) =
        (Pi.single 2 (1 : K) : Fin 3 → K) by simp]
      rw [hw2]
      have hR : Rop (Pi.single 2 (1 : K) : Fin 3 → K) =
          c0 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
        funext l
        fin_cases l <;> simp [Rop, endFamily, T0op, Pi.single_apply]
        all_goals ring
      exact hR.symm
  rw [hTeq]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨0, rfl⟩
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨1, rfl⟩

lemma span_le_endSpace :
    Submodule.span K (Set.range (endFamily (K := K))) ≤ EndSpace (K := K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  exact endFamily_mem_EndSpace r

/-- `EndSpace` is spanned by `Id` and `T₀`. -/
lemma endSpace_eq_span :
    EndSpace (K := K) = Submodule.span K (Set.range (endFamily (K := K))) :=
  le_antisymm endSpace_le_span span_le_endSpace

/-- `Id` and `T₀` are linearly independent. -/
lemma endFamily_linearIndependent : LinearIndependent K (endFamily (K := K)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0e : (∑ r : Fin 2, g r • endFamily (K := K) r)
      (Pi.single 0 (1 : K) : Fin 3 → K) 0 = 0 := by
    have h := congrArg (fun f : Module.End K (Fin 3 → K) =>
      f (Pi.single 0 (1 : K) : Fin 3 → K) 0) hg
    simpa using h
  have h2e : (∑ r : Fin 2, g r • endFamily (K := K) r)
      (Pi.single 0 (1 : K) : Fin 3 → K) 2 = 0 := by
    have h := congrArg (fun f : Module.End K (Fin 3 → K) =>
      f (Pi.single 0 (1 : K) : Fin 3 → K) 2) hg
    simpa using h
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0e h2e
  simp only [endFamily, LinearMap.id_apply, T0op, Pi.single_apply] at h0e h2e
  simp at h0e h2e
  intro r
  fin_cases r
  · exact h0e
  · exact h2e

/-- `dim_K End_{A_NC}(V) = 2`. -/
lemma finrank_EndSpace : Module.finrank K (EndSpace (K := K)) = 2 := by
  rw [endSpace_eq_span]
  have h := finrank_span_eq_card (endFamily_linearIndependent (K := K))
  simpa using h

/-- Proposition `prop:end-criterion-fails`: `dim V = 3 > 2 = dim End_A(V)`, yet
`V` is not zero action determined and has defect `2`. -/
theorem prop_end_criterion_fails :
    Module.finrank K (Fin 3 → K) = 3 ∧
    Module.finrank K (EndSpace (K := K)) = 2 ∧
    Module.finrank K (mod K).KsubCoord = 9 ∧
    Module.finrank K (mod K).ZsubCoord = 7 ∧
    (mod K).defect = 2 ∧
    ¬ (mod K).IsZad ∧
    Module.finrank K (Fin 3 → K) > Module.finrank K (EndSpace (K := K)) := by
  have hdimV : Module.finrank K (Fin 3 → K) = 3 := by simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨hdimV, finrank_EndSpace, finrank_Ksub, finrank_Zsub, defect_eq, not_isZad, ?_⟩
  rw [finrank_EndSpace, hdimV]
  exact Nat.lt_succ_self 2

end NC4
end ZadConcrete
end Zpd
