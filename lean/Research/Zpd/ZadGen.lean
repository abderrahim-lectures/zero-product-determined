import Research.Zpd.Foundation

open Research.Zpd

/-!
# Generalized coordinate framework (arbitrary finite index types)

This is the same tensor-kernel/defect calculus as `ZadConcrete.lean`, but with
arbitrary finite basis index types `ι` (algebra) and `κ` (module) instead of
`Fin d` and `Fin n`.  It is used for examples whose natural indexed bases are
products or sums, such as `M₂(B)` and `S ⊕ N₂`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace ZadConcrete
namespace Gen

variable {K : Type*} [Field K]

/-- An action table on finite basis types `ι` (algebra) and `κ` (module). -/
structure ModTable (K : Type*) [Field K] (ι κ : Type*) where
  act : ι → κ → κ → K

namespace ModTable

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (M : ModTable K ι κ)

/-- The action `a · v` of an algebra coordinate vector `a` on a module vector `v`. -/
noncomputable def actVec (a : ι → K) (v : κ → K) : κ → K :=
  fun l => ∑ i : ι, ∑ j : κ, a i * v j * M.act i j l

@[simp] lemma actVec_apply (a : ι → K) (v : κ → K) (l : κ) :
    M.actVec a v l = ∑ i : ι, ∑ j : κ, a i * v j * M.act i j l := rfl

lemma actVec_add_left (a b : ι → K) (v : κ → K) :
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

lemma actVec_smul_left (c : K) (a : ι → K) (v : κ → K) :
    M.actVec (c • a) v = c • M.actVec a v := by
  funext l
  simp only [actVec_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma actVec_add_right (a : ι → K) (v w : κ → K) :
    M.actVec a (v + w) = M.actVec a v + M.actVec a w := by
  funext l
  simp only [actVec_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma actVec_smul_right (a : ι → K) (c : K) (v : κ → K) :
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

/-- The bilinear action map. -/
noncomputable def actBilin : (ι → K) →ₗ[K] (κ → K) →ₗ[K] (κ → K) where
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

/-- The multiplication map `μ : A ⊗ V → V`. -/
noncomputable def muActual : (ι → K) ⊗[K] (κ → K) →ₗ[K] (κ → K) :=
  TensorProduct.lift M.actBilin

@[simp] lemma muActual_tmul (a : ι → K) (v : κ → K) :
    M.muActual (a ⊗ₜ[K] v) = M.actVec a v := by
  simp [muActual, actBilin]

/-- `K(A,V) = ker μ`. -/
noncomputable def Ksub : Submodule K ((ι → K) ⊗[K] (κ → K)) :=
  LinearMap.ker M.muActual

/-- `Z(A,V)` spanned by pure zero-action tensors. -/
noncomputable def Zsub : Submodule K ((ι → K) ⊗[K] (κ → K)) :=
  Submodule.span K {X | ∃ a v, M.actVec a v = 0 ∧ X = a ⊗ₜ[K] v}

/-- Zero action determined predicate. -/
noncomputable def IsZad : Prop := M.Ksub = M.Zsub

/-- Defect `dim K - dim Z`. -/
noncomputable def defect : ℕ :=
  Module.finrank K M.Ksub - Module.finrank K M.Zsub

/-- Zero-action pure tensors lie in `Z(A,V)`. -/
lemma tmul_mem_Zsub {a : ι → K} {v : κ → K} (h : M.actVec a v = 0) :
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

lemma defect_eq_zero_of_isZad (h : M.IsZad) : M.defect = 0 := by
  change Module.finrank K M.Ksub - Module.finrank K M.Zsub = 0
  rw [h]
  exact Nat.sub_self _

/-! ## Coordinate transfer -/

/-- Standard basis identification for arbitrary finite index types. -/
noncomputable def tensorCoordEquiv (K : Type*) [Field K] (ι κ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    (ι → K) ⊗[K] (κ → K) ≃ₗ[K] (ι × κ → K) :=
  (Module.Basis.tensorProduct (Pi.basisFun K ι) (Pi.basisFun K κ)).equivFun

/-- Coordinate vector of a pure tensor. -/
def pureTensor {K : Type*} [Field K] {ι κ : Type*} (a : ι → K) (v : κ → K) :
    ι × κ → K :=
  fun p => a p.1 * v p.2

@[simp] lemma tensorCoordEquiv_tmul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : ι → K) (v : κ → K) :
    tensorCoordEquiv K ι κ (a ⊗ₜ[K] v) = pureTensor a v := by
  funext p
  change ((Module.Basis.tensorProduct (Pi.basisFun K ι) (Pi.basisFun K κ)).repr
      (a ⊗ₜ[K] v)) p = a p.1 * v p.2
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_repr, smul_eq_mul]
  ring

/-- The multiplication map in coordinates. -/
noncomputable def muCoord : (ι × κ → K) →ₗ[K] (κ → K) where
  toFun T l := ∑ p : ι × κ, T p * M.act p.1 p.2 l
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

@[simp] lemma muCoord_pureTensor (a : ι → K) (v : κ → K) :
    muCoord M (pureTensor a v) = M.actVec a v := by
  funext l
  simp only [muCoord, LinearMap.coe_mk, AddHom.coe_mk, pureTensor, actVec_apply]
  rw [Fintype.sum_prod_type]

/-- `K(A,V)` in coordinates. -/
noncomputable def KsubCoord : Submodule K (ι × κ → K) :=
  LinearMap.ker M.muCoord

/-- `Z(A,V)` in coordinates. -/
noncomputable def ZsubCoord : Submodule K (ι × κ → K) :=
  Submodule.span K {T | ∃ a v, M.actVec a v = 0 ∧ T = pureTensor a v}

lemma map_Ksub_eq :
    M.Ksub.map (tensorCoordEquiv K ι κ : (ι → K) ⊗[K] (κ → K) →ₗ[K] (ι × κ → K)) =
      M.KsubCoord := by
  ext T
  constructor
  · rintro ⟨X, hX, rfl⟩
    have h : ∀ X : (ι → K) ⊗[K] (κ → K),
        M.muActual X = muCoord M (tensorCoordEquiv K ι κ X) := by
      intro X
      induction X using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => simp [hx, hy]
    have hX' : M.muActual X = 0 := hX
    change muCoord M (tensorCoordEquiv K ι κ X) = 0
    rw [← h, hX']
  · intro hT
    have h : ∀ X : (ι → K) ⊗[K] (κ → K),
        M.muActual X = muCoord M (tensorCoordEquiv K ι κ X) := by
      intro X
      induction X using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => simp [hx, hy]
    refine ⟨(tensorCoordEquiv K ι κ).symm T, ?_, by simp⟩
    change M.muActual ((tensorCoordEquiv K ι κ).symm T) = 0
    rw [h, LinearEquiv.apply_symm_apply]
    exact hT

lemma map_Zsub_eq :
    M.Zsub.map (tensorCoordEquiv K ι κ : (ι → K) ⊗[K] (κ → K) →ₗ[K] (ι × κ → K)) =
      M.ZsubCoord := by
  have hset : (tensorCoordEquiv K ι κ) '' {X | ∃ a v, M.actVec a v = 0 ∧ X = a ⊗ₜ[K] v}
      = {T | ∃ a v, M.actVec a v = 0 ∧ T = pureTensor a v} := by
    ext T
    constructor
    · rintro ⟨X, ⟨a, v, h0, rfl⟩, rfl⟩
      exact ⟨a, v, h0, by simp⟩
    · rintro ⟨a, v, h0, rfl⟩
      exact ⟨a ⊗ₜ[K] v, ⟨a, v, h0, rfl⟩, by simp⟩
  rw [Zsub, ZsubCoord, ← hset]
  exact Submodule.map_span _ _

lemma finrank_Ksub_eq : Module.finrank K M.Ksub = Module.finrank K M.KsubCoord := by
  rw [← M.map_Ksub_eq]
  exact (LinearEquiv.finrank_map_eq (tensorCoordEquiv K ι κ) M.Ksub).symm

lemma finrank_Zsub_eq : Module.finrank K M.Zsub = Module.finrank K M.ZsubCoord := by
  rw [← M.map_Zsub_eq]
  exact (LinearEquiv.finrank_map_eq (tensorCoordEquiv K ι κ) M.Zsub).symm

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

/-! ## Dimensions -/

lemma finrank_tensorCoord (K : Type*) [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    Module.finrank K (ι × κ → K) = Fintype.card ι * Fintype.card κ := by
  rw [Module.finrank_pi]
  simp [Fintype.card_prod, mul_comm]

/-- Rank–nullity formula `dim K(A,V) = |ι| |κ| - rank μ`. -/
lemma finrank_KsubCoord_of_finrank_range (r : ℕ)
    (hr : Module.finrank K (LinearMap.range M.muCoord) = r) :
    Module.finrank K M.KsubCoord = Fintype.card ι * Fintype.card κ - r := by
  have hrank := LinearMap.finrank_range_add_finrank_ker M.muCoord
  have hdim : Module.finrank K (ι × κ → K) = Fintype.card ι * Fintype.card κ :=
    finrank_tensorCoord K
  rw [hr, hdim] at hrank
  change Module.finrank K (LinearMap.ker M.muCoord) = Fintype.card ι * Fintype.card κ - r
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hrank)

/-- If a basis vector acts as the identity, `dim K = |ι| |κ| - |κ|`. -/
lemma finrank_KsubCoord_of_unit (u : ι)
    (hun : ∀ j l : κ, M.act u j l = if j = l then (1 : K) else 0) :
    Module.finrank K M.KsubCoord = Fintype.card ι * Fintype.card κ - Fintype.card κ := by
  have hrange : LinearMap.range M.muCoord = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨pureTensor (Pi.single u 1) v, ?_⟩
    rw [muCoord_pureTensor]
    funext l
    simp only [actVec_apply, Pi.single_apply]
    have hinner : ∀ i : ι,
        ∑ j : κ, (if i = u then (1 : K) else 0) * v j * M.act i j l =
          if i = u then ∑ j : κ, v j * M.act u j l else 0 := by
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
  have hdim : Module.finrank K (ι × κ → K) = Fintype.card ι * Fintype.card κ :=
    finrank_tensorCoord K
  have hcod : Module.finrank K (κ → K) = Fintype.card κ := Module.finrank_pi K
  rw [hrange, finrank_top, hcod, hdim] at hrank
  change Module.finrank K (LinearMap.ker M.muCoord) =
    Fintype.card ι * Fintype.card κ - Fintype.card κ
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hrank)

lemma actVec_single_single (i : ι) (j : κ) (l : κ) :
    M.actVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) l = M.act i j l := by
  simp only [actVec_apply, Pi.single_apply]
  have hinner : ∀ i' : ι,
      ∑ j' : κ, (if i' = i then (1 : K) else 0) *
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

lemma range_muCoord_eq_span :
    LinearMap.range M.muCoord =
      Submodule.span K (Set.range fun p : ι × κ =>
        M.actVec (Pi.single p.1 1) (Pi.single p.2 1)) := by
  have hbasis : ∀ p : ι × κ,
      M.muCoord (Pi.single p (1 : K)) =
        M.actVec (Pi.single p.1 1) (Pi.single p.2 1) := by
    intro p
    have hpt : (Pi.single p (1 : K) : ι × κ → K) =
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
    have hT : T = ∑ p : ι × κ, T p • (Pi.single p (1 : K) : ι × κ → K) := by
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

/-! ## Coordinate subspaces -/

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

lemma finrank_coordZeroSubmodule (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (S : Finset ι) :
    Module.finrank K (coordZeroSubmodule K ι S) = S.card := by
  rw [LinearEquiv.finrank_eq (coordZeroEquiv K ι S)]
  rw [Module.finrank_pi]
  simp only [Fintype.card_coe]

lemma ZsubCoord_le_coordZeroSubmodule (S : Finset (ι × κ))
    (h : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    M.ZsubCoord ≤ coordZeroSubmodule K (ι × κ) S := by
  apply Submodule.span_le.mpr
  rintro T ⟨a, v, h0, rfl⟩
  exact (mem_coordZeroSubmodule K).mpr (h a v h0)

lemma tmul_mem_ZsubCoord {a : ι → K} {v : κ → K} (h : M.actVec a v = 0) :
    pureTensor a v ∈ M.ZsubCoord := by
  apply Submodule.subset_span
  exact ⟨a, v, h, rfl⟩

lemma coordZeroSubmodule_le_ZsubCoord (S : Finset (ι × κ))
    (h : ∀ p ∈ S, M.act p.1 p.2 = 0) :
    coordZeroSubmodule K (ι × κ) S ≤ M.ZsubCoord := by
  intro T hT
  have hTsum : T = ∑ p ∈ S, T p • (Pi.single p (1 : K) : ι × κ → K) := by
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
  have hpt : (Pi.single p (1 : K) : ι × κ → K) =
      pureTensor (Pi.single p.1 (1 : K)) (Pi.single p.2 (1 : K)) := by
    funext q
    rcases q with ⟨q1, q2⟩
    simp only [Pi.single_apply, pureTensor, Prod.ext_iff]
    by_cases h1 : q1 = p.1 <;> by_cases h2 : q2 = p.2 <;> simp [h1, h2]
  rw [hpt]
  apply M.tmul_mem_ZsubCoord
  funext l
  simp only [actVec_apply, Pi.single_apply]
  have hinner : ∀ i : ι,
      ∑ j : κ, (if i = p.1 then (1 : K) else 0) *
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

lemma finrank_ZsubCoord_of_coordZero (S : Finset (ι × κ))
    (hzero : ∀ p ∈ S, M.act p.1 p.2 = 0)
    (hspan : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    Module.finrank K M.ZsubCoord = S.card := by
  have heq : M.ZsubCoord = coordZeroSubmodule K (ι × κ) S :=
    le_antisymm (M.ZsubCoord_le_coordZeroSubmodule S hspan)
      (M.coordZeroSubmodule_le_ZsubCoord S hzero)
  rw [heq, finrank_coordZeroSubmodule]

lemma finrank_Zsub_of_coordZero (S : Finset (ι × κ))
    (hzero : ∀ p ∈ S, M.act p.1 p.2 = 0)
    (hspan : ∀ a v, M.actVec a v = 0 → ∀ p, p ∉ S → a p.1 * v p.2 = 0) :
    Module.finrank K M.Zsub = S.card := by
  rw [M.finrank_Zsub_eq]
  exact M.finrank_ZsubCoord_of_coordZero S hzero hspan

lemma ZsubCoord_le_KsubCoord : M.ZsubCoord ≤ M.KsubCoord := by
  apply Submodule.span_le.mpr
  rintro T ⟨a, v, h0, rfl⟩
  change M.muCoord (pureTensor a v) = 0
  rw [muCoord_pureTensor]
  exact h0

end ModTable

end Gen
end ZadConcrete
end Zpd
