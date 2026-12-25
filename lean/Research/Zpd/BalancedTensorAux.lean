import Research.Zpd.BalancedTensorAbstract

/-!
# The `A ⊗ I = 0` lemma

For a solution ring `R` of the balanced tensor identity, with torsion ideal
`T(R)`, commutator ideal `I(R)` and `A = R/T(R)`, we prove `A ⊗ I(R) = 0`.
This is the auxiliary statement in P45 §2.2 used for the abstract tensor
criterion.
-/

open scoped TensorProduct

namespace Zpd.BalancedTensorRing

universe u

section AuxA

variable {R : Type u} [NonUnitalRing R]

/-- The torsion ideal `T(R)` viewed as a `ℤ`-submodule. -/
noncomputable def torsionSubmodule (R : Type u) [AddCommGroup R] : Submodule ℤ R :=
  (AddCommGroup.torsion R).toIntSubmodule

@[simp] lemma mem_torsionSubmodule {x : R} :
    x ∈ torsionSubmodule R ↔ x ∈ AddCommGroup.torsion R := Iff.rfl

/-- The commutator ideal `I(R)` viewed as a `ℤ`-submodule. -/
noncomputable def commutatorSubmodule (R : Type u) [NonUnitalRing R] : Submodule ℤ R where
  carrier := (commutatorIdeal R : Set R)
  zero_mem' := (commutatorIdeal R).zero_mem
  add_mem' := fun hx hy => (commutatorIdeal R).add_mem hx hy
  smul_mem' := fun c x hx => (commutatorIdeal R).zsmul_mem c hx

@[simp] lemma mem_commutatorSubmodule {x : R} :
    x ∈ commutatorSubmodule R ↔ x ∈ commutatorIdeal R := Iff.rfl

/-- Every product is central in the ring (ring version). -/
lemma mul_comm_of_balanced (hbal : BalancedTensorIdentity R) (a b x : R) :
    (a * b) * x = x * (a * b) := by
  let φ : R →+ R →+ R :=
    { toFun := fun r =>
        { toFun := fun s => s * r
          map_zero' := zero_mul r
          map_add' := fun s t => add_mul s t r }
      map_zero' := by
        ext s
        exact mul_zero s
      map_add' := fun r₁ r₂ => by
        ext s
        exact mul_add s r₁ r₂ }
  have h := bilinear_consequence hbal φ b x a
  have h' : a * (b * x) = (x * a) * b := h
  calc
    (a * b) * x = a * (b * x) := mul_assoc a b x
    _ = (x * a) * b := h'
    _ = x * (a * b) := mul_assoc x a b

/-- Elements of `R²` are central in the ring. -/
lemma prodAddSubgroup_central (hbal : BalancedTensorIdentity R)
    {u : R} (hu : u ∈ prodAddSubgroup R) (x : R) : u * x = x * u := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => y * x = x * y) ?_ ?_ ?_ ?_ hu
  · rintro y ⟨⟨a, b⟩, rfl⟩
    exact mul_comm_of_balanced hbal a b x
  · rw [zero_mul, mul_zero]
  · intro y z hy hz ihy ihz
    rw [add_mul, mul_add, ihy, ihz]
  · intro y hy ihy
    rw [neg_mul, mul_neg, ihy]

/-- Elements of the commutator ideal are central in the ring. -/
lemma commutatorIdeal_central (hbal : BalancedTensorIdentity R)
    {x : R} (hx : x ∈ commutatorIdeal R) (y : R) : x * y = y * x :=
  prodAddSubgroup_central hbal (mem_prodAddSubgroup_of_mem_commutatorIdeal hx) y

/-- The quotient `A = R/T(R)` is additively torsion-free.  This is the quotient
of `R` by its (additive) torsion subgroup, whose quotient is torsion-free in
Mathlib (`QuotientGroup.instHasUniqueRoots`); the `Submodule` wrapper is
definitionally the same group.  -/
lemma quotient_torsion_isAddTorsionFree (R : Type u) [AddCommGroup R] :
    IsAddTorsionFree (R ⧸ torsionSubmodule R) := by
  change IsAddTorsionFree (R ⧸ AddCommGroup.torsion R)
  infer_instance

/-- `A = R/T(R)` is flat over `ℤ`.  It suffices to know it is torsion-free,
which holds by the previous lemma, and `ℤ` is a Dedekind domain. -/
lemma flat_torsionQuotient (R : Type u) [AddCommGroup R] :
    Module.Flat ℤ (R ⧸ torsionSubmodule R) := by
  change Module.Flat ℤ (R ⧸ AddCommGroup.torsion R)
  infer_instance

/-- The commutator-ideal case of `A ⊗ I = 0`: for all `a b c`,
`q(a) ⊗ (bc - cb) = 0` in `A ⊗ I(R)`. -/
lemma A_tensor_commutator_zero (hbal : BalancedTensorIdentity R) (a b c : R) :
    (Submodule.mkQ (torsionSubmodule R) a) ⊗ₜ[ℤ]
      (⟨b * c - c * b, by
        rw [mem_commutatorSubmodule]
        exact commutator_sub_mem_commutatorIdeal b c⟩ : commutatorSubmodule R) = 0 := by
  let A := R ⧸ torsionSubmodule R
  let I := commutatorSubmodule R
  let q := Submodule.mkQ (torsionSubmodule R)
  let d : I :=
    ⟨b * c - c * b, by
      rw [mem_commutatorSubmodule]
      exact commutator_sub_mem_commutatorIdeal b c⟩
  haveI : Module.Flat ℤ A := flat_torsionQuotient R
  have hinj : Function.Injective (LinearMap.lTensor A I.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype (Subtype.val_injective)
  apply hinj
  rw [LinearMap.lTensor_tmul]
  change q a ⊗ₜ[ℤ] (b * c - c * b) = 0
  have h1 : q (a * b) ⊗ₜ[ℤ] c = q a ⊗ₜ[ℤ] (b * c) := by
    have h := congrArg (LinearMap.rTensor R q) (hbal a b c)
    simpa only [LinearMap.rTensor_tmul, LinearMap.id_apply] using h
  have hopp : (b * a) ⊗ₜ[ℤ] c = a ⊗ₜ[ℤ] (c * b) := by
    calc
      (b * a) ⊗ₜ[ℤ] c = b ⊗ₜ[ℤ] (a * c) := hbal b a c
      _ = (a * c) ⊗ₜ[ℤ] b :=
        (lem_tensor_central hbal (mul_mem_prodAddSubgroup a c) b).symm
      _ = a ⊗ₜ[ℤ] (c * b) := hbal a c b
  have h2 : q (b * a) ⊗ₜ[ℤ] c = q a ⊗ₜ[ℤ] (c * b) := by
    have h := congrArg (LinearMap.rTensor R q) hopp
    simpa only [LinearMap.rTensor_tmul, LinearMap.id_apply] using h
  have hqab : q (a * b) = q (b * a) := by
    have hmem : a * b - b * a ∈ torsionSubmodule R := by
      rw [mem_torsionSubmodule]
      exact (AddCommGroup.mem_torsion _).mpr
        ((mem_torsionIdeal _).mp
          (commutatorSubgroup_subset hbal (commutator_sub_mem a b)).1)
    have hzero : q (a * b - b * a) = 0 :=
      (Submodule.Quotient.mk_eq_zero (torsionSubmodule R)).mpr hmem
    have hsub : q (a * b) - q (b * a) = 0 := by
      simpa only [map_sub] using hzero
    exact sub_eq_zero.mp hsub
  have hbc : q a ⊗ₜ[ℤ] (b * c) = q a ⊗ₜ[ℤ] (c * b) := by
    rw [← h1, hqab, h2]
  rw [TensorProduct.tmul_sub, hbc, sub_self]

/-- `A ⊗ I = 0`: every pure tensor of `A = R/T(R)` with an element of the
commutator ideal vanishes. -/
theorem A_tensor_I_zero (hbal : BalancedTensorIdentity R) :
    ∀ (a : R) (i : commutatorSubmodule R),
      (Submodule.mkQ (torsionSubmodule R) a) ⊗ₜ[ℤ] i = 0 := by
  intro a i
  let q := Submodule.mkQ (torsionSubmodule R)
  have hspan : ∀ (x : R) (hx : x ∈ commutatorIdeal R),
      (∀ a : R, q a ⊗ₜ[ℤ]
        (⟨x, (mem_commutatorSubmodule.mpr hx)⟩ : commutatorSubmodule R) = 0) := by
    intro x hx
    refine TwoSidedIdeal.span_induction
      (s := Set.range fun p : R × R => p.1 * p.2 - p.2 * p.1)
      (p := fun y hy => ∀ a : R, q a ⊗ₜ[ℤ]
        (⟨y, (mem_commutatorSubmodule.mpr hy)⟩ : commutatorSubmodule R) = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · rintro y ⟨⟨b, c⟩, rfl⟩ a
      exact A_tensor_commutator_zero hbal a b c
    · intro a
      have hz : (⟨(0 : R), (mem_commutatorSubmodule.mpr (commutatorIdeal R).zero_mem)⟩ :
          commutatorSubmodule R) = 0 := Subtype.ext rfl
      rw [hz, TensorProduct.tmul_zero]
    · intro y z hy hz ihy ihz a
      have hsum : (⟨y + z, (mem_commutatorSubmodule.mpr ((commutatorIdeal R).add_mem hy hz))⟩ :
          commutatorSubmodule R) =
          (⟨y, (mem_commutatorSubmodule.mpr hy)⟩ : commutatorSubmodule R) +
          (⟨z, (mem_commutatorSubmodule.mpr hz)⟩ : commutatorSubmodule R) := Subtype.ext rfl
      rw [hsum, TensorProduct.tmul_add, ihy a, ihz a, add_zero]
    · intro y hy ihy a
      have hneg : (⟨-y, (mem_commutatorSubmodule.mpr ((commutatorIdeal R).neg_mem hy))⟩ :
          commutatorSubmodule R) =
          -(⟨y, (mem_commutatorSubmodule.mpr hy)⟩ : commutatorSubmodule R) := Subtype.ext rfl
      rw [hneg, TensorProduct.tmul_neg, ihy a, neg_zero]
    · intro r y hy ihy a
      change y ∈ commutatorIdeal R at hy
      -- move the ring element `r` to the first tensor factor
      have hinj : Function.Injective
          (LinearMap.lTensor (R ⧸ torsionSubmodule R) (commutatorSubmodule R).subtype) := by
        haveI : Module.Flat ℤ (R ⧸ torsionSubmodule R) := flat_torsionQuotient R
        exact Module.Flat.lTensor_preserves_injective_linearMap
          (commutatorSubmodule R).subtype (Subtype.val_injective)
      apply hinj
      rw [LinearMap.lTensor_tmul, map_zero]
      change q a ⊗ₜ[ℤ] (r * y) = 0
      have hxy : q a ⊗ₜ[ℤ] (r * y) = q (a * r) ⊗ₜ[ℤ] y := by
        have h := congrArg (LinearMap.rTensor R q) (hbal a r y)
        simpa only [LinearMap.rTensor_tmul, LinearMap.id_apply] using h.symm
      rw [hxy]
      have hIH := ihy (a * r)
      have hIH' : (LinearMap.lTensor (R ⧸ torsionSubmodule R) (commutatorSubmodule R).subtype)
          (q (a * r) ⊗ₜ[ℤ]
            (⟨y, (mem_commutatorSubmodule.mpr hy)⟩ : commutatorSubmodule R)) = 0 := by
        rw [hIH, map_zero]
      simpa only [LinearMap.lTensor_tmul, Submodule.coe_subtype] using hIH'
    · intro r y hy ihy a
      change y ∈ commutatorIdeal R at hy
      have hcent : y * r = r * y := commutatorIdeal_central hbal hy r
      have hsub1 : (⟨y * r, (mem_commutatorSubmodule.mpr ((commutatorIdeal R).mul_mem_right y r hy))⟩ :
          commutatorSubmodule R) =
          (⟨r * y, (mem_commutatorSubmodule.mpr ((commutatorIdeal R).mul_mem_left r y hy))⟩ :
            commutatorSubmodule R) := by
        apply Subtype.ext
        exact hcent
      have hinj : Function.Injective
          (LinearMap.lTensor (R ⧸ torsionSubmodule R) (commutatorSubmodule R).subtype) := by
        haveI : Module.Flat ℤ (R ⧸ torsionSubmodule R) := flat_torsionQuotient R
        exact Module.Flat.lTensor_preserves_injective_linearMap
          (commutatorSubmodule R).subtype (Subtype.val_injective)
      rw [hsub1]
      apply hinj
      rw [LinearMap.lTensor_tmul, map_zero]
      change q a ⊗ₜ[ℤ] (r * y) = 0
      have hxy : q a ⊗ₜ[ℤ] (r * y) = q (a * r) ⊗ₜ[ℤ] y := by
        have h := congrArg (LinearMap.rTensor R q) (hbal a r y)
        simpa only [LinearMap.rTensor_tmul, LinearMap.id_apply] using h.symm
      rw [hxy]
      have hIH := ihy (a * r)
      have hIH' : (LinearMap.lTensor (R ⧸ torsionSubmodule R) (commutatorSubmodule R).subtype)
          (q (a * r) ⊗ₜ[ℤ]
            (⟨y, (mem_commutatorSubmodule.mpr hy)⟩ : commutatorSubmodule R)) = 0 := by
        rw [hIH, map_zero]
      simpa only [LinearMap.lTensor_tmul, Submodule.coe_subtype] using hIH'
  have hi : (i : R) ∈ commutatorIdeal R := mem_commutatorSubmodule.mp i.property
  have hres := hspan (i : R) hi a
  have heq : (⟨(i : R), (mem_commutatorSubmodule.mpr hi)⟩ : commutatorSubmodule R) = i :=
    Subtype.ext rfl
  rw [heq] at hres
  exact hres

/-- Theorem `thm:tensor-commutator-vanishing`: for a solution ring `R` and all
`a : R`, `i ∈ I(R)`, the tensor `a ⊗ i` vanishes in `R ⊗_ℤ R`. -/
theorem thm_tensor_commutator_vanishing (hbal : BalancedTensorIdentity R) :
    ∀ (a : R) (i : commutatorSubmodule R),
      a ⊗ₜ[ℤ] (i : R) = 0 := by
  intro a i
  let T := torsionSubmodule R
  let I := commutatorSubmodule R
  let q := Submodule.mkQ T
  haveI : Module.Flat ℤ (R ⧸ T) := flat_torsionQuotient R
  -- `A ⊗ I` is a subsingleton
  have hAI_sub : Subsingleton ((R ⧸ T) ⊗[ℤ] I) := by
    refine ⟨fun z w => ?_⟩
    have hz : z = 0 := by
      refine TensorProduct.inductionOn z ?_ ?_
      · intro x j
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
        exact A_tensor_I_zero hbal a' j
      · intro z₁ z₂ h₁ h₂
        rw [h₁, h₂, add_zero]
    have hw : w = 0 := by
      refine TensorProduct.inductionOn w ?_ ?_
      · intro x j
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
        exact A_tensor_I_zero hbal a' j
      · intro z₁ z₂ h₁ h₂
        rw [h₁, h₂, add_zero]
    rw [hz, hw]
  -- right exactness identifies `R ⊗ I` with the image of `T ⊗ I`
  have hker : LinearMap.ker (LinearMap.rTensor I (Submodule.mkQ T)) =
      LinearMap.range (LinearMap.rTensor I T.subtype) := by
    simpa only using (rTensor_mkQ I T)
  let z0 : R ⊗[ℤ] I := a ⊗ₜ[ℤ] i
  have hz0zero : LinearMap.rTensor I (Submodule.mkQ T) z0 = 0 :=
    Subsingleton.elim _ _
  have hz0mem : z0 ∈ LinearMap.ker (LinearMap.rTensor I (Submodule.mkQ T)) := hz0zero
  rw [hker] at hz0mem
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hz0mem
  -- the image of `T ⊗ I` in `R ⊗ R` is zero
  have hzero_map : TensorProduct.map T.subtype I.subtype y = 0 := by
    refine TensorProduct.inductionOn y ?_ ?_
    · intro t j
      rw [TensorProduct.map_tmul]
      have htI : (t : R) ∈ torsionIdeal R :=
        (mem_torsionIdeal _).mpr (mem_torsionSubmodule.mp t.2)
      have hjI : (j : R) ∈ commutatorIdeal R := mem_commutatorSubmodule.mp j.2
      exact (lem_torsion_commutator_image hbal htI hjI).1
    · intro y₁ y₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  -- compatibility of the two maps on a pure tensor
  have hcomp : ∀ y : T ⊗[ℤ] I,
      LinearMap.lTensor R I.subtype (LinearMap.rTensor I T.subtype y) =
        TensorProduct.map T.subtype I.subtype y := by
    intro y
    refine TensorProduct.inductionOn y ?_ ?_
    · intro t j
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    · intro y₁ y₂ h₁ h₂
      rw [map_add, map_add, map_add, h₁, h₂]
  calc
    a ⊗ₜ[ℤ] (i : R) = LinearMap.lTensor R I.subtype z0 := by
      rw [LinearMap.lTensor_tmul]
      rfl
    _ = LinearMap.lTensor R I.subtype
          (LinearMap.rTensor I T.subtype y) := by rw [hy]
    _ = TensorProduct.map T.subtype I.subtype y := hcomp y
    _ = 0 := hzero_map

/-- The commutator defect `a ⊗ (bc - cb)` vanishes for every solution ring. -/
theorem tensor_commutator_defect_zero (hbal : BalancedTensorIdentity R)
    (a b c : R) : a ⊗ₜ[ℤ] (b * c - c * b) = 0 := by
  have hmem : b * c - c * b ∈ commutatorIdeal R :=
    commutator_sub_mem_commutatorIdeal b c
  let i : commutatorSubmodule R := ⟨b * c - c * b, mem_commutatorSubmodule.mpr hmem⟩
  have h := thm_tensor_commutator_vanishing hbal a i
  simpa only [i] using h

/-- In a torsion-free solution, every element of the commutator ideal is zero:
the commutator ideal is trivial. -/
lemma commutatorSubmodule_val_eq_zero_of_torsionFree [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) (i : commutatorSubmodule R) : (i : R) = 0 := by
  have hcomm : ∀ a b : R, a * b = b * a :=
    thm_torsion_free_isAddTorsionFree hbal
  have hmem : (i : R) ∈ commutatorIdeal R := mem_commutatorSubmodule.mp i.property
  change (i : R) ∈ TwoSidedIdeal.span (commutatorSet R) at hmem
  refine TwoSidedIdeal.span_induction (p := fun y _ => y = 0) ?_ ?_ ?_ ?_ ?_ ?_ hmem
  · rintro y ⟨⟨a, b⟩, rfl⟩
    change a * b - b * a = 0
    rw [hcomm a b, sub_self]
  · rfl
  · intro y z hy hz ihy ihz
    rw [ihy, ihz, add_zero]
  · intro y hy ihy
    rw [ihy, neg_zero]
  · intro a y hy ihy
    rw [ihy, mul_zero]
  · intro b y hy ihy
    rw [ihy, zero_mul]

/-- Corollary `cor:torsion-free-abstract`: a torsion-free solution ring has
zero commutator ideal, and every element of its commutator ideal is
tensor-null on both sides. -/
theorem cor_torsion_free_abstract [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) :
    commutatorIdeal R = ⊥ ∧
      (∀ (a : R) (i : commutatorSubmodule R), a ⊗ₜ[ℤ] (i : R) = 0) ∧
      (∀ (a : R) (i : commutatorSubmodule R), (i : R) ⊗ₜ[ℤ] a = 0) := by
  have hzero : ∀ i : commutatorSubmodule R, (i : R) = 0 :=
    commutatorSubmodule_val_eq_zero_of_torsionFree hbal
  have hle : commutatorIdeal R ≤ (⊥ : TwoSidedIdeal R) := by
    rw [commutatorIdeal, TwoSidedIdeal.span_le]
    intro x hx
    rcases hx with ⟨⟨a, b⟩, rfl⟩
    change a * b - b * a ∈ (⊥ : TwoSidedIdeal R)
    have hcomm : a * b = b * a := thm_torsion_free_isAddTorsionFree hbal a b
    rw [hcomm, sub_self]
    exact (⊥ : TwoSidedIdeal R).zero_mem
  have hbot : commutatorIdeal R = ⊥ := le_antisymm hle bot_le
  refine ⟨hbot, ?_, ?_⟩
  · intro a i
    rw [hzero i, TensorProduct.tmul_zero]
  · intro a i
    rw [hzero i, TensorProduct.zero_tmul]

end AuxA

end Zpd.BalancedTensorRing
