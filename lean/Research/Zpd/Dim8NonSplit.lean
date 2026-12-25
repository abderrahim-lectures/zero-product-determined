import Research.Zpd.Foundation

/-!
# Eight-dimensional zero product determined algebras with non-split semisimple quotient

This file formalizes definitions and statements from
`papers/zpd-dim8-nonsplit.tex`.
-/

open scoped TensorProduct
open Zpd

set_option linter.unusedSectionVars false

namespace ZpdPaper

universe u v w

noncomputable section

/-! ## Paper-specific definitions -/

/-- `W_0(A)`: the linear span of two-sided zero-product tensors `x ⊗ y`
with `x * y = y * x = 0`. -/
def W0 (F A : Type*) [Field F] [Ring A] [Algebra F A] : Submodule F (A ⊗[F] A) :=
  Z2TwoSided (K := F) (A := A)

/-- `T_A : A ⊗_F A → A ⊕ A`, `x ⊗ y ↦ (xy, yx)`. -/
def TA (F A : Type*) [Field F] [Ring A] [Algebra F A] : A ⊗[F] A →ₗ[F] A × A :=
  twoSidedMulMap (K := F) (A := A)

@[simp]
lemma TA_tmul {F A : Type*} [Field F] [Ring A] [Algebra F A] (x y : A) :
    TA F A (x ⊗ₜ[F] y) = (x * y, y * x) := by
  simp [TA]

/-- The defect `δ(A) = dim ker T_A - dim W_0(A)`. -/
def delta (F A : Type*) [Field F] [Ring A] [Algebra F A] : ℕ :=
  Module.finrank F (LinearMap.ker (TA F A)) - Module.finrank F (W0 F A)

/-- The commutator subspace `[A,A]`, the span of `xy - yx`. -/
def commutatorSubspace (F A : Type*) [Field F] [Ring A] [Algebra F A] : Submodule F A :=
  Submodule.span F {z : A | ∃ x y : A, z = x * y - y * x}

/-- The algebra `D_8 = M_2(F[ε]/(ε²))`. -/
abbrev D8 (F : Type*) [Field F] : Type _ := Matrix (Fin 2) (Fin 2) (DualNumber F)

/-- The algebra `Q_D = M_2(D)` for a quadratic extension `D/F`. -/
abbrev QD (F D : Type*) [Field F] [Field D] [Algebra F D] : Type _ :=
  Matrix (Fin 2) (Fin 2) D

/-- A quadratic field extension is purely inseparable. -/
def IsPurelyInseparableQuadratic (F D : Type*) [Field F] [Field D] [Algebra F D] : Prop :=
  Module.finrank F D = 2 ∧ IsPurelyInseparable F D

/-- A quadratic field extension is separable. -/
def IsSeparableQuadratic (F D : Type*) [Field F] [Field D] [Algebra F D] : Prop :=
  Module.finrank F D = 2 ∧ Algebra.IsSeparable F D

/-- `F` is not equal to its subfield/set of squares. -/
def NotSquareClosed (F : Type*) [Field F] : Prop :=
  ∃ c : F, ∀ a : F, a ^ 2 ≠ c

/-- A finite-dimensional algebra is semisimple if it is semisimple as a ring
(equivalently, its Jacobson radical vanishes). -/
def IsSemisimpleAlgebra (F A : Type*) [Field F] [Ring A] [Algebra F A] : Prop :=
  IsSemisimpleRing A

/-- The center of a finite-dimensional division `F`-algebra is a field
(its commutative `CommRing` structure comes from `Subalgebra.center`; every
nonzero central element is invertible).  This instance lets us state
separability of the center as `Algebra.IsSeparable F (Subalgebra.center F D)`. -/
noncomputable instance centerField (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] :
    Field (Subalgebra.center F D) :=
  Field.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hxval : (x : D) ≠ 0 := fun h => hx (Subtype.ext h)
      refine ⟨{
        val := x
        inv := ⟨(x : D)⁻¹, Set.inv_mem_center x.2⟩
        val_inv := Subtype.ext (mul_inv_cancel₀ hxval)
        inv_val := Subtype.ext (inv_mul_cancel₀ hxval) }, rfl⟩

/-- The paper's notion of a separable finite-dimensional algebra:
a finite direct product of matrix algebras over division algebras whose centers
are finite separable field extensions of `F`.  The center of each coefficient
division algebra is its `F`-subalgebra center `Subalgebra.center F (D i)`. -/
def IsSeparableAlgebra (F : Type u) (A : Type v) [Field F] [Ring A] [Algebra F A] : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (n : ι → ℕ) (D : ι → Type v)
    (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i))
    (_ : ∀ i, Module.Finite F (D i))
    (_ : ∀ i, Algebra.IsSeparable F (Subalgebra.center F (D i)))
    (_ : ∀ i, NeZero (n i)),
    Nonempty (A ≃ₐ[F] Π i, Matrix (Fin (n i)) (Fin (n i)) (D i))

/-- The split semisimple algebra `S` has a complement `S₀` in `A`, written `A = S₀ ⊕ J`. -/
def IsSemisimpleLift (F A : Type*) [Field F] [Ring A] [Algebra F A]
    (S0 : Subalgebra F A) (J : Ideal A) : Prop :=
  S0.toSubmodule ⊔ (J : Submodule A A).restrictScalars F = ⊤ ∧
    S0.toSubmodule ⊓ (J : Submodule A A).restrictScalars F = ⊥

/-! ## Section 1: recalled zpd results -/

/-- Theorem `thm:idempotent-zpd` (Brešar, Theorem 2.15). -/
theorem thm_idempotent_zpd {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hgen : GeneratedByIdempotents (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := A) :=
  isZPD_of_generatedByIdempotents (K := F) (A := A) hgen

/-- Theorem `thm:quotient-zpd` (Brešar, Corollary 1.15), for unital associative
algebra homomorphic images. -/
theorem thm_quotient_zpd {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (f : A →ₐ[F] B) (hf : Function.Surjective f)
    (hA : IsZPDAlgebra (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := B) := by
  intro φ hφ
  let φA : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ (f x) (f y))
      (by intro x₁ x₂ y; simp [map_add])
      (by intro c x y; simp [map_smul])
      (by intro x y₁ y₂; simp [map_add])
      (by intro c x y; simp [map_smul])
  have hφA : ∀ x y : A, x * y = 0 → φA x y = 0 := by
    intro x y hxy
    change φ (f x) (f y) = 0
    apply hφ
    change f x * f y = 0
    rw [← map_mul, hxy, map_zero]
  obtain ⟨τA, hτA⟩ := hA φA hφA
  have hτ_dep : ∀ x x' : A, f x = f x' → τA x = τA x' := by
    intro x x' hxx
    calc τA x = τA (x * 1) := by rw [mul_one]
      _ = φA x 1 := (hτA x 1).symm
      _ = φ (f x) (f 1) := rfl
      _ = φ (f x') (f 1) := by rw [hxx]
      _ = φA x' 1 := rfl
      _ = τA (x' * 1) := hτA x' 1
      _ = τA x' := by rw [mul_one]
  let g : B →ₗ[F] A :=
    (f.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hf)).choose
  have hg : ∀ b : B, f (g b) = b := by
    have hspec := (f.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hf)).choose_spec
    intro b
    exact congrFun (congrArg DFunLike.coe hspec) b
  have hgτ : ∀ z : A, τA (g (f z)) = τA z := by
    intro z
    exact hτ_dep (g (f z)) z (hg (f z))
  refine ⟨τA.comp g, ?_⟩
  intro b₁ b₂
  obtain ⟨x₁, rfl⟩ := hf b₁
  obtain ⟨x₂, rfl⟩ := hf b₂
  calc φ (f x₁) (f x₂) = φA x₁ x₂ := rfl
    _ = τA (x₁ * x₂) := hτA x₁ x₂
    _ = τA (g (f (x₁ * x₂))) := (hgτ (x₁ * x₂)).symm
    _ = τA (g (f x₁ * f x₂)) := by rw [map_mul]
    _ = (τA.comp g) (f x₁ * f x₂) := rfl

/-! ## Section 1 (continued): direct products -/

/-- Theorem `thm:product-2zpd` (Bajuk--Brešar, Proposition 2.7):
`A₁` and `A₂` are 2-zpd iff their direct product is 2-zpd. -/
theorem thm_product_2zpd {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] :
    (IsTwoSidedZPDAlgebra (K := F) (A := A) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := B)) ↔
    IsTwoSidedZPDAlgebra (K := F) (A := A × B) := by
  constructor
  · rintro ⟨hA, hB⟩
    intro φ hφ
    let φA : A →ₗ[F] A →ₗ[F] F :=
      LinearMap.compl₂ (φ.comp (LinearMap.inl F A B)) (LinearMap.inl F A B)
    let φB : B →ₗ[F] B →ₗ[F] F :=
      LinearMap.compl₂ (φ.comp (LinearMap.inr F A B)) (LinearMap.inr F A B)
    have hφA : ∀ x y : A, x * y = 0 → y * x = 0 → φA x y = 0 := by
      intro x y hxy hyx
      exact hφ (x, 0) (y, 0) (by simp [hxy]) (by simp [hyx])
    have hφB : ∀ x y : B, x * y = 0 → y * x = 0 → φB x y = 0 := by
      intro x y hxy hyx
      exact hφ (0, x) (0, y) (by simp [hxy]) (by simp [hyx])
    obtain ⟨τ1A, τ2A, hτA⟩ := hA φA hφA
    obtain ⟨τ1B, τ2B, hτB⟩ := hB φB hφB
    let τ1 : A × B →ₗ[F] F :=
      τ1A.comp (LinearMap.fst F A B) + τ1B.comp (LinearMap.snd F A B)
    let τ2 : A × B →ₗ[F] F :=
      τ2A.comp (LinearMap.fst F A B) + τ2B.comp (LinearMap.snd F A B)
    refine ⟨τ1, τ2, ?_⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩
    have hmixed1 : φ (a, 0) (0, b') = 0 :=
      hφ (a, 0) (0, b') (by simp) (by simp)
    have hmixed2 : φ (0, b) (a', 0) = 0 :=
      hφ (0, b) (a', 0) (by simp) (by simp)
    have hdecomp : φ (a, b) (a', b') =
        φ (a, 0) (a', 0) + φ (0, b) (0, b') := by
      have h1 : ((a, b) : A × B) = (a, 0) + (0, b) := by ext <;> simp
      have h2 : ((a', b') : A × B) = (a', 0) + (0, b') := by ext <;> simp
      rw [h1, h2]
      simp only [map_add, LinearMap.add_apply]
      rw [hmixed1, hmixed2]
      ring
    have hφA' : φ (a, 0) (a', 0) = φA a a' := rfl
    have hφB' : φ (0, b) (0, b') = φB b b' := rfl
    rw [hdecomp, hφA', hφB']
    calc φA a a' + φB b b' =
        (τ1A (a * a') + τ2A (a' * a)) + (τ1B (b * b') + τ2B (b' * b)) := by
          rw [hτA a a', hτB b b']
      _ = (τ1A (a * a') + τ1B (b * b')) +
            (τ2A (a' * a) + τ2B (b' * b)) := by ring
      _ = τ1 (a * a', b * b') + τ2 (a' * a, b' * b) := rfl
      _ = τ1 ((a, b) * (a', b')) + τ2 ((a', b') * (a, b)) := rfl
  · intro hP
    have hA_of : IsTwoSidedZPDAlgebra (K := F) (A := A) := by
      intro φ hφ
      let φP : A × B →ₗ[F] A × B →ₗ[F] F :=
        LinearMap.compl₂ (φ.comp (LinearMap.fst F A B)) (LinearMap.fst F A B)
      have hφP : ∀ x y : A × B, x * y = 0 → y * x = 0 → φP x y = 0 := by
        intro x y hxy hyx
        exact hφ x.1 y.1 (by simpa using congrArg Prod.fst hxy)
          (by simpa using congrArg Prod.fst hyx)
      obtain ⟨τ1, τ2, hτ⟩ := hP φP hφP
      let τ1A : A →ₗ[F] F := τ1.comp (LinearMap.inl F A B)
      let τ2A : A →ₗ[F] F := τ2.comp (LinearMap.inl F A B)
      refine ⟨τ1A, τ2A, ?_⟩
      intro x y
      have h := hτ (x, 0) (y, 0)
      simpa [τ1A, τ2A, φP] using h
    have hB_of : IsTwoSidedZPDAlgebra (K := F) (A := B) := by
      intro φ hφ
      let φP : A × B →ₗ[F] A × B →ₗ[F] F :=
        LinearMap.compl₂ (φ.comp (LinearMap.snd F A B)) (LinearMap.snd F A B)
      have hφP : ∀ x y : A × B, x * y = 0 → y * x = 0 → φP x y = 0 := by
        intro x y hxy hyx
        exact hφ x.2 y.2 (by simpa using congrArg Prod.snd hxy)
          (by simpa using congrArg Prod.snd hyx)
      obtain ⟨τ1, τ2, hτ⟩ := hP φP hφP
      let τ1B : B →ₗ[F] F := τ1.comp (LinearMap.inr F A B)
      let τ2B : B →ₗ[F] F := τ2.comp (LinearMap.inr F A B)
      refine ⟨τ1B, τ2B, ?_⟩
      intro x y
      have h := hτ (0, x) (0, y)
      simpa [τ1B, τ2B, φP] using h
    exact ⟨hA_of, hB_of⟩

/-! ## Section 1 (continued): Wedderburn--Artin and quotient by the radical -/

/-- Theorem `thm:wedderburn-artin` (Drozd--Kirichenko, Theorem 2.4.3):
every finite-dimensional semisimple algebra is a finite direct product of matrix
algebras over finite-dimensional division algebras, and conversely. -/
theorem thm_wedderburn_artin {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] :
    IsSemisimpleAlgebra F A ↔
      ∃ (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
        (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i))
        (_ : ∀ i, Module.Finite F (D i)) (_ : ∀ i, NeZero (d i)),
        Nonempty (A ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  constructor
  · intro hss
    change IsSemisimpleRing A at hss
    obtain ⟨n, D, d, instD, instAlg, instFin, hd, e⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite (R₀ := F) (R := A)
    exact ⟨n, D, d, instD, instAlg, instFin, hd, e⟩
  · rintro ⟨n, D, d, instD, instAlg, instFin, hd, ⟨e⟩⟩
    haveI : ∀ i, IsSemisimpleRing (D i) := fun i => inferInstance
    haveI : IsSemisimpleRing (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := inferInstance
    exact (e.symm.toRingEquiv).isSemisimpleRing

/-- Lemma `lem:quotient-semisimple`: the quotient of a finite-dimensional
associative algebra by its Jacobson radical is semisimple. -/
theorem lem_quotient_semisimple {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    IsSemisimpleAlgebra F (A ⧸ Ring.jacobson A) := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  change IsSemisimpleRing (A ⧸ Ring.jacobson A)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  exact Ring.jacobson_quotient_jacobson A

/-! ## Section 2: rank identity and the two-sided tensor criterion -/

/-- The difference map `A × A → A`, `(u,v) ↦ u - v`. -/
def pairDiff (F A : Type*) [Field F] [AddCommGroup A] [Module F A] : A × A →ₗ[F] A :=
  LinearMap.fst F A A - LinearMap.snd F A A

@[simp]
lemma pairDiff_apply {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (u v : A) :
    pairDiff F A (u, v) = u - v := by
  simp [pairDiff]

/-- The linear equivalence `A × C ≃ₗ comap (pairDiff) C`, `(v,c) ↦ (v+c,v)`. -/
def comapPairDiffEquiv (F A : Type*) [Field F] [AddCommGroup A] [Module F A]
    (C : Submodule F A) : (A × C) ≃ₗ[F] C.comap (pairDiff F A) where
  toFun p := ⟨(p.1 + p.2.1, p.1), by
    rw [Submodule.mem_comap]
    simp [pairDiff]⟩
  invFun p := (p.1.2, ⟨p.1.1 - p.1.2, by
    have hp := p.2
    rw [Submodule.mem_comap] at hp
    simpa [pairDiff] using hp⟩)
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext
    · change (p + q).1 + ((p + q).2 : C).1 =
        (p.1 + p.2.1) + (q.1 + q.2.1)
      rw [show (p + q).1 = p.1 + q.1 from rfl,
        show ((p + q).2 : C).1 = p.2.1 + q.2.1 from rfl]
      abel
    · rfl
  map_smul' c p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      simp only [RingHom.id_apply, Subtype.coe_mk, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower, smul_add]
    · dsimp only
      simp only [RingHom.id_apply, Subtype.coe_mk, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower]
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [Submodule.coe_mk]
      exact add_sub_cancel_left p.1 p.2.1
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change p.1.2 + (p.1.1 - p.1.2) = p.1.1
      abel
    · rfl

/-- The range of `T_A` is exactly the set of pairs `(u,v)` with `u - v ∈ [A,A]`. -/
theorem range_TA_eq_comap (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    LinearMap.range (TA F A) =
      (commutatorSubspace F A).comap (pairDiff F A) := by
  classical
  apply le_antisymm
  · -- inclusion in the comap
    have hzero : (commutatorSubspace F A).mkQ.comp
        ((pairDiff F A).comp (TA F A)) = 0 := by
      apply TensorProduct.ext'
      intro x y
      change (commutatorSubspace F A).mkQ (pairDiff F A (TA F A (x ⊗ₜ[F] y))) = 0
      rw [TA_tmul]
      simp only [pairDiff_apply]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨x, y, rfl⟩
    rintro p ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    have hz := congrArg (fun f => f z) hzero
    simpa [LinearMap.comp_apply] using hz
  · -- reverse inclusion
    have hcomm_le : commutatorSubspace F A ≤
        (LinearMap.range (TA F A)).comap (LinearMap.inl F A A) := by
      rw [commutatorSubspace, Submodule.span_le]
      rintro z ⟨x, y, rfl⟩
      change (LinearMap.inl F A A (x * y - y * x)) ∈
        (LinearMap.range (TA F A) : Set (A × A))
      refine ⟨(x * y) ⊗ₜ[F] (1 : A) - y ⊗ₜ[F] x, ?_⟩
      rw [map_sub, TA_tmul, TA_tmul]
      simp [mul_assoc]
    intro p hp
    rw [Submodule.mem_comap] at hp
    have hv : (p.2, p.2) ∈ LinearMap.range (TA F A) :=
      ⟨p.2 ⊗ₜ[F] (1 : A), by simp [TA]⟩
    have hc0 : (p.1 - p.2, (0 : A)) ∈ LinearMap.range (TA F A) := by
      have hc := hcomm_le hp
      rw [Submodule.mem_comap] at hc
      rcases hc with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [hz]
      simp [pairDiff]
    have hsum := Submodule.add_mem (LinearMap.range (TA F A)) hv hc0
    convert hsum using 1
    ext <;> simp

/-- Lemma `lem:rank-identity`: for a finite-dimensional unital associative
`F`-algebra of dimension `n`,
`rank T_A = n + dim [A,A]` and `dim ker T_A = n² - n - dim [A,A]`. -/
theorem lem_rank_identity {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    let n := Module.finrank F A
    Module.finrank F (LinearMap.range (TA F A)) =
        n + Module.finrank F (commutatorSubspace F A) ∧
      Module.finrank F (LinearMap.ker (TA F A)) =
        n ^ 2 - n - Module.finrank F (commutatorSubspace F A) := by
  classical
  dsimp only
  set n := Module.finrank F A
  set c := Module.finrank F (commutatorSubspace F A)
  have hrange : LinearMap.range (TA F A) =
      (commutatorSubspace F A).comap (pairDiff F A) := range_TA_eq_comap F A
  have hfin_comap : Module.finrank F
      ((commutatorSubspace F A).comap (pairDiff F A)) = n + c := by
    rw [← (comapPairDiffEquiv F A (commutatorSubspace F A)).finrank_eq]
    rw [Module.finrank_prod]
  have hrank : Module.finrank F (LinearMap.range (TA F A)) = n + c := by
    rw [hrange, hfin_comap]
  refine ⟨hrank, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (TA F A)
  have hdim : Module.finrank F (A ⊗[F] A) = n * n := by
    rw [Module.finrank_tensorProduct]
  rw [hrank, hdim] at hrn
  rw [pow_two]
  omega

/-- Lemma `lem:two-sided-criterion`: a finite-dimensional algebra is 2-zpd
iff `W_0(A) = ker T_A`. -/
theorem lem_two_sided_criterion {F A : Type*} [Field F] [Ring A] [Algebra F A] :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔ W0 F A = LinearMap.ker (TA F A) := by
  have h := isTwoSidedZPD_iff_ker_eq (K := F) (A := A)
  change IsTwoSidedZPDAlgebra (K := F) (A := A) ↔ W0 F A = LinearMap.ker (TA F A)
  constructor
  · intro hz
    have := h.mp hz
    exact this.symm
  · intro hz
    apply h.mpr
    exact hz.symm

/-! ## Section 1 (continued): radical nilpotence -/

/-- A nilpotent two-sided ideal is contained in the Jacobson radical. -/
lemma nilpotent_ideal_le_jacobson {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (I : Ideal A) (hI : IsNilpotent I) : I ≤ Ring.jacobson A := by
  intro x hx
  rw [← Ideal.jacobson_bot]
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hyx_mem : y * x ∈ I := I.mul_mem_left y hx
  have hyx_nil : IsNilpotent (y * x) := by
    rcases hI with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow := Ideal.pow_mem_pow hyx_mem n
    simpa [hn] using hpow
  have hunit : IsUnit (y * x + 1) := by
    have h := IsNilpotent.isUnit_one_add hyx_nil
    simpa [add_comm] using h
  obtain ⟨z, hz⟩ := hunit.exists_left_inv
  refine ⟨z, ?_⟩
  rw [Ideal.mem_bot]
  calc z * y * x + z - 1 = z * (y * x + 1) - 1 := by
        rw [mul_add, mul_one, mul_assoc]
    _ = 0 := by rw [hz, sub_self]

/-- Proposition `thm:radical-nilpotent` (Drozd--Kirichenko, Proposition 3.1.9)
in the finite-dimensional case: the Jacobson radical is nilpotent and contains
every nilpotent (two-sided) ideal. -/
theorem thm_radical_nilpotent {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    IsNilpotent (Ring.jacobson A) ∧
      ∀ I : Ideal A, IsNilpotent I → I ≤ Ring.jacobson A := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  exact ⟨IsArtinianRing.isNilpotent_jacobson A,
    fun I hI => nilpotent_ideal_le_jacobson (F := F) I hI⟩
