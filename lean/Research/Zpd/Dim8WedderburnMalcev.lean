import Research.Zpd.Dim8Hochschild

/-!
# Square-zero Wedderburn--Malcev prototypes

This file constructs the bimodule structure on the kernel of a square-zero
extension using an arbitrary linear section, then applies the Hochschild
vanishing theorems already proved in `Dim8Hochschild`.
-/

open scoped TensorProduct MulOpposite

namespace ZpdWM

variable {F A B C : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
  [Ring C] [Algebra F C]

/-- The two-sided kernel of an algebra homomorphism, with its Mathlib bimodule instances. -/
abbrev kernel (π : A →ₐ[F] C) : TwoSidedIdeal A :=
  TwoSidedIdeal.ker (π : A →+* C)

/-- The defect of a linear section at `1` lies in the kernel. -/
lemma one_defect_mem_kernel {π : A →ₐ[F] C} {s : B →ₗ[F] A}
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b) : s 1 - 1 ∈ kernel π := by
  rw [TwoSidedIdeal.mem_ker, map_sub]
  change π (s 1) - π 1 = 0
  rw [hs, map_one π, map_one f, sub_self]

/-- The multiplicativity defect of a linear section lies in the kernel. -/
lemma mul_defect_mem_kernel {π : A →ₐ[F] C} {s : B →ₗ[F] A}
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b) (b c : B) : s (b * c) - s b * s c ∈ kernel π := by
  rw [TwoSidedIdeal.mem_ker, map_sub]
  change π (s (b * c)) - π (s b * s c) = 0
  rw [map_mul π, hs, hs, hs, map_mul f, sub_self]

/-- Left scalar multiplication induced by a linear section on the kernel. -/
def leftSMul (π : A →ₐ[F] C) (s : B →ₗ[F] A) : SMul B (kernel π) where
  smul b x := ⟨s b * x.1, TwoSidedIdeal.mul_mem_left _ _ _ x.2⟩

/-- Right scalar multiplication induced by a linear section on the kernel. -/
def rightSMul (π : A →ₐ[F] C) (s : B →ₗ[F] A) : SMul Bᵐᵒᵖ (kernel π) where
  smul b x := ⟨x.1 * s b.unop, TwoSidedIdeal.mul_mem_right _ _ _ x.2⟩

/-- The left kernel action is a module when the kernel has square zero. -/
def leftModule (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    Module B (kernel π) := by
  letI := leftSMul π s
  refine
    { one_smul := by
        intro x
        apply Subtype.ext
        change s 1 * x.1 = x.1
        have h := hsq (one_defect_mem_kernel f hs) x.2
        exact sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h)
      mul_smul := by
        intro b c x
        apply Subtype.ext
        change s (b * c) * x.1 = s b * (s c * x.1)
        have h := hsq (mul_defect_mem_kernel f hs b c) x.2
        exact sub_eq_zero.mp (by simpa only [sub_mul, mul_assoc] using h)
      smul_zero := by
        intro b
        apply Subtype.ext
        exact mul_zero (s b)
      smul_add := by
        intro b x y
        apply Subtype.ext
        exact mul_add (s b) x.1 y.1
      add_smul := by
        intro b c x
        apply Subtype.ext
        change s (b + c) * x.1 = s b * x.1 + s c * x.1
        rw [map_add, add_mul]
      zero_smul := by
        intro x
        apply Subtype.ext
        change s 0 * x.1 = 0
        rw [map_zero, zero_mul] }

/-- The right kernel action is a module when the kernel has square zero. -/
def rightModule (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    Module Bᵐᵒᵖ (kernel π) := by
  letI := rightSMul π s
  refine
    { one_smul := by
        intro x
        apply Subtype.ext
        change x.1 * s 1 = x.1
        have h := hsq x.2 (one_defect_mem_kernel f hs)
        exact sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h)
      mul_smul := by
        intro b c x
        apply Subtype.ext
        change x.1 * s (c.unop * b.unop) = (x.1 * s c.unop) * s b.unop
        have h := hsq x.2 (mul_defect_mem_kernel f hs c.unop b.unop)
        exact sub_eq_zero.mp (by simpa only [mul_sub, mul_assoc] using h)
      smul_zero := by
        intro b
        apply Subtype.ext
        exact zero_mul (s b.unop)
      smul_add := by
        intro b x y
        apply Subtype.ext
        exact add_mul x.1 y.1 (s b.unop)
      add_smul := by
        intro b c x
        apply Subtype.ext
        change x.1 * s (b.unop + c.unop) = x.1 * s b.unop + x.1 * s c.unop
        rw [map_add, mul_add]
      zero_smul := by
        intro x
        apply Subtype.ext
        change x.1 * s 0 = 0
        rw [map_zero, mul_zero] }

/-- The base-field module structure on the kernel, restricted from `A`. -/
def fModule (π : A →ₐ[F] C) : Module F (kernel π) :=
  Module.compHom (kernel π) (algebraMap F A)

/-- Compatibility of the base-field and left quotient actions. -/
def fLeftTower (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    letI := fModule π
    letI := leftModule π s f hs hsq
    IsScalarTower F B (kernel π) := by
  letI := fModule π
  letI := leftModule π s f hs hsq
  refine ⟨fun c b x => ?_⟩
  apply Subtype.ext
  change s (c • b) * x.1 = algebraMap F A c * (s b * x.1)
  rw [map_smul, Algebra.smul_def, mul_assoc]

/-- Compatibility of the base-field and right quotient actions. -/
def fRightTower (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    letI := fModule π
    letI := rightModule π s f hs hsq
    IsScalarTower F Bᵐᵒᵖ (kernel π) := by
  letI := fModule π
  letI := rightModule π s f hs hsq
  refine ⟨fun c b x => ?_⟩
  apply Subtype.ext
  change x.1 * s (c • b.unop) = algebraMap F A c * (x.1 * s b.unop)
  rw [map_smul, Algebra.smul_def]
  calc
    x.1 * (algebraMap F A c * s b.unop) = (x.1 * algebraMap F A c) * s b.unop :=
      (mul_assoc _ _ _).symm
    _ = (algebraMap F A c * x.1) * s b.unop := by rw [Algebra.commutes]
    _ = algebraMap F A c * (x.1 * s b.unop) := mul_assoc _ _ _

/-- The left and right quotient actions commute by associativity in `A`. -/
def leftRightComm (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    letI := leftModule π s f hs hsq
    letI := rightModule π s f hs hsq
    SMulCommClass B Bᵐᵒᵖ (kernel π) := by
  letI := leftModule π s f hs hsq
  letI := rightModule π s f hs hsq
  refine ⟨fun b c x => ?_⟩
  apply Subtype.ext
  change s b * (x.1 * s c.unop) = (s b * x.1) * s c.unop
  exact (mul_assoc _ _ _).symm

/-- The multiplicativity defect of a linear section as a Hochschild two-cochain. -/
def extensionCocycle (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b) :
    letI := fModule π
    B →ₗ[F] B →ₗ[F] kernel π := by
  letI := fModule π
  refine LinearMap.mk₂ F
    (fun b c => ⟨s (b * c) - s b * s c, mul_defect_mem_kernel f hs b c⟩) ?_ ?_ ?_ ?_
  · intro b₁ b₂ c
    apply Subtype.ext
    change s ((b₁ + b₂) * c) - s (b₁ + b₂) * s c =
      (s (b₁ * c) - s b₁ * s c) + (s (b₂ * c) - s b₂ * s c)
    simp only [add_mul, map_add]
    abel
  · intro c b d
    apply Subtype.ext
    change s ((c • b) * d) - s (c • b) * s d =
      algebraMap F A c * (s (b * d) - s b * s d)
    simp only [smul_mul_assoc, map_smul]
    simp only [Algebra.smul_def, mul_sub, mul_assoc]
  · intro b c₁ c₂
    apply Subtype.ext
    change s (b * (c₁ + c₂)) - s b * s (c₁ + c₂) =
      (s (b * c₁) - s b * s c₁) + (s (b * c₂) - s b * s c₂)
    simp only [mul_add, map_add]
    abel
  · intro c b d
    apply Subtype.ext
    change s (b * (c • d)) - s b * s (c • d) =
      algebraMap F A c * (s (b * d) - s b * s d)
    simp only [mul_smul_comm, map_smul]
    simp only [Algebra.smul_def, mul_sub]

/-- The extension cocycle satisfies the Hochschild two-cocycle identity. -/
lemma extensionCocycle_isTwoCocycle (π : A →ₐ[F] C) (s : B →ₗ[F] A)
    (f : B →ₐ[F] C) (hs : ∀ b, π (s b) = f b)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0) :
    letI := fModule π
    letI := leftModule π s f hs hsq
    letI := rightModule π s f hs hsq
    letI := fLeftTower π s f hs hsq
    letI := fRightTower π s f hs hsq
    letI := leftRightComm π s f hs hsq
    ZpdHoch.IsTwoCocycle (extensionCocycle π s f hs) := by
  letI := fModule π
  letI := leftModule π s f hs hsq
  letI := rightModule π s f hs hsq
  letI := fLeftTower π s f hs hsq
  letI := fRightTower π s f hs hsq
  letI := leftRightComm π s f hs hsq
  intro a b c
  apply Subtype.ext
  change s a * (s (b * c) - s b * s c) -
      (s ((a * b) * c) - s (a * b) * s c) +
      (s (a * (b * c)) - s a * s (b * c)) -
      (s (a * b) - s a * s b) * s c = 0
  rw [mul_assoc a b c]
  simp only [mul_sub, sub_mul, mul_assoc]
  noncomm_ring

/-- A separable quotient lifts along a square-zero surjection.  The proof corrects a
normalized linear section by the contracting cochain supplied by HH² vanishing. -/
theorem exists_lift_of_squareZero [Nontrivial B] (π : A →ₐ[F] C)
    (f : B →ₐ[F] C) (hsurj : Function.Surjective π)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0)
    {n : ℕ} {p q : Fin n → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ σ : B →ₐ[F] A, π.comp σ = f := by
  classical
  letI := Module.Free.of_divisionRing F B
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    π.toLinearMap f.toLinearMap hsurj
  have hs_apply (b : B) : π (s b) = f b := by
    have h := congrArg (fun l : B →ₗ[F] C => l b) hs
    exact h
  let ell : B →ₗ[F] F :=
    (Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : B) ≠ 0)).choose
  have hell : ell 1 = 1 :=
    (Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : B) ≠ 0)).choose_spec
  let s' : B →ₗ[F] A := s - ell.smulRight (s 1 - 1)
  have hs'_apply (b : B) : π (s' b) = f b := by
    have he : π (s 1 - 1) = 0 := by
      rw [map_sub, hs_apply, map_one π, map_one f, sub_self]
    simp only [s', LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
      hs_apply, he, smul_zero, sub_zero]
  have hs'_one : s' 1 = 1 := by
    simp only [s', LinearMap.sub_apply, LinearMap.smulRight_apply, hell, one_smul]
    abel
  letI := fModule π
  letI := leftModule π s' f hs'_apply hsq
  letI := rightModule π s' f hs'_apply hsq
  letI := fLeftTower π s' f hs'_apply hsq
  letI := fRightTower π s' f hs'_apply hsq
  letI := leftRightComm π s' f hs'_apply hsq
  obtain ⟨φ, hφ⟩ := ZpdHoch.isCoboundary_of_isTwoCocycle_of_separabilityIdempotent
    hmul htwist (extensionCocycle π s' f hs'_apply)
    (extensionCocycle_isTwoCocycle π s' f hs'_apply hsq)
  have hφ_one : φ 1 = 0 := by
    apply Subtype.ext
    change (φ 1).1 = (0 : A)
    have h := congrArg (fun ψ : B →ₗ[F] B →ₗ[F] kernel π => (ψ 1 1).1) hφ
    change s' 1 * (φ 1).1 - (φ (1 * 1)).1 + (φ 1).1 * s' 1 =
      s' (1 * 1) - s' 1 * s' 1 at h
    simpa only [hs'_one, one_mul, mul_one, sub_self, zero_add] using h
  let inc : kernel π →ₗ[F] A :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c x
        change algebraMap F A c * x.1 = c • x.1
        rw [Algebra.smul_def] }
  let t : B →ₗ[F] A := s' + inc.comp φ
  have ht_one : t 1 = 1 := by
    change s' 1 + (φ 1).1 = 1
    rw [hs'_one, hφ_one]
    exact add_zero 1
  have ht_mul (a b : B) : t (a * b) = t a * t b := by
    have h := congrArg (fun ψ : B →ₗ[F] B →ₗ[F] kernel π => (ψ a b).1) hφ
    change s' a * (φ b).1 - (φ (a * b)).1 + (φ a).1 * s' b =
      s' (a * b) - s' a * s' b at h
    have hprod : (φ a).1 * (φ b).1 = 0 := hsq (φ a).2 (φ b).2
    change s' (a * b) + (φ (a * b)).1 =
      (s' a + (φ a).1) * (s' b + (φ b).1)
    linear_combination (norm := noncomm_ring) -h - hprod
  let σ : B →ₐ[F] A := AlgHom.ofLinearMap t ht_one ht_mul
  refine ⟨σ, ?_⟩
  apply AlgHom.ext
  intro b
  change π (s' b + (φ b).1) = f b
  rw [map_add, hs'_apply]
  have hzero : π (φ b).1 = 0 := (TwoSidedIdeal.mem_ker _).mp (φ b).2
  rw [hzero, add_zero]

/-- Any two algebra sections of a square-zero surjection are explicitly unipotently
conjugate when the quotient has a separability idempotent. -/
theorem exists_unipotent_conjugate_lifts_of_squareZero (π : A →ₐ[F] C)
    (f : B →ₐ[F] C) (ε₁ ε₂ : B →ₐ[F] A)
    (hε₁ : π.comp ε₁ = f) (hε₂ : π.comp ε₂ = f)
    (hsq : ∀ {x y : A}, x ∈ kernel π → y ∈ kernel π → x * y = 0)
    {n : ℕ} {p q : Fin n → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ u v : A, u - 1 ∈ kernel π ∧ v - 1 ∈ kernel π ∧ IsNilpotent (u - 1) ∧
      u * v = 1 ∧ v * u = 1 ∧ ∀ b, ε₂ b = u * ε₁ b * v := by
  classical
  have hε₁_apply (b : B) : π (ε₁ b) = f b := by
    have h := congrArg (fun g : B →ₐ[F] C => g b) hε₁
    exact h
  have hε₂_apply (b : B) : π (ε₂ b) = f b := by
    have h := congrArg (fun g : B →ₐ[F] C => g b) hε₂
    exact h
  let s : B →ₗ[F] A := ε₁.toLinearMap
  have hs (b : B) : π (s b) = f b := hε₁_apply b
  letI := fModule π
  letI := leftModule π s f hs hsq
  letI := rightModule π s f hs hsq
  letI := fLeftTower π s f hs hsq
  letI := fRightTower π s f hs hsq
  letI := leftRightComm π s f hs hsq
  let δ : B →ₗ[F] kernel π :=
    { toFun := fun b => ⟨ε₂ b - ε₁ b, by
        rw [TwoSidedIdeal.mem_ker, map_sub]
        change π (ε₂ b) - π (ε₁ b) = 0
        rw [hε₂_apply, hε₁_apply, sub_self]⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        change ε₂ (a + b) - ε₁ (a + b) =
          (ε₂ a - ε₁ a) + (ε₂ b - ε₁ b)
        simp only [map_add]
        abel
      map_smul' := by
        intro c b
        apply Subtype.ext
        change ε₂ (c • b) - ε₁ (c • b) =
          algebraMap F A c * (ε₂ b - ε₁ b)
        simp only [map_smul]
        simp only [Algebra.smul_def, mul_sub] }
  have hδ : ZpdHoch.IsBimodDerivation δ := by
    intro a b
    apply Subtype.ext
    change ε₂ (a * b) - ε₁ (a * b) =
      ε₁ a * (ε₂ b - ε₁ b) + (ε₂ a - ε₁ a) * ε₁ b
    rw [map_mul, map_mul]
    have hprod : (ε₂ a - ε₁ a) * (ε₂ b - ε₁ b) = 0 :=
      hsq (δ a).2 (δ b).2
    linear_combination (norm := noncomm_ring) hprod
  obtain ⟨m, hm⟩ := ZpdHoch.derivation_isInner_of_separabilityIdempotent
    hmul htwist δ hδ
  have hm_apply (b : B) : ε₂ b - ε₁ b = ε₁ b * m.1 - m.1 * ε₁ b := by
    have h := congrArg (fun d : B →ₗ[F] kernel π => (d b).1) hm
    exact h
  have hm_sq : m.1 * m.1 = 0 := hsq m.2 m.2
  let u : A := 1 - m.1
  let v : A := 1 + m.1
  have hu_sub : u - 1 = -m.1 := by
    dsimp [u]
    abel
  have hu_nil : IsNilpotent (u - 1) := by
    refine ⟨2, ?_⟩
    rw [hu_sub, pow_two]
    calc
      (-m.1) * (-m.1) = m.1 * m.1 := by noncomm_ring
      _ = 0 := hm_sq
  have huv : u * v = 1 := by
    calc
      u * v = 1 - m.1 * m.1 := by dsimp [u, v]; noncomm_ring
      _ = 1 := by rw [hm_sq, sub_zero]
  have hvu : v * u = 1 := by
    calc
      v * u = 1 - m.1 * m.1 := by dsimp [u, v]; noncomm_ring
      _ = 1 := by rw [hm_sq, sub_zero]
  have hv_sub : v - 1 = m.1 := by
    dsimp [v]
    abel
  have hu_mem : u - 1 ∈ kernel π := by
    rw [hu_sub]
    exact (kernel π).neg_mem m.2
  have hv_mem : v - 1 ∈ kernel π := by
    rw [hv_sub]
    exact m.2
  refine ⟨u, v, hu_mem, hv_mem, hu_nil, huv, hvu, fun b => ?_⟩
  have hcross : m.1 * ε₁ b * m.1 = 0 :=
    hsq (TwoSidedIdeal.mul_mem_right _ _ _ m.2) m.2
  change ε₂ b = (1 - m.1) * ε₁ b * (1 + m.1)
  linear_combination (norm := noncomm_ring) hm_apply b + hcross

/-- Every list of `n` elements of the kernel has product zero. -/
def KernelListProdEqZero (π : A →ₐ[F] C) (n : ℕ) : Prop :=
  ∀ l : List A, l.length = n → (∀ x ∈ l, π x = 0) → l.prod = 0

/-- A list of kernel elements has product in the corresponding ideal power. -/
lemma list_prod_mem_pow (I : Ideal A) [I.IsTwoSided] : ∀ (l : List A),
    (∀ x ∈ l, x ∈ I) → l.prod ∈ I ^ l.length := by
  intro l
  induction l with
  | nil =>
      intro h
      change (1 : A) ∈ I ^ 0
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons a l ih =>
      intro h
      rw [List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (h a (by simp only [List.mem_cons, true_or]))
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- If all lists of length `p.length + n` in the kernel have zero product, then
`p.prod * b = 0` for every `b` in the `n`th power of the kernel. -/
lemma prod_mul_eq_zero_of_mem_pow (π : A →ₐ[F] C) (p : List A)
    (hp : ∀ x ∈ p, π x = 0) : ∀ (n : ℕ), KernelListProdEqZero π (p.length + n) →
      ∀ {b : A}, b ∈ (RingHom.ker (π : A →+* C)) ^ n → p.prod * b = 0 := by
  intro n
  induction n generalizing p with
  | zero =>
      intro h b hb
      have h0 : p.prod = 0 := by
        apply h p ?_ hp
        simp only [Nat.add_zero]
      rw [h0, zero_mul]
  | succ n ih =>
      intro h b hb
      rw [Ideal.IsTwoSided.pow_succ] at hb
      refine Submodule.mul_induction_on hb ?_ ?_
      · intro b₁ hb₁ b₂ hb₂
        let p' := p ++ [b₁]
        have hp' : ∀ x ∈ p', π x = 0 := by
          intro x hx
          change x ∈ p ++ [b₁] at hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hp x hx
          · rw [List.mem_singleton] at hx
            subst x
            exact RingHom.mem_ker.mp hb₁
        have hlen : p'.length + n = p.length + (n + 1) := by
          dsimp [p']
          rw [List.length_append, List.length_singleton]
          ac_rfl
        have h' : KernelListProdEqZero π (p'.length + n) := by
          intro l hl hlker
          apply h l ?_ hlker
          rw [← hlen]
          exact hl
        have hh := ih p' hp' h' hb₂
        dsimp [p'] at hh
        simpa only [List.prod_append, List.prod_singleton, mul_assoc] using hh
      · intro x y hx hy
        rw [mul_add, hx, hy, add_zero]

/-- The list-product formulation of nilpotence is equivalent to ideal-power vanishing. -/
lemma kernelListProdEqZero_iff_pow_eq_bot (π : A →ₐ[F] C) (n : ℕ) :
    KernelListProdEqZero π n ↔ (RingHom.ker (π : A →+* C)) ^ n = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro b hb
    apply (Submodule.mem_bot _).mpr
    have h' : KernelListProdEqZero π (([] : List A).length + n) := by
      simpa only [List.length_nil, zero_add] using h
    have hh := prod_mul_eq_zero_of_mem_pow π [] (by intro x hx; cases hx) n h' hb
    simpa only [List.prod_nil, one_mul] using hh
  · intro hpow l hl hmem
    have hmem' : ∀ x ∈ l, x ∈ RingHom.ker (π : A →+* C) :=
      fun x hx => RingHom.mem_ker.mpr (hmem x hx)
    have hp := list_prod_mem_pow (RingHom.ker (π : A →+* C)) l hmem'
    rw [hl, hpow] at hp
    exact (Submodule.mem_bot _).mp hp

/-- Lift a map from a separable algebra along a surjection whose kernel has
nilpotence exponent `n`, by induction on `n`. -/
theorem exists_lift_of_pow_eq_bot [Nontrivial B] (n : ℕ) (hn : 1 ≤ n)
    (π : A →ₐ[F] C) (f : B →ₐ[F] C) (hsurj : Function.Surjective π)
    (hpow : (RingHom.ker (π : A →+* C)) ^ n = ⊥)
    {n₀ : ℕ} {p q : Fin n₀ → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ σ : B →ₐ[F] A, π.comp σ = f := by
  induction n using Nat.strong_induction_on generalizing A C with
  | ind n ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero 0 hn).elim
    | succ n =>
      by_cases hn0 : n = 0
      · subst n
        rw [Submodule.pow_one] at hpow
        have hinj : Function.Injective π :=
          (RingHom.injective_iff_ker_eq_bot (π : A →+* C)).mpr hpow
        let e : A ≃ₐ[F] C := AlgEquiv.ofBijective π ⟨hinj, hsurj⟩
        refine ⟨e.symm.toAlgHom.comp f, ?_⟩
        have he : π.comp e.symm.toAlgHom = AlgHom.id F C := by
          apply AlgHom.ext
          intro c
          exact e.apply_symm_apply c
        rw [← AlgHom.comp_assoc, he, AlgHom.id_comp]
      · 
        let K : Ideal A := (RingHom.ker (π : A →+* C)) ^ n
        let q : A →ₐ[F] A ⧸ K := Ideal.Quotient.mkₐ F K
        have hKI : K ≤ RingHom.ker (π : A →+* C) := Ideal.pow_le_self hn0
        have hKπ : ∀ a ∈ K, π a = 0 :=
          fun a ha => RingHom.mem_ker.mp (hKI ha)
        let πq : A ⧸ K →ₐ[F] C := Ideal.Quotient.liftₐ K π hKπ
        have hπq : πq.comp q = π := Ideal.Quotient.liftₐ_comp K π hKπ
        have hq_surj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective F K
        have hπq_surj : Function.Surjective πq := by
          intro c
          obtain ⟨a, ha⟩ := hsurj c
          refine ⟨q a, ?_⟩
          exact (AlgHom.congr_fun hπq a).trans ha
        have hpowq : (RingHom.ker (πq : A ⧸ K →+* C)) ^ n = ⊥ := by
          apply (kernelListProdEqZero_iff_pow_eq_bot πq n).mp
          intro l hl hlimp
          let a : List A := l.map (Function.surjInv hq_surj)
          have ha_mem : ∀ x ∈ a, x ∈ RingHom.ker (π : A →+* C) := by
            intro x hx
            change x ∈ l.map (Function.surjInv hq_surj) at hx
            rw [List.mem_map] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            rw [RingHom.mem_ker]
            have hqz : q (Function.surjInv hq_surj z) = z :=
              Function.surjInv_eq hq_surj z
            have hcomp := AlgHom.congr_fun hπq (Function.surjInv hq_surj z)
            change πq (q (Function.surjInv hq_surj z)) = π (Function.surjInv hq_surj z) at hcomp
            rw [hqz, hlimp z hz] at hcomp
            exact hcomp.symm
          have hprod : a.prod ∈ (RingHom.ker (π : A →+* C)) ^ n := by
            have hh := list_prod_mem_pow (RingHom.ker (π : A →+* C)) a ha_mem
            have hlen : a.length = n := by
              dsimp [a]
              rw [List.length_map, hl]
            rwa [hlen] at hh
          have hq0 : q a.prod = 0 := by
            change Ideal.Quotient.mk K a.prod = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact hprod
          have ha_map : a.map q = l := by
            dsimp [a]
            rw [List.map_map]
            have hfun : q ∘ Function.surjInv hq_surj = id := by
              funext z
              exact Function.surjInv_eq hq_surj z
            rw [hfun, List.map_id]
          rw [map_list_prod, ha_map] at hq0
          exact hq0
        obtain ⟨σq, hσq⟩ := ih n (Nat.lt_succ_self n)
          (Nat.one_le_iff_ne_zero.mpr hn0) πq f hπq_surj hpowq
        have hq_mem {x : A} : x ∈ kernel q ↔ x ∈ K := by
          rw [TwoSidedIdeal.mem_ker]
          change q x = 0 ↔ x ∈ K
          change Ideal.Quotient.mk K x = 0 ↔ x ∈ K
          exact Ideal.Quotient.eq_zero_iff_mem
        have hsq : ∀ {x y : A}, x ∈ kernel q → y ∈ kernel q → x * y = 0 := by
          intro x y hx hy
          rw [hq_mem] at hx hy
          change x ∈ (RingHom.ker (π : A →+* C)) ^ n at hx
          change y ∈ (RingHom.ker (π : A →+* C)) ^ n at hy
          have hxy : x * y ∈ (RingHom.ker (π : A →+* C)) ^ (n + n) := by
            rw [Ideal.IsTwoSided.pow_add]
            exact Ideal.mul_mem_mul hx hy
          have hle : n + 1 ≤ n + n :=
            Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr hn0) n
          have hxy' := (Ideal.pow_le_pow_right hle) hxy
          rw [hpow] at hxy'
          exact (Submodule.mem_bot _).mp hxy'
        obtain ⟨σ, hσ⟩ := exists_lift_of_squareZero q σq hq_surj hsq hmul htwist
        refine ⟨σ, ?_⟩
        rw [← hπq, AlgHom.comp_assoc, hσ, hσq]

/-- Nilpotence lifts back along a surjection whose kernel has square zero. -/
lemma isNilpotent_of_map_isNilpotent_of_squareZero {q : A →ₐ[F] C}
    (hsq : ∀ {x y : A}, x ∈ kernel q → y ∈ kernel q → x * y = 0)
    {x : A} (hx : IsNilpotent (q x)) : IsNilpotent x := by
  obtain ⟨m, hm⟩ := hx
  have hmem : x ^ m ∈ kernel q := by
    rw [TwoSidedIdeal.mem_ker]
    change q (x ^ m) = 0
    rw [map_pow]
    exact hm
  refine ⟨m * 2, ?_⟩
  rw [pow_mul, pow_two]
  exact hsq hmem hmem

/-- Package the exponent induction using Mathlib's `IsNilpotent` predicate on the
kernel ideal. -/
theorem exists_lift_of_isNilpotent [Nontrivial B] (π : A →ₐ[F] C)
    (f : B →ₐ[F] C) (hsurj : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker (π : A →+* C)))
    {n₀ : ℕ} {p q : Fin n₀ → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ σ : B →ₐ[F] A, π.comp σ = f := by
  obtain ⟨n, hn⟩ := hnil
  have hle := Ideal.pow_le_pow_right (I := RingHom.ker (π : A →+* C)) (Nat.le_succ n)
  rw [hn] at hle
  have hpow : (RingHom.ker (π : A →+* C)) ^ (n + 1) = ⊥ :=
    le_antisymm hle bot_le
  exact exists_lift_of_pow_eq_bot (n + 1) (Nat.succ_pos n) π f hsurj hpow hmul htwist

/-- An element differing from `1` by a nilpotent is a unit. -/
lemma isUnit_of_isNilpotent_sub_one {A : Type*} [Ring A] {u : A}
    (hu : IsNilpotent (u - 1)) : IsUnit u := by
  have h : u = 1 + (u - 1) := by abel
  rw [h]
  exact IsNilpotent.isUnit_one_add hu

/-- A product of two elements congruent to `1` modulo a nilpotent ideal is again
unipotent modulo that ideal. -/
lemma isNilpotent_sub_one_mul_of_mem {A : Type*} [Ring A] (I : Ideal A)
    [I.IsTwoSided] {n : ℕ} (hpow : I ^ n = ⊥) {u v : A}
    (hu : u - 1 ∈ I) (hv : v - 1 ∈ I) : IsNilpotent (u * v - 1) := by
  have hmem : u * v - 1 ∈ I := by
    have h₁ : u * (v - 1) ∈ I := I.mul_mem_left _ hv
    have h₂ : u * v - 1 = u * (v - 1) + (u - 1) := by noncomm_ring
    rw [h₂]
    exact I.add_mem h₁ hu
  refine ⟨n, ?_⟩
  have hp := Ideal.pow_mem_pow hmem n
  rw [hpow] at hp
  exact (Submodule.mem_bot _).mp hp

/-- Conjugation by an explicit inverse pair, as an algebra homomorphism. -/
def conjugateAlgHom (v u : A) (ε : B →ₐ[F] A)
    (huv : u * v = 1) (hvu : v * u = 1) : B →ₐ[F] A :=
  AlgHom.ofLinearMap
    ((LinearMap.mulRight F u).comp ((LinearMap.mulLeft F v).comp ε.toLinearMap))
    (by simp only [LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_one, mul_one, hvu])
    (by
      intro a b
      change v * ε (a * b) * u = (v * ε a * u) * (v * ε b * u)
      rw [map_mul]
      calc
        v * (ε a * ε b) * u = v * ε a * (u * v) * ε b * u := by
          rw [huv]
          noncomm_ring
        _ = (v * ε a * u) * (v * ε b * u) := by noncomm_ring)

@[simp] lemma conjugateAlgHom_apply (v u : A) (ε : B →ₐ[F] A)
    (huv : u * v = 1) (hvu : v * u = 1) (b : B) :
    conjugateAlgHom v u ε huv hvu b = v * ε b * u := rfl

/-- Unipotent conjugacy of two lifts along a surjection whose kernel has
nilpotence exponent `n`. -/
theorem exists_unipotent_conjugate_lifts_of_pow_eq_bot (n : ℕ) (hn : 1 ≤ n)
    (π : A →ₐ[F] C) (f : B →ₐ[F] C) (ε₁ ε₂ : B →ₐ[F] A)
    (hε₁ : π.comp ε₁ = f) (hε₂ : π.comp ε₂ = f)
    (hpow : (RingHom.ker (π : A →+* C)) ^ n = ⊥)
    {n₀ : ℕ} {p q : Fin n₀ → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ u v : A, u - 1 ∈ RingHom.ker (π : A →+* C) ∧
      v - 1 ∈ RingHom.ker (π : A →+* C) ∧ IsNilpotent (u - 1) ∧
      u * v = 1 ∧ v * u = 1 ∧ ∀ b, ε₂ b = u * ε₁ b * v := by
  induction n using Nat.strong_induction_on generalizing A C with
  | ind n ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero 0 hn).elim
    | succ n =>
      by_cases hn0 : n = 0
      · subst n
        rw [Submodule.pow_one] at hpow
        have hinj : Function.Injective π :=
          (RingHom.injective_iff_ker_eq_bot (π : A →+* C)).mpr hpow
        have hε : ε₂ = ε₁ := by
          apply AlgHom.ext
          intro b
          apply hinj
          change π (ε₂ b) = π (ε₁ b)
          exact (AlgHom.congr_fun hε₂ b).trans (AlgHom.congr_fun hε₁ b).symm
        subst ε₂
        refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sub_self]
          exact Ideal.zero_mem _
        · rw [sub_self]
          exact Ideal.zero_mem _
        · rw [sub_self]
          exact IsNilpotent.zero
        · simp only [one_mul]
        · simp only [one_mul]
        · intro b
          simp only [one_mul, mul_one]
      · let K : Ideal A := (RingHom.ker (π : A →+* C)) ^ n
        let q : A →ₐ[F] A ⧸ K := Ideal.Quotient.mkₐ F K
        have hKI : K ≤ RingHom.ker (π : A →+* C) := Ideal.pow_le_self hn0
        have hKπ : ∀ a ∈ K, π a = 0 :=
          fun a ha => RingHom.mem_ker.mp (hKI ha)
        let πq : A ⧸ K →ₐ[F] C := Ideal.Quotient.liftₐ K π hKπ
        have hπq : πq.comp q = π := Ideal.Quotient.liftₐ_comp K π hKπ
        have hq_surj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective F K
        have hpowq : (RingHom.ker (πq : A ⧸ K →+* C)) ^ n = ⊥ := by
          apply (kernelListProdEqZero_iff_pow_eq_bot πq n).mp
          intro l hl hlimp
          let a : List A := l.map (Function.surjInv hq_surj)
          have ha_mem : ∀ x ∈ a, x ∈ RingHom.ker (π : A →+* C) := by
            intro x hx
            change x ∈ l.map (Function.surjInv hq_surj) at hx
            rw [List.mem_map] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            rw [RingHom.mem_ker]
            have hqz : q (Function.surjInv hq_surj z) = z :=
              Function.surjInv_eq hq_surj z
            have hcomp := AlgHom.congr_fun hπq (Function.surjInv hq_surj z)
            change πq (q (Function.surjInv hq_surj z)) =
              π (Function.surjInv hq_surj z) at hcomp
            rw [hqz, hlimp z hz] at hcomp
            exact hcomp.symm
          have hprod : a.prod ∈ (RingHom.ker (π : A →+* C)) ^ n := by
            have hh := list_prod_mem_pow (RingHom.ker (π : A →+* C)) a ha_mem
            have hlen : a.length = n := by
              dsimp [a]
              rw [List.length_map, hl]
            rwa [hlen] at hh
          have hq0 : q a.prod = 0 := by
            change Ideal.Quotient.mk K a.prod = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact hprod
          have ha_map : a.map q = l := by
            dsimp [a]
            rw [List.map_map]
            have hfun : q ∘ Function.surjInv hq_surj = id := by
              funext z
              exact Function.surjInv_eq hq_surj z
            rw [hfun, List.map_id]
          rw [map_list_prod, ha_map] at hq0
          exact hq0
        have hq_mem {x : A} : x ∈ kernel q ↔ x ∈ K := by
          rw [TwoSidedIdeal.mem_ker]
          change q x = 0 ↔ x ∈ K
          change Ideal.Quotient.mk K x = 0 ↔ x ∈ K
          exact Ideal.Quotient.eq_zero_iff_mem
        have hsq : ∀ {x y : A}, x ∈ kernel q → y ∈ kernel q → x * y = 0 := by
          intro x y hx hy
          rw [hq_mem] at hx hy
          change x ∈ (RingHom.ker (π : A →+* C)) ^ n at hx
          change y ∈ (RingHom.ker (π : A →+* C)) ^ n at hy
          have hxy : x * y ∈ (RingHom.ker (π : A →+* C)) ^ (n + n) := by
            rw [Ideal.IsTwoSided.pow_add]
            exact Ideal.mul_mem_mul hx hy
          have hle : n + 1 ≤ n + n :=
            Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr hn0) n
          have hxy' := (Ideal.pow_le_pow_right hle) hxy
          rw [hpow] at hxy'
          exact (Submodule.mem_bot _).mp hxy'
        have hε₁q : πq.comp (q.comp ε₁) = f := by
          rw [← AlgHom.comp_assoc, hπq]
          exact hε₁
        have hε₂q : πq.comp (q.comp ε₂) = f := by
          rw [← AlgHom.comp_assoc, hπq]
          exact hε₂
        obtain ⟨uBar, vBar, hu_mem_q, hv_mem_q, hu_nil_q, huv_q, hvu_q, hconj⟩ :=
          ih n (Nat.lt_succ_self n) (Nat.one_le_iff_ne_zero.mpr hn0)
            πq f (q.comp ε₁) (q.comp ε₂) hε₁q hε₂q hpowq
        let u : A := Function.surjInv hq_surj uBar
        have hu_q : q u = uBar := Function.surjInv_eq hq_surj uBar
        have huq_sub : q (u - 1) = uBar - 1 := by rw [map_sub, hu_q, map_one]
        have hu_mem : u - 1 ∈ RingHom.ker (π : A →+* C) := by
          rw [RingHom.mem_ker]
          have hcomp := AlgHom.congr_fun hπq (u - 1)
          change πq (q (u - 1)) = π (u - 1) at hcomp
          have hzero : πq (uBar - 1) = 0 := RingHom.mem_ker.mp hu_mem_q
          rw [huq_sub, hzero] at hcomp
          exact hcomp.symm
        have hu_nil_q' : IsNilpotent (q (u - 1)) := by
          rw [huq_sub]
          exact hu_nil_q
        have hu_nil : IsNilpotent (u - 1) :=
          isNilpotent_of_map_isNilpotent_of_squareZero hsq hu_nil_q'
        have hu_unit : IsUnit u := isUnit_of_isNilpotent_sub_one hu_nil
        let U : Aˣ := hu_unit.unit
        let v : A := ↑U⁻¹
        have hUu : (U : A) = u := hu_unit.unit_spec
        have huv : u * v = 1 := by
          dsimp [v]
          rw [← hUu]
          exact U.mul_inv
        have hvu : v * u = 1 := by
          dsimp [v]
          rw [← hUu]
          exact U.inv_mul
        have hv_q : q v = vBar := by
          have hright : uBar * q v = 1 := by
            rw [← hu_q, ← map_mul q, huv, map_one]
          calc
            q v = 1 * q v := (one_mul _).symm
            _ = (vBar * uBar) * q v := by rw [hvu_q]
            _ = vBar * (uBar * q v) := by noncomm_ring
            _ = vBar * 1 := by rw [hright]
            _ = vBar := mul_one _
        have hv_mem : v - 1 ∈ RingHom.ker (π : A →+* C) := by
          rw [RingHom.mem_ker]
          have hcomp := AlgHom.congr_fun hπq (v - 1)
          change πq (q (v - 1)) = π (v - 1) at hcomp
          have hvq_sub : q (v - 1) = vBar - 1 := by rw [map_sub, hv_q, map_one]
          have hzero : πq (vBar - 1) = 0 := RingHom.mem_ker.mp hv_mem_q
          rw [hvq_sub, hzero] at hcomp
          exact hcomp.symm
        let ε₂' : B →ₐ[F] A := conjugateAlgHom v u ε₂ huv hvu
        have hconj' (b : B) : q (ε₂' b) = q (ε₁ b) := by
          rw [conjugateAlgHom_apply]
          change q (v * ε₂ b * u) = q (ε₁ b)
          rw [map_mul, map_mul, hv_q, hu_q]
          have hc := hconj b
          change q (ε₂ b) = uBar * q (ε₁ b) * vBar at hc
          rw [hc]
          calc
            vBar * (uBar * q (ε₁ b) * vBar) * uBar =
                (vBar * uBar) * q (ε₁ b) * (vBar * uBar) := by noncomm_ring
            _ = q (ε₁ b) := by rw [hvu_q, one_mul, mul_one]
        have hε₂'_comp : q.comp ε₂' = q.comp ε₁ := AlgHom.ext hconj'
        obtain ⟨u₂, v₂, hu₂_mem_q, hv₂_mem_q, hu₂_nil, hu₂v₂, hv₂u₂, hfinal⟩ :=
          exists_unipotent_conjugate_lifts_of_squareZero q (q.comp ε₁) ε₁ ε₂'
            rfl hε₂'_comp hsq hmul htwist
        have hu₂_mem : u₂ - 1 ∈ RingHom.ker (π : A →+* C) :=
          hKI (hq_mem.mp hu₂_mem_q)
        have hv₂_mem : v₂ - 1 ∈ RingHom.ker (π : A →+* C) :=
          hKI (hq_mem.mp hv₂_mem_q)
        let U' : A := u * u₂
        let V' : A := v₂ * v
        have hU'_mem : U' - 1 ∈ RingHom.ker (π : A →+* C) := by
          have h₁ : u * (u₂ - 1) ∈ RingHom.ker (π : A →+* C) :=
            (RingHom.ker (π : A →+* C)).mul_mem_left _ hu₂_mem
          have h₂ : U' - 1 = u * (u₂ - 1) + (u - 1) := by
            dsimp [U']
            noncomm_ring
          rw [h₂]
          exact (RingHom.ker (π : A →+* C)).add_mem h₁ hu_mem
        have hV'_mem : V' - 1 ∈ RingHom.ker (π : A →+* C) := by
          have h₁ : v₂ * (v - 1) ∈ RingHom.ker (π : A →+* C) :=
            (RingHom.ker (π : A →+* C)).mul_mem_left _ hv_mem
          have h₂ : V' - 1 = v₂ * (v - 1) + (v₂ - 1) := by
            dsimp [V']
            noncomm_ring
          rw [h₂]
          exact (RingHom.ker (π : A →+* C)).add_mem h₁ hv₂_mem
        have hU'_nil : IsNilpotent (U' - 1) :=
          isNilpotent_sub_one_mul_of_mem (RingHom.ker (π : A →+* C)) hpow hu_mem hu₂_mem
        have hU'V' : U' * V' = 1 := by
          dsimp [U', V']
          calc
            (u * u₂) * (v₂ * v) = u * (u₂ * v₂) * v := by noncomm_ring
            _ = u * 1 * v := by rw [hu₂v₂]
            _ = 1 := by rw [mul_one, huv]
        have hV'U' : V' * U' = 1 := by
          dsimp [U', V']
          calc
            (v₂ * v) * (u * u₂) = v₂ * (v * u) * u₂ := by noncomm_ring
            _ = v₂ * 1 * u₂ := by rw [hvu]
            _ = 1 := by rw [mul_one, hv₂u₂]
        refine ⟨U', V', hU'_mem, hV'_mem, hU'_nil, hU'V', hV'U', fun b => ?_⟩
        have hb := hfinal b
        change v * ε₂ b * u = u₂ * ε₁ b * v₂ at hb
        calc
          ε₂ b = (u * v) * ε₂ b * (u * v) := by rw [huv, one_mul, mul_one]
          _ = u * (v * ε₂ b * u) * v := by noncomm_ring
          _ = u * (u₂ * ε₁ b * v₂) * v := by rw [hb]
          _ = U' * ε₁ b * V' := by dsimp [U', V']; noncomm_ring

/-- Package unipotent conjugacy using Mathlib's `IsNilpotent` predicate on the
kernel ideal. -/
theorem exists_unipotent_conjugate_lifts_of_isNilpotent (π : A →ₐ[F] C)
    (f : B →ₐ[F] C) (ε₁ ε₂ : B →ₐ[F] A)
    (hε₁ : π.comp ε₁ = f) (hε₂ : π.comp ε₂ = f)
    (hnil : IsNilpotent (RingHom.ker (π : A →+* C)))
    {n₀ : ℕ} {p q : Fin n₀ → B}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : B,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    ∃ u v : A, u - 1 ∈ RingHom.ker (π : A →+* C) ∧
      v - 1 ∈ RingHom.ker (π : A →+* C) ∧ IsNilpotent (u - 1) ∧
      u * v = 1 ∧ v * u = 1 ∧ ∀ b, ε₂ b = u * ε₁ b * v := by
  obtain ⟨n, hn⟩ := hnil
  have hle := Ideal.pow_le_pow_right (I := RingHom.ker (π : A →+* C)) (Nat.le_succ n)
  rw [hn] at hle
  have hpow : (RingHom.ker (π : A →+* C)) ^ (n + 1) = ⊥ :=
    le_antisymm hle bot_le
  exact exists_unipotent_conjugate_lifts_of_pow_eq_bot (n + 1) (Nat.succ_pos n)
    π f ε₁ ε₂ hε₁ hε₂ hpow hmul htwist

/-- Lifting packaged with the project's finite separability-idempotent predicate. -/
theorem exists_lift_of_isNilpotent_of_hasSeparabilityIdempotent [Nontrivial B]
    (π : A →ₐ[F] C) (f : B →ₐ[F] C) (hsurj : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker (π : A →+* C)))
    (hsep : ZpdHoch.HasSeparabilityIdempotent F B) :
    ∃ σ : B →ₐ[F] A, π.comp σ = f := by
  obtain ⟨n, p, q, hmul, htwist⟩ := hsep
  exact exists_lift_of_isNilpotent π f hsurj hnil hmul htwist

/-- The section form of general nilpotent lifting. -/
theorem exists_section_of_isNilpotent_of_hasSeparabilityIdempotent [Nontrivial B]
    (π : A →ₐ[F] B) (hsurj : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker (π : A →+* B)))
    (hsep : ZpdHoch.HasSeparabilityIdempotent F B) :
    ∃ σ : B →ₐ[F] A, π.comp σ = AlgHom.id F B :=
  exists_lift_of_isNilpotent_of_hasSeparabilityIdempotent π (AlgHom.id F B) hsurj hnil hsep

/-- Unipotent conjugacy packaged with the finite separability-idempotent predicate. -/
theorem exists_unipotent_conjugate_lifts_of_isNilpotent_of_hasSeparabilityIdempotent
    (π : A →ₐ[F] C) (f : B →ₐ[F] C) (ε₁ ε₂ : B →ₐ[F] A)
    (hε₁ : π.comp ε₁ = f) (hε₂ : π.comp ε₂ = f)
    (hnil : IsNilpotent (RingHom.ker (π : A →+* C)))
    (hsep : ZpdHoch.HasSeparabilityIdempotent F B) :
    ∃ u v : A, u - 1 ∈ RingHom.ker (π : A →+* C) ∧
      v - 1 ∈ RingHom.ker (π : A →+* C) ∧ IsNilpotent (u - 1) ∧
      u * v = 1 ∧ v * u = 1 ∧ ∀ b, ε₂ b = u * ε₁ b * v := by
  obtain ⟨n, p, q, hmul, htwist⟩ := hsep
  exact exists_unipotent_conjugate_lifts_of_isNilpotent π f ε₁ ε₂ hε₁ hε₂ hnil hmul htwist

end ZpdWM
