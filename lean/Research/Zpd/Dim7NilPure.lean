import Research.Zpd.Dim7Nilpotent

/-!
# From annihilator dimensions to a pure trilinear tensor

For a trilinear form `T` on `V2 K` and the associated algebra `nilMul T` on
`N7 K = V2 K × (B2 K × K)`, we relate the left and right annihilators to the
two contraction maps

* `psiR T : B2 K →ₗ[K] (V2 K →ₗ[K] K)`, `A ↦ (v ↦ ZpdDim7Nil.contractRight T A v)`;
* `psiL T : B2 K →ₗ[K] (V2 K →ₗ[K] K)`, `B ↦ (u ↦ ZpdDim7Nil.contractLeft T u B)`.

When both annihilators have dimension `4`, both maps have rank `1`; their
ranges yield factorizations `T = C u v * l w` and `T = m u * B v w`, and
`pure_tensor_of_factorizations` produces covectors `m,n,l` with `T = m ⊗ n ⊗ l`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ZpdDim7Nil

namespace ZpdDim7NilPure

variable {K : Type*} [Field K]

/-! ## Bilinearity of `nilMul` -/

noncomputable def nilMulBilin (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    N7 K →ₗ[K] N7 K →ₗ[K] N7 K :=
  LinearMap.mk₂ K (fun x y => nilMul T x y)
    (by
      intro x x' y
      rcases x with ⟨u, A, s⟩
      rcases x' with ⟨u', A', s'⟩
      rcases y with ⟨v, B, t⟩
      apply Prod.ext
      · simp only [nilMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          zero_add, smul_zero, mul_zero]
      · apply Prod.ext
        · funext p
          simp only [nilMul, outer, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
            Pi.add_apply, add_mul, mul_add]
        · simp only [nilMul, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
            ZpdDim7Nil.contractLeft, ZpdDim7Nil.contractRight,
            map_add, LinearMap.add_apply, Pi.add_apply, add_mul, mul_add,
            Finset.sum_add_distrib]
          abel)
    (by
      intro c x y
      rcases x with ⟨u, A, s⟩
      rcases y with ⟨v, B, t⟩
      apply Prod.ext
      · simp only [nilMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          zero_add, smul_zero, mul_zero]
      · apply Prod.ext
        · funext p
          simp only [nilMul, outer, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
            Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [nilMul, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
            ZpdDim7Nil.contractLeft, ZpdDim7Nil.contractRight,
            map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.mul_sum, Finset.sum_mul]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro p hp
            ring
          · apply Finset.sum_congr rfl
            intro p hp
            ring)
    (by
      intro x y y'
      rcases x with ⟨u, A, s⟩
      rcases y with ⟨v, B, t⟩
      rcases y' with ⟨v', B', t'⟩
      apply Prod.ext
      · simp only [nilMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          zero_add, smul_zero, mul_zero]
      · apply Prod.ext
        · funext p
          simp only [nilMul, outer, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
            Pi.add_apply, add_mul, mul_add]
        · simp only [nilMul, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
            ZpdDim7Nil.contractLeft, ZpdDim7Nil.contractRight,
            map_add, LinearMap.add_apply, Pi.add_apply, add_mul, mul_add,
            Finset.sum_add_distrib]
          abel)
    (by
      intro c x y
      rcases x with ⟨u, A, s⟩
      rcases y with ⟨v, B, t⟩
      apply Prod.ext
      · simp only [nilMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          zero_add, smul_zero, mul_zero]
      · apply Prod.ext
        · funext p
          simp only [nilMul, outer, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
            Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [nilMul, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
            ZpdDim7Nil.contractLeft, ZpdDim7Nil.contractRight,
            map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.mul_sum, Finset.sum_mul]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro p hp
            ring
          · apply Finset.sum_congr rfl
            intro p hp
            ring)

lemma nilMulBilin_apply (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (x y : N7 K) :
    nilMulBilin T x y = nilMul T x y := rfl

lemma nilMul_add_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x x' y : N7 K) :
    nilMul T (x + x') y = nilMul T x y + nilMul T x' y :=
  congrArg (fun f : N7 K →ₗ[K] N7 K => f y) (map_add (nilMulBilin T) x x')

lemma nilMul_add_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y y' : N7 K) :
    nilMul T x (y + y') = nilMul T x y + nilMul T x y' :=
  map_add (nilMulBilin T x) y y'

lemma nilMul_smul_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (c : K) (x y : N7 K) :
    nilMul T (c • x) y = c • nilMul T x y :=
  congrArg (fun f : N7 K →ₗ[K] N7 K => f y) (map_smul (nilMulBilin T) c x)

lemma nilMul_smul_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (c : K) (x y : N7 K) :
    nilMul T x (c • y) = c • nilMul T x y :=
  map_smul (nilMulBilin T x) c y

lemma nilMul_zero_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (y : N7 K) :
    nilMul T 0 y = 0 := by
  simpa only [zero_smul] using nilMul_smul_left T 0 0 y

lemma nilMul_zero_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (x : N7 K) :
    nilMul T x 0 = 0 := by
  simpa only [zero_smul] using nilMul_smul_right T 0 x 0


/-! ## Bilinearity of the contractions -/

lemma contractRight_add_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (A A' : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T (A + A') v = ZpdDim7Nil.contractRight T A v + ZpdDim7Nil.contractRight T A' v := by
  simp only [ZpdDim7Nil.contractRight, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma contractRight_smul_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (c : K) (A : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T (c • A) v = c * ZpdDim7Nil.contractRight T A v := by
  simp only [ZpdDim7Nil.contractRight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  ring

lemma contractRight_add_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (A : B2 K) (v w : V2 K) :
    ZpdDim7Nil.contractRight T A (v + w) = ZpdDim7Nil.contractRight T A v + ZpdDim7Nil.contractRight T A w := by
  simp only [ZpdDim7Nil.contractRight, map_add, mul_add, Finset.sum_add_distrib]

lemma contractRight_smul_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (A : B2 K) (c : K) (v : V2 K) :
    ZpdDim7Nil.contractRight T A (c • v) = c * ZpdDim7Nil.contractRight T A v := by
  simp only [ZpdDim7Nil.contractRight, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  ring

lemma contractLeft_add_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u u' : V2 K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T (u + u') B = ZpdDim7Nil.contractLeft T u B + ZpdDim7Nil.contractLeft T u' B := by
  simp only [ZpdDim7Nil.contractLeft]
  have h : T (u + u') = T u + T u' := map_add T u u'
  simp only [h, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]

lemma contractLeft_smul_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (c : K) (u : V2 K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T (c • u) B = c * ZpdDim7Nil.contractLeft T u B := by
  simp only [ZpdDim7Nil.contractLeft]
  have h : T (c • u) = c • T u := map_smul T c u
  simp only [h, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  ring

lemma contractLeft_add_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u : V2 K) (B B' : B2 K) :
    ZpdDim7Nil.contractLeft T u (B + B') = ZpdDim7Nil.contractLeft T u B + ZpdDim7Nil.contractLeft T u B' := by
  simp only [ZpdDim7Nil.contractLeft, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma contractLeft_smul_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u : V2 K) (c : K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T u (c • B) = c * ZpdDim7Nil.contractLeft T u B := by
  simp only [ZpdDim7Nil.contractLeft, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  ring

/-! ## The contraction maps `psiR` and `psiL` -/

noncomputable def psiR (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    B2 K →ₗ[K] (V2 K →ₗ[K] K) where
  toFun A :=
    { toFun := fun v => ZpdDim7Nil.contractRight T A v
      map_add' := fun v w => contractRight_add_right T A v w
      map_smul' := fun c v => contractRight_smul_right T A c v }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro v
    exact contractRight_add_left T A B v
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro v
    exact contractRight_smul_left T c A v

noncomputable def psiL (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    B2 K →ₗ[K] (V2 K →ₗ[K] K) where
  toFun B :=
    { toFun := fun u => ZpdDim7Nil.contractLeft T u B
      map_add' := fun u u' => contractLeft_add_left T u u' B
      map_smul' := fun c u => contractLeft_smul_left T c u B }
  map_add' := by
    intro B B'
    apply LinearMap.ext
    intro u
    exact contractLeft_add_right T u B B'
  map_smul' := by
    intro c B
    apply LinearMap.ext
    intro u
    exact contractLeft_smul_right T u c B

/-! ## Annihilators of `nilMul T` and kernels of the contraction maps -/

/-- The left annihilator of the algebra `nilMul T`. -/
def nilAnnL (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) : Submodule K (N7 K) where
  carrier := {x : N7 K | ∀ y : N7 K, nilMul T x y = 0}
  zero_mem' := by
    intro y
    exact nilMul_zero_left T y
  add_mem' := by
    intro x x' hx hx' y
    rw [nilMul_add_left, hx y, hx' y, add_zero]
  smul_mem' := by
    intro c x hx y
    rw [nilMul_smul_left, hx y, smul_zero]

/-- The right annihilator of the algebra `nilMul T`. -/
def nilAnnR (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) : Submodule K (N7 K) where
  carrier := {y : N7 K | ∀ x : N7 K, nilMul T x y = 0}
  zero_mem' := by
    intro x
    exact nilMul_zero_right T x
  add_mem' := by
    intro y y' hy hy' x
    rw [nilMul_add_right, hy x, hy' x, add_zero]
  smul_mem' := by
    intro c y hy x
    rw [nilMul_smul_right, hy x, smul_zero]

lemma mem_nilAnnL_iff (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (x : N7 K) :
    x ∈ nilAnnL T ↔ x.1 = 0 ∧ x.2.1 ∈ LinearMap.ker (psiR T) := by
  constructor
  · intro hx
    have houter : ∀ v : V2 K, outer x.1 v = 0 := by
      intro v
      have h := congrArg (fun z : N7 K => z.2.1) (hx (v, (0, 0)))
      change outer x.1 v = (0 : B2 K) at h
      exact h
    have h1 : x.1 = 0 := outer_forall_right_eq_zero houter
    have h2 : x.2.1 ∈ LinearMap.ker (psiR T) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro v
      have hval : ZpdDim7Nil.contractRight T x.2.1 v = 0 := by
        have h := congrArg (fun z : N7 K => z.2.2) (hx (v, (0, 0)))
        change ZpdDim7Nil.contractLeft T x.1 (0 : B2 K) +
          ZpdDim7Nil.contractRight T x.2.1 v = (0 : K) at h
        simpa only [ZpdDim7Nil.contractLeft_zero_right, zero_add] using h
      rw [LinearMap.zero_apply]
      simpa only [psiR, LinearMap.coe_mk, AddHom.coe_mk] using hval
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ y
    have hval : ZpdDim7Nil.contractRight T x.2.1 y.1 = 0 := by
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp h2) y.1
      change (psiR T x.2.1) y.1 = 0 at h
      simpa only [psiR, LinearMap.coe_mk, AddHom.coe_mk] using h
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change outer x.1 y.1 = (0 : B2 K)
        rw [h1, outer_zero_left]
      · change ZpdDim7Nil.contractLeft T x.1 y.2.1 +
          ZpdDim7Nil.contractRight T x.2.1 y.1 = (0 : K)
        rw [h1, ZpdDim7Nil.contractLeft_zero_left, hval, add_zero]

lemma mem_nilAnnR_iff (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (x : N7 K) :
    x ∈ nilAnnR T ↔ x.1 = 0 ∧ x.2.1 ∈ LinearMap.ker (psiL T) := by
  constructor
  · intro hx
    have houter : ∀ u : V2 K, outer u x.1 = 0 := by
      intro u
      have h := congrArg (fun z : N7 K => z.2.1) (hx (u, (0, 0)))
      change outer u x.1 = (0 : B2 K) at h
      exact h
    have h1 : x.1 = 0 := outer_forall_left_eq_zero houter
    have h2 : x.2.1 ∈ LinearMap.ker (psiL T) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro u
      have hval : ZpdDim7Nil.contractLeft T u x.2.1 = 0 := by
        have h := congrArg (fun z : N7 K => z.2.2) (hx (u, (0, 0)))
        change ZpdDim7Nil.contractLeft T u x.2.1 +
          ZpdDim7Nil.contractRight T (0 : B2 K) x.1 = (0 : K) at h
        simpa only [ZpdDim7Nil.contractRight_zero_left, add_zero] using h
      rw [LinearMap.zero_apply]
      simpa only [psiL, LinearMap.coe_mk, AddHom.coe_mk] using hval
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ z
    have hval : ZpdDim7Nil.contractLeft T z.1 x.2.1 = 0 := by
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp h2) z.1
      change (psiL T x.2.1) z.1 = 0 at h
      simpa only [psiL, LinearMap.coe_mk, AddHom.coe_mk] using h
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change outer z.1 x.1 = (0 : B2 K)
        rw [h1, outer_zero_right]
      · change ZpdDim7Nil.contractLeft T z.1 x.2.1 +
          ZpdDim7Nil.contractRight T z.2.1 x.1 = (0 : K)
        rw [hval, h1, ZpdDim7Nil.contractRight_zero_right, add_zero]

noncomputable def nilAnnLEquiv (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    nilAnnL T ≃ₗ[K] (LinearMap.ker (psiR T) × K) where
  toFun x :=
    (⟨x.1.2.1, ((mem_nilAnnL_iff T x.1).mp x.2).2⟩, x.1.2.2)
  invFun y :=
    ⟨(0, (y.1.1, y.2)), (mem_nilAnnL_iff T (0, (y.1.1, y.2))).mpr ⟨rfl, y.1.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((mem_nilAnnL_iff T x.1).mp x.2).1.symm
    · apply Prod.ext <;> rfl
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

noncomputable def nilAnnREquiv (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    nilAnnR T ≃ₗ[K] (LinearMap.ker (psiL T) × K) where
  toFun x :=
    (⟨x.1.2.1, ((mem_nilAnnR_iff T x.1).mp x.2).2⟩, x.1.2.2)
  invFun y :=
    ⟨(0, (y.1.1, y.2)), (mem_nilAnnR_iff T (0, (y.1.1, y.2))).mpr ⟨rfl, y.1.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((mem_nilAnnR_iff T x.1).mp x.2).1.symm
    · apply Prod.ext <;> rfl
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

lemma finrank_B2 : Module.finrank K (B2 K) = 4 := by
  simp only [B2, Module.finrank_pi, Module.finrank_fin_fun,
    Fintype.card_prod, Fintype.card_fin]

lemma finrank_Mat2 : Module.finrank K (Fin 2 → K) = 2 := by
  simp only [Module.finrank_fin_fun]

lemma finrank_ker_psiR (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hL : Module.finrank K (nilAnnL T) = 4) :
    Module.finrank K (LinearMap.ker (psiR T)) = 3 := by
  have h := LinearEquiv.finrank_eq (nilAnnLEquiv T)
  rw [Module.finrank_prod, Module.finrank_self] at h
  linarith

lemma finrank_ker_psiL (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hR : Module.finrank K (nilAnnR T) = 4) :
    Module.finrank K (LinearMap.ker (psiL T)) = 3 := by
  have h := LinearEquiv.finrank_eq (nilAnnREquiv T)
  rw [Module.finrank_prod, Module.finrank_self] at h
  linarith

/-! ## Factorizations from rank-one contraction ranges -/

lemma outer_add_left (u u' v : V2 K) :
    outer (u + u') v = outer u v + outer u' v := by
  funext p
  simp only [outer, Pi.add_apply, add_mul]

lemma outer_smul_left (c : K) (u v : V2 K) :
    outer (c • u) v = c • outer u v := by
  funext p
  simp only [outer, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma outer_add_right (u v v' : V2 K) :
    outer u (v + v') = outer u v + outer u v' := by
  funext p
  simp only [outer, Pi.add_apply, mul_add]

lemma outer_smul_right (u : V2 K) (c : K) (v : V2 K) :
    outer u (c • v) = c • outer u v := by
  funext p
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  ring

lemma exists_range_line {W : Type*} [AddCommGroup W] [Module K W]
    (f : B2 K →ₗ[K] W) (hker : Module.finrank K (LinearMap.ker f) = 3) :
    ∃ l0 ∈ LinearMap.range f, l0 ≠ 0 ∧ LinearMap.range f = Submodule.span K {l0} := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_B2, hker] at hrn
  have hrange : Module.finrank K (LinearMap.range f) = 1 := by linarith
  have hne : LinearMap.range f ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank K (LinearMap.range f) = 0 := by
      rw [hbot, finrank_bot]
    linarith
  have hexnz : ∃ z ∈ LinearMap.range f, z ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    exact h z hz
  obtain ⟨l0, hl0mem, hl0ne⟩ := hexnz
  refine ⟨l0, hl0mem, hl0ne, ?_⟩
  have hspanle : Submodule.span K ({l0} : Set W) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hl0mem
  have hspanfin : Module.finrank K (Submodule.span K ({l0} : Set W)) = 1 :=
    finrank_span_singleton hl0ne
  have heq : Submodule.span K ({l0} : Set W) = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hspanle (by rw [hspanfin, hrange])
  exact heq.symm

noncomputable def lamR (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (l0 : V2 K →ₗ[K] K) (w0 : V2 K) : B2 K →ₗ[K] K where
  toFun A := (psiR T A) w0 * (l0 w0)⁻¹
  map_add' := by
    intro A B
    simp only [map_add, LinearMap.add_apply, add_mul]
  map_smul' := by
    intro c A
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

noncomputable def lamL (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (m0 : V2 K →ₗ[K] K) (u0 : V2 K) : B2 K →ₗ[K] K where
  toFun B := (psiL T B) u0 * (m0 u0)⁻¹
  map_add' := by
    intro A B
    simp only [map_add, LinearMap.add_apply, add_mul]
  map_smul' := by
    intro c A
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

lemma psiR_eq_smul_line (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (l0 : V2 K →ₗ[K] K) (w0 : V2 K) (hl0w0 : l0 w0 ≠ 0)
    (hrange : LinearMap.range (psiR T) = Submodule.span K {l0}) (A : B2 K) :
    psiR T A = lamR T l0 w0 A • l0 := by
  have hmem : psiR T A ∈ Submodule.span K ({l0} : Set (V2 K →ₗ[K] K)) := by
    rw [← hrange]
    exact LinearMap.mem_range_self (psiR T) A
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc' : c • l0 = psiR T A := hc
  have hcval : c * l0 w0 = (psiR T A) w0 := by
    have h := congrArg (fun f : V2 K →ₗ[K] K => f w0) hc'
    simp only [LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  have hlam : lamR T l0 w0 A = c := by
    simp only [lamR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hcval, mul_assoc, mul_inv_cancel₀ hl0w0, mul_one]
  rw [hlam]
  exact hc'.symm

lemma psiL_eq_smul_line (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (m0 : V2 K →ₗ[K] K) (u0 : V2 K) (hm0u0 : m0 u0 ≠ 0)
    (hrange : LinearMap.range (psiL T) = Submodule.span K {m0}) (B : B2 K) :
    psiL T B = lamL T m0 u0 B • m0 := by
  have hmem : psiL T B ∈ Submodule.span K ({m0} : Set (V2 K →ₗ[K] K)) := by
    rw [← hrange]
    exact LinearMap.mem_range_self (psiL T) B
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc' : c • m0 = psiL T B := hc
  have hcval : c * m0 u0 = (psiL T B) u0 := by
    have h := congrArg (fun f : V2 K →ₗ[K] K => f u0) hc'
    simp only [LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  have hlam : lamL T m0 u0 B = c := by
    simp only [lamL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hcval, mul_assoc, mul_inv_cancel₀ hm0u0, mul_one]
  rw [hlam]
  exact hc'.symm

noncomputable def formR (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (l0 : V2 K →ₗ[K] K) (w0 : V2 K) : V2 K →ₗ[K] V2 K →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun u v => lamR T l0 w0 (outer u v))
    (by intro u u' v; rw [outer_add_left]; exact map_add _ _ _)
    (by intro c u v; rw [outer_smul_left]; exact map_smul _ _ _)
    (by intro u v v'; rw [outer_add_right]; exact map_add _ _ _)
    (by intro c u v; rw [outer_smul_right]; exact map_smul _ _ _)

noncomputable def formL (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (m0 : V2 K →ₗ[K] K) (u0 : V2 K) : V2 K →ₗ[K] V2 K →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun v w => lamL T m0 u0 (outer v w))
    (by intro v v' w; rw [outer_add_left]; exact map_add _ _ _)
    (by intro c v w; rw [outer_smul_left]; exact map_smul _ _ _)
    (by intro v w w'; rw [outer_add_right]; exact map_add _ _ _)
    (by intro c v w; rw [outer_smul_right]; exact map_smul _ _ _)

lemma right_factorization (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (l0 : V2 K →ₗ[K] K) (w0 : V2 K) (hl0w0 : l0 w0 ≠ 0)
    (hrange : LinearMap.range (psiR T) = Submodule.span K {l0})
    (u v w : V2 K) :
    T u v w = formR T l0 w0 u v * l0 w := by
  have h := psiR_eq_smul_line T l0 w0 hl0w0 hrange (outer u v)
  have hv := congrArg (fun f : V2 K →ₗ[K] K => f w) h
  simp only [psiR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    smul_eq_mul] at hv
  rw [contractRight_outer] at hv
  exact hv

lemma left_factorization (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (m0 : V2 K →ₗ[K] K) (u0 : V2 K) (hm0u0 : m0 u0 ≠ 0)
    (hrange : LinearMap.range (psiL T) = Submodule.span K {m0})
    (u v w : V2 K) :
    T u v w = m0 u * formL T m0 u0 v w := by
  have h := psiL_eq_smul_line T m0 u0 hm0u0 hrange (outer v w)
  have hu := congrArg (fun f : V2 K →ₗ[K] K => f u) h
  simp only [psiL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    smul_eq_mul] at hu
  rw [contractLeft_outer] at hu
  change T u v w = m0 u * lamL T m0 u0 (outer v w)
  rw [hu]
  ring

/-- If both annihilators of `nilMul T` are four-dimensional, then `T` is a
pure tensor `m ⊗ n ⊗ l` with nonzero factors. -/
theorem pure_tensor_of_ann_dims (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hL : Module.finrank K (nilAnnL T) = 4)
    (hR : Module.finrank K (nilAnnR T) = 4) :
    ∃ m n l : V2 K →ₗ[K] K,
      m ≠ 0 ∧ n ≠ 0 ∧ l ≠ 0 ∧ T = pure3 m n l := by
  have hkerR := finrank_ker_psiR T hL
  have hkerL := finrank_ker_psiL T hR
  obtain ⟨l0, hl0mem, hl0ne, hrangeR⟩ := exists_range_line (psiR T) hkerR
  obtain ⟨m0, hm0mem, hm0ne, hrangeL⟩ := exists_range_line (psiL T) hkerL
  obtain ⟨w0, hl0w0⟩ := exists_apply_ne_zero hl0ne
  obtain ⟨u0, hm0u0⟩ := exists_apply_ne_zero hm0ne
  have hTval : ∃ u v w, T u v w ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : T = 0 := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro w
      exact h u v w
    have hpsi0 : psiR T = 0 := by
      apply LinearMap.ext
      intro A
      apply LinearMap.ext
      intro v
      rw [LinearMap.zero_apply]
      change ZpdDim7Nil.contractRight T A v = 0
      rw [hzero]
      simp only [ZpdDim7Nil.contractRight, LinearMap.zero_apply, mul_zero,
        Finset.sum_const_zero]
    have hrange_bot : LinearMap.range (psiR T) = ⊥ := by
      rw [hpsi0]
      exact LinearMap.range_zero
    have hl0zero : l0 = 0 := by
      have hmem : l0 ∈ LinearMap.range (psiR T) := hl0mem
      rw [hrange_bot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    exact hl0ne hl0zero
  have hleft : ∃ (m : V2 K →ₗ[K] K) (C : V2 K →ₗ[K] V2 K →ₗ[K] K),
      ∀ u v w : V2 K, T u v w = m u * C v w :=
    ⟨m0, formL T m0 u0, left_factorization T m0 u0 hm0u0 hrangeL⟩
  have hright : ∃ (l : V2 K →ₗ[K] K) (B : V2 K →ₗ[K] V2 K →ₗ[K] K),
      ∀ u v w : V2 K, T u v w = B u v * l w :=
    ⟨l0, formR T l0 w0, right_factorization T l0 w0 hl0w0 hrangeR⟩
  exact pure_tensor_of_factorizations T hTval hleft hright

end ZpdDim7NilPure
