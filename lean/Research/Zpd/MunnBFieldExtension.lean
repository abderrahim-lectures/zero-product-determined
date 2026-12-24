import Research.Zpd.MunnBSingleEntry

open Research.Zpd

/-!
# Coefficient field extensions (`thm:field-extension`, Block B)

Let `K/F` be a field extension.  We regard `K` as a unital associative
`F`-algebra and classify zero product determination for `M(K,P)` by
`rank_K P`, in terms of the degree-one condition
`HasDegreeOne F K : ∀ x : K, ∃ c : F, algebraMap F K c = x`.

Main results:

* `field_extension_zpd_iff`: `M(K,P)` is zpd iff `rank P = 0`, or
  `rank P ≥ 2`, or `(rank P = 1 ∧ HasDegreeOne F K)`.
* `field_extension_zpb_iff`: the same criterion for zero-product
  balancedness.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section FieldExtension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The field extension `K/F` has degree one, expressed as surjectivity of
the structure map `F → K`. -/
def HasDegreeOne (F K : Type*) [Field F] [Field K] [Algebra F K] : Prop :=
  ∀ x : K, ∃ c : F, algebraMap F K c = x

/-- Reindexing of `K`-valued vectors along an equivalence of index types,
as an `F`-linear equivalence. -/
def vecEquivK {ι κ : Type*} (e : ι ≃ κ) : (ι → K) ≃ₗ[F] (κ → K) where
  toFun x := fun k => x (e.symm k)
  invFun y := fun i => y (e i)
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply]
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    funext k
    simp only [Equiv.apply_symm_apply]

/-- The sandwich bilinear map of a square matrix over `K` on an arbitrary
finite index type. -/
def sandwichBilin {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) :
    (ι → K) →ₗ[F] (ι → K) →ₗ[F] K :=
  LinearMap.mk₂ F (fun x y => ∑ j : ι, ∑ k : ι, x j * P j k * y k)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum])
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum])

/-- Evaluation of `sandwichBilin`. -/
@[simp]
lemma sandwichBilin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι K) (x y : ι → K) :
    sandwichBilin (F := F) P x y = ∑ j : ι, ∑ k : ι, x j * P j k * y k := rfl

/-- On `Fin n`, `sandwichBilin` agrees with `FPBilin`. -/
lemma sandwichBilin_eq_FPBilin {n : ℕ} (P : Matrix (Fin n) (Fin n) K) :
    sandwichBilin (F := F) P = FPBilin (F := F) (B := K) P := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- Reindexing invariance of the reduced sandwich map over the coefficient
algebra `K`. -/
lemma sandwichBilin_submatrix_equiv_K {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (P : Matrix κ κ K)
    (x y : ι → K) :
    sandwichBilin (F := F) (P.submatrix e e) x y =
      sandwichBilin (F := F) P (vecEquivK (F := F) e x)
        (vecEquivK (F := F) e y) := by
  simp only [sandwichBilin_apply, Matrix.submatrix_apply]
  rw [show (∑ a : κ, ∑ b : κ,
        vecEquivK (F := F) e x a * P a b * vecEquivK (F := F) e y b) =
      ∑ a : ι, ∑ b : κ,
        vecEquivK (F := F) e x (e a) * P (e a) b * vecEquivK (F := F) e y b from
    (Equiv.sum_comp e (fun a : κ => ∑ b : κ,
      vecEquivK (F := F) e x a * P a b * vecEquivK (F := F) e y b)).symm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ b : κ,
        vecEquivK (F := F) e x (e i) * P (e i) b * vecEquivK (F := F) e y b) =
      ∑ b : ι,
        vecEquivK (F := F) e x (e i) * P (e i) (e b) * vecEquivK (F := F) e y (e b) from
    (Equiv.sum_comp e (fun b : κ =>
      vecEquivK (F := F) e x (e i) * P (e i) b * vecEquivK (F := F) e y b)).symm]
  apply Finset.sum_congr rfl
  intro j _
  change x i * P (e i) (e j) * y j =
    x (e.symm (e i)) * P (e i) (e j) * y (e.symm (e j))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Reindexing invariance of the bilinear-form criterion for `F_P` over `K`. -/
lemma isZPDBilin_sandwichBilin_submatrix_equiv_K {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (P : Matrix κ κ K) :
    IsZPDBilin (sandwichBilin (F := F) (P.submatrix e e)) ↔
      IsZPDBilin (sandwichBilin (F := F) P) := by
  refine isZPDBilin_congr_equiv (vecEquivK (F := F) e)
    (LinearEquiv.refl F K)
    (sandwichBilin (F := F) (P.submatrix e e))
    (sandwichBilin (F := F) P) ?_
  intro x y
  change sandwichBilin (F := F) P (vecEquivK (F := F) e x)
      (vecEquivK (F := F) e y) =
    sandwichBilin (F := F) (P.submatrix e e) x y
  exact (sandwichBilin_submatrix_equiv_K e P x y).symm

/-! ### The block normal form `diag(1_r, 0_s)` over `K` -/

/-- The block diagonal matrix `diag(1_r, 0_s)` with entries in `K`. -/
def blockOneK (r s : ℕ) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K :=
  Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin r) (Fin s) K)
    (0 : Matrix (Fin s) (Fin r) K) (0 : Matrix (Fin s) (Fin s) K)

/-- Projection of a `K`-vector on `Fin r ⊕ Fin s` to its first block. -/
def sumProjK (r s : ℕ) : (Fin r ⊕ Fin s → K) →ₗ[F] (Fin r → K) where
  toFun x := fun i => x (Sum.inl i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]

/-- Zero extension from `Fin r` to `Fin r ⊕ Fin s` over `K`. -/
def sumInclK (r s : ℕ) : (Fin r → K) →ₗ[F] (Fin r ⊕ Fin s → K) where
  toFun z := Sum.elim z (fun _ => 0)
  map_add' z w := by
    funext a
    cases a <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, add_zero,
      zero_add]
  map_smul' c z := by
    funext a
    cases a <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_zero,
      RingHom.id_apply]

/-- `sumInclK` is a section of `sumProjK`. -/
lemma sumProjK_sumInclK (r s : ℕ) (z : Fin r → K) :
    sumProjK (F := F) r s (sumInclK (F := F) r s z) = z := by
  funext i
  simp only [sumProjK, sumInclK, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]

/-- The reduced sandwich map of `diag(1_r, 0_s)` over `K` is the hyperbolic
form on the first block. -/
lemma sandwichBilin_blockOneK (r s : ℕ) (x y : Fin r ⊕ Fin s → K) :
    sandwichBilin (F := F) (blockOneK (K := K) r s) x y =
      qBilin (F := F) (B := K) r (sumProjK (F := F) r s x)
        (sumProjK (F := F) r s y) := by
  rw [sandwichBilin_apply, qBilin_apply]
  have hinner : ∀ j : Fin r ⊕ Fin s,
      (∑ k : Fin r ⊕ Fin s, x j * blockOneK (K := K) r s j k * y k) =
        Sum.elim (fun i : Fin r => x (Sum.inl i) * y (Sum.inl i))
          (fun _ : Fin s => 0) j := by
    intro j
    cases j with
    | inl i =>
      rw [Fintype.sum_sum_type]
      have h1 : (∑ l : Fin r,
            x (Sum.inl i) * blockOneK (K := K) r s (Sum.inl i) (Sum.inl l) *
              y (Sum.inl l)) = x (Sum.inl i) * y (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · simp only [blockOneK, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
            ite_true, mul_one]
        · intro l _ hli
          have hil : ¬ i = l := fun h => hli h.symm
          simp only [blockOneK, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hil,
            ite_false, mul_zero, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have h2 : (∑ b : Fin s,
            x (Sum.inl i) * blockOneK (K := K) r s (Sum.inl i) (Sum.inr b) *
              y (Sum.inr b)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp only [blockOneK, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, zero_mul]
      rw [h1, h2, add_zero]
      rfl
    | inr a =>
      rw [Fintype.sum_sum_type]
      have h1 : (∑ l : Fin r,
            x (Sum.inr a) * blockOneK (K := K) r s (Sum.inr a) (Sum.inl l) *
              y (Sum.inl l)) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        simp only [blockOneK, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, zero_mul]
      have h2 : (∑ b : Fin s,
            x (Sum.inr a) * blockOneK (K := K) r s (Sum.inr a) (Sum.inr b) *
              y (Sum.inr b)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp only [blockOneK, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
      rw [h1, h2, add_zero]
      rfl
  simp only [hinner]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- If `r ≥ 2`, the reduced sandwich map of `diag(1_r, 0_s)` over `K` is
zero product determined. -/
lemma isZPDBilin_sandwichBilin_blockOneK {r s : ℕ} (hr : 2 ≤ r) :
    IsZPDBilin (sandwichBilin (F := F) (blockOneK (K := K) r s)) := by
  refine (isZPDBilin_comp_of_sections
    (V := Fin r ⊕ Fin s → K) (X := Fin r → K) (C := K)
    (sumProjK (F := F) r s) (sumProjK (F := F) r s)
    (sumInclK (F := F) r s) (sumInclK (F := F) r s)
    (fun z => sumProjK_sumInclK r s z) (fun z => sumProjK_sumInclK r s z)
    (sandwichBilin (F := F) (blockOneK (K := K) r s))
    (qBilin (F := F) (B := K) r)
    (fun x y => sandwichBilin_blockOneK r s x y)).mpr
    (isZPDBilin_qBilin (F := F) (B := K) hr)

/-- A bilinear map identically zero satisfies the bilinear-form criterion. -/
lemma isZPDBilin_of_forall_eq_zero {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] V →ₗ[F] W)
    (hf : ∀ x y, f x y = 0) : IsZPDBilin f := by
  intro ψ hψ
  refine ⟨0, fun x y => ?_⟩
  rw [hψ x y (hf x y)]
  simp only [LinearMap.zero_apply]

/-- The block matrix `diag(1_0, 0_s)` is zero. -/
lemma blockOneK_zero (s : ℕ) : blockOneK (K := K) 0 s = 0 := by
  ext a b
  cases a with
  | inl i => exact Fin.elim0 i
  | inr j =>
    cases b with
    | inl k => exact Fin.elim0 k
    | inr l =>
      simp only [blockOneK, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-- In rank zero the reduced sandwich map of `diag(1_0, 0_s)` is identically
zero, hence zero product determined. -/
lemma isZPDBilin_sandwichBilin_blockOneK_zero (s : ℕ) :
    IsZPDBilin (sandwichBilin (F := F) (blockOneK (K := K) 0 s)) := by
  rw [blockOneK_zero]
  apply isZPDBilin_of_forall_eq_zero
  intro x y
  simp only [sandwichBilin_apply, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- Entry formula for `diag(1_r, 0_s)` when `Fin r` is a singleton. -/
lemma blockOneK_unique_apply {r s : ℕ} (i0 : Fin r) (huniq : ∀ i : Fin r, i = i0)
    (x y : Fin r ⊕ Fin s) :
    blockOneK (K := K) r s x y =
      if x = Sum.inl i0 ∧ y = Sum.inl i0 then (1 : K) else 0 := by
  cases x with
  | inl i =>
    rw [huniq i]
    cases y with
    | inl j =>
      rw [huniq j]
      simp only [blockOneK, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, ite_true,
        and_self]
    | inr l =>
      simp only [blockOneK, Matrix.fromBlocks_apply₁₂, ite_true, reduceCtorEq,
        and_false, ite_false, Matrix.zero_apply]
  | inr a =>
    cases y with
    | inl j =>
      rw [huniq j]
      simp only [blockOneK, Matrix.fromBlocks_apply₂₁, reduceCtorEq, false_and,
        ite_false, Matrix.zero_apply]
    | inr l =>
      simp only [blockOneK, Matrix.fromBlocks_apply₂₂, reduceCtorEq, false_and,
        ite_false, Matrix.zero_apply]

/-- In rank one, the reindexed block normal form is a matrix unit. -/
lemma submatrix_blockOneK_rank_one {n r s : ℕ} (hr : r = 1)
    (e : Fin n ≃ Fin r ⊕ Fin s) :
    (blockOneK (K := K) r s).submatrix e e =
      Matrix.single (e.symm (Sum.inl ⟨0, by rw [hr]; exact Nat.zero_lt_one⟩))
        (e.symm (Sum.inl ⟨0, by rw [hr]; exact Nat.zero_lt_one⟩)) (1 : K) := by
  let i0 : Fin r := ⟨0, by rw [hr]; exact Nat.zero_lt_one⟩
  have huniq : ∀ i : Fin r, i = i0 := by
    intro i
    apply Fin.ext
    have hi : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt hr
    have hval : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi
    change (i : ℕ) = (0 : ℕ)
    exact hval
  let j0 : Fin n := e.symm (Sum.inl i0)
  have hcond : ∀ j l : Fin n,
      (e j = Sum.inl i0 ∧ e l = Sum.inl i0) ↔ (j0 = j ∧ j0 = l) := by
    intro j l
    constructor
    · rintro ⟨hj, hl⟩
      constructor
      · change e.symm (Sum.inl i0) = j
        rw [← hj]
        exact e.symm_apply_apply j
      · change e.symm (Sum.inl i0) = l
        rw [← hl]
        exact e.symm_apply_apply l
    · rintro ⟨hj, hl⟩
      constructor
      · rw [← hj]
        exact e.apply_symm_apply (Sum.inl i0)
      · rw [← hl]
        exact e.apply_symm_apply (Sum.inl i0)
  ext j l
  rw [Matrix.submatrix_apply, blockOneK_unique_apply i0 huniq]
  change (if e j = Sum.inl i0 ∧ e l = Sum.inl i0 then (1 : K) else 0) =
    (if j0 = j ∧ j0 = l then (1 : K) else 0)
  by_cases h : j0 = j ∧ j0 = l
  · rw [ite_eq_left ((hcond j l).mpr h), ite_eq_left h]
  · have h' : ¬ (e j = Sum.inl i0 ∧ e l = Sum.inl i0) :=
      fun hh => h ((hcond j l).mp hh)
    rw [ite_eq_right h', ite_eq_right h]

/-! ### The rank-one field-extension analysis -/

/-- The multiplication map of `K` as an `F`-bilinear map. -/
abbrev mulK : K →ₗ[F] K →ₗ[F] K := LinearMap.mul F K

/-- The rank-one hyperbolic form over `K` is the multiplication map of `K`. -/
lemma isZPDBilin_qBilin_one_iff_mulK :
    IsZPDBilin (qBilin (F := F) (B := K) 1) ↔
      IsZPDBilin (mulK (F := F) (K := K)) := by
  let π : (Fin 1 → K) →ₗ[F] K :=
    { toFun := fun x => x 0
      map_add' x y := by simp only [Pi.add_apply]
      map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply] }
  let ι : K →ₗ[F] (Fin 1 → K) :=
    { toFun := fun a _ => a
      map_add' a b := by funext i; simp only [Pi.add_apply]
      map_smul' c a := by funext i; simp only [Pi.smul_apply, RingHom.id_apply] }
  refine isZPDBilin_comp_of_sections
    (V := Fin 1 → K) (X := K) (C := K) π π ι ι (fun a => ?_) (fun a => ?_)
    (qBilin (F := F) (B := K) 1) (mulK (F := F) (K := K)) ?_
  · simp only [π, ι, LinearMap.coe_mk, AddHom.coe_mk]
  · simp only [π, ι, LinearMap.coe_mk, AddHom.coe_mk]
  · intro x y
    simp only [qBilin_apply, π, ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    rfl

/-- Existence of a dual pair separating `1` and an element `lam ∉ F`. -/
lemma exists_dual_sep {lam : K} (hlam : ∀ c : F, algebraMap F K c ≠ lam) :
    ∃ f g : K →ₗ[F] F, f 1 = 1 ∧ f lam = 0 ∧ g 1 = 0 ∧ g lam = 1 := by
  let p : Submodule F K := Submodule.span F ({1} : Set K)
  have h1p : (1 : K) ∈ p := Submodule.subset_span (Set.mem_singleton (1 : K))
  have hlp : lam ∉ p := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc' : algebraMap F K c = lam := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact hc
    exact hlam c hc'
  -- First a functional with value `1` at `1`.
  obtain ⟨f0, -, hf0⟩ := LinearMap.exists_extend_of_notMem
    (p := (⊥ : Submodule F K)) (v := (1 : K)) (f := 0)
    (by
      intro h
      simp only [Submodule.mem_bot] at h
      exact one_ne_zero h) (1 : F)
  -- Extend its restriction to `span {1}` by prescribing value `0` at `lam`.
  let f0p : p →ₗ[F] F := f0.comp p.subtype
  obtain ⟨f, hfcomp, hflam⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := lam) f0p hlp 0
  have hf1 : f 1 = 1 := by
    have h := congrArg (fun L : p →ₗ[F] F => L ⟨1, h1p⟩) hfcomp
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, f0p, hf0] at h
    exact h
  -- A functional vanishing on `span {1}` with value `1` at `lam`.
  obtain ⟨g, hgcomp, hglam⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := lam)
      (0 : p →ₗ[F] F) hlp (1 : F)
  have hg1 : g 1 = 0 := by
    have h := congrArg (fun L : p →ₗ[F] F => L ⟨1, h1p⟩) hgcomp
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype] at h
    exact h
  exact ⟨f, g, hf1, hflam, hg1, hglam⟩

/-- The rank-one separating bilinear form `(a,b) ↦ f a * g b`. -/
def sepForm (f g : K →ₗ[F] F) : K →ₗ[F] K →ₗ[F] F :=
  LinearMap.mk₂ F (fun a b => f a * g b)
    (fun a₁ a₂ b => by simp only [map_add, add_mul])
    (fun c a b => by simp only [map_smul, smul_eq_mul, mul_assoc])
    (fun a b₁ b₂ => by simp only [map_add, mul_add])
    (fun c a b => by simp only [map_smul, smul_eq_mul, mul_left_comm])

/-- Evaluation of `sepForm`. -/
@[simp]
lemma sepForm_apply (f g : K →ₗ[F] F) (a b : K) :
    sepForm (F := F) f g a b = f a * g b := rfl

/-- Rank-one criterion over a field extension: the multiplication map of `K`
is zero product determined iff `K/F` has degree one. -/
lemma isZPDBilin_mulK_iff_degreeOne :
    IsZPDBilin (mulK (F := F) (K := K)) ↔ HasDegreeOne F K := by
  constructor
  · intro hzpd
    by_contra hdeg
    have hlam_ex : ∃ lam : K, ∀ c : F, algebraMap F K c ≠ lam := by
      have h1 : ∃ x : K, ¬ ∃ c : F, algebraMap F K c = x := not_forall.mp hdeg
      rcases h1 with ⟨x, hx⟩
      exact ⟨x, fun c hc => hx ⟨c, hc⟩⟩
    rcases hlam_ex with ⟨lam, hlam⟩
    obtain ⟨f, g, hf1, hflam, hg1, hglam⟩ := exists_dual_sep hlam
    let ψ := sepForm (F := F) f g
    have hψzero : ∀ a b : K, mulK (F := F) (K := K) a b = 0 → ψ a b = 0 := by
      intro a b hab
      change a * b = 0 at hab
      rcases mul_eq_zero.mp hab with ha | hb
      · rw [ha]
        change f 0 * g b = 0
        rw [map_zero f, zero_mul]
      · rw [hb]
        change f a * g 0 = 0
        rw [map_zero g, mul_zero]
    obtain ⟨τ, hτ⟩ := hzpd ψ hψzero
    have h1 : τ lam = 1 := by
      have h := hτ 1 lam
      change ψ 1 lam = τ (1 * lam) at h
      rw [one_mul] at h
      simp only [ψ, sepForm_apply, hf1, hglam, one_mul] at h
      exact h.symm
    have h2 : τ lam = 0 := by
      have h := hτ lam 1
      change ψ lam 1 = τ (lam * 1) at h
      rw [mul_one] at h
      simp only [ψ, sepForm_apply, hflam, hg1, zero_mul] at h
      exact h.symm
    rw [h1] at h2
    exact one_ne_zero h2
  · intro hdeg ψ hψ
    -- The factorisation functional `τ z = ψ z 1`.
    let τ : K →ₗ[F] F :=
      { toFun := fun z => ψ z 1
        map_add' := by
          intro z₁ z₂
          simp only [map_add, LinearMap.add_apply]
        map_smul' := by
          intro c z
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply] }
    refine ⟨τ, fun a b => ?_⟩
    rcases hdeg a with ⟨c, rfl⟩
    rcases hdeg b with ⟨d, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one c, Algebra.algebraMap_eq_smul_one d]
    change ψ (c • (1 : K)) (d • (1 : K)) =
      τ ((c • (1 : K)) * (d • (1 : K)))
    have hmul : (c • (1 : K)) * (d • (1 : K)) = (c * d) • (1 : K) := by
      rw [Algebra.smul_mul_assoc, one_mul, smul_smul]
    have hL : ψ (c • (1 : K)) (d • (1 : K)) = c • (d • ψ (1 : K) 1) := by
      have h1 : ψ (c • (1 : K)) = c • ψ (1 : K) := map_smul ψ c 1
      have h2 : ψ (1 : K) (d • (1 : K)) = d • ψ (1 : K) 1 :=
        map_smul (ψ 1) d 1
      rw [h1, LinearMap.smul_apply, h2]
    have hR : τ ((c • (1 : K)) * (d • (1 : K))) = c • (d • ψ (1 : K) 1) := by
      rw [hmul, map_smul τ (c * d) 1]
      change (c * d) • ψ (1 : K) 1 = c • (d • ψ (1 : K) 1)
      rw [mul_smul]
    rw [hL, hR]

/-- In rank one, the reduced sandwich map of `diag(1_1, 0_s)` over `K` is
zero product determined iff `K/F` has degree one. -/
lemma isZPDBilin_sandwichBilin_blockOneK_one_iff (s : ℕ) :
    IsZPDBilin (sandwichBilin (F := F) (blockOneK (K := K) 1 s)) ↔
      HasDegreeOne F K := by
  have h1 : IsZPDBilin (sandwichBilin (F := F) (blockOneK (K := K) 1 s)) ↔
      IsZPDBilin (qBilin (F := F) (B := K) 1) := by
    refine isZPDBilin_comp_of_sections
      (V := Fin 1 ⊕ Fin s → K) (X := Fin 1 → K) (C := K)
      (sumProjK (F := F) 1 s) (sumProjK (F := F) 1 s)
      (sumInclK (F := F) 1 s) (sumInclK (F := F) 1 s)
      (fun z => sumProjK_sumInclK 1 s z) (fun z => sumProjK_sumInclK 1 s z)
      (sandwichBilin (F := F) (blockOneK (K := K) 1 s))
      (qBilin (F := F) (B := K) 1) ?_
    intro x y
    exact sandwichBilin_blockOneK 1 s x y
  exact h1.trans (isZPDBilin_qBilin_one_iff_mulK.trans isZPDBilin_mulK_iff_degreeOne)

/-- `K` as an `F`-algebra is zero product determined iff `K/F` has degree
one. -/
lemma isZPDAlgebra_K_iff_degreeOne :
    Research.Zpd.IsZPDAlgebra (K := F) (A := K) ↔ HasDegreeOne F K := by
  have h : Research.Zpd.IsZPDAlgebra (K := F) (A := K) ↔
      IsZPDBilin (mulK (F := F) (K := K)) := Iff.rfl
  exact h.trans isZPDBilin_mulK_iff_degreeOne

/-- If `K/F` does not have degree one, then `K` is not zero-product
balanced as an `F`-algebra. -/
lemma not_isZeroProductBalanced_K_of_not_degreeOne (hdeg : ¬ HasDegreeOne F K) :
    ¬ Research.Zpd.IsZeroProductBalanced (K := F) (A := K) := by
  intro hzpb
  have hlam_ex : ∃ lam : K, ∀ c : F, algebraMap F K c ≠ lam := by
    have h1 : ∃ x : K, ¬ ∃ c : F, algebraMap F K c = x := not_forall.mp hdeg
    rcases h1 with ⟨x, hx⟩
    exact ⟨x, fun c hc => hx ⟨c, hc⟩⟩
  rcases hlam_ex with ⟨lam, hlam⟩
  obtain ⟨f, g, hf1, hflam, hg1, hglam⟩ := exists_dual_sep hlam
  let ψ := sepForm (F := F) f g
  let L : K ⊗[F] K →ₗ[F] F := TensorProduct.lift ψ
  have hLkill : Research.Zpd.Z2Algebra (K := F) (A := K) ≤ LinearMap.ker L := by
    rw [Research.Zpd.Z2Algebra_eq_span, Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, TensorProduct.lift.tmul,
      ψ, sepForm_apply]
    rcases mul_eq_zero.mp hxy with hx | hy
    · simp only [hx, map_zero, zero_mul]
    · simp only [hy, map_zero, mul_zero]
  have hmem : (((1 : K) * lam) ⊗ₜ[F] (1 : K)) -
      ((1 : K) ⊗ₜ[F] (lam * (1 : K))) ∈ Research.Zpd.Z2Algebra (K := F) (A := K) :=
    hzpb 1 lam 1
  have hmem' := hLkill hmem
  rw [LinearMap.mem_ker] at hmem'
  have hval : L ((((1 : K) * lam) ⊗ₜ[F] (1 : K)) -
      ((1 : K) ⊗ₜ[F] (lam * (1 : K)))) = -1 := by
    simp only [L, map_sub, TensorProduct.lift.tmul, ψ, sepForm_apply, mul_one,
      one_mul, hf1, hflam, hg1, hglam]
    simp only [one_mul, zero_mul, mul_one, sub_zero, zero_sub]
  rw [hval] at hmem'
  exact (neg_ne_zero.mpr one_ne_zero) hmem'

/-! ### Main theorem `thm:field-extension` -/

/-- `thm:field-extension`: the zero product determination criterion for
`M(K,P)` in terms of the `K`-rank of `P` and the degree-one condition. -/
theorem field_extension_zpd_iff {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) K) :
    IsZPDBilin (munnBilin (F := F) (B := K) P) ↔
      P.rank = 0 ∨ 2 ≤ P.rank ∨ (P.rank = 1 ∧ HasDegreeOne F K) := by
  let r : ℕ := P.rank
  let s : ℕ := Fintype.card (Fin n) - P.rank
  obtain ⟨V, U, e, hV, hU, hrank⟩ := Matrix.exists_rank_normal_form P
  let Ug : GL (Fin n) K := hU.unit
  let Vg : GL (Fin n) K := hV.unit
  have hUg : (Ug : Matrix (Fin n) (Fin n) K) = U := hU.unit_spec
  have hVg : (Vg : Matrix (Fin n) (Fin n) K) = V := hV.unit_spec
  have hrank' : V * P * U = (blockOneK (K := K) P.rank s).submatrix e e := by
    rw [hrank]
    rfl
  -- Left-right invariance reduces to the reindexed block normal form.
  have hlr : IsZPDBilin (munnBilin (F := F) (B := K) P) ↔
      IsZPDBilin (munnBilin (F := F) (B := K)
        ((blockOneK (K := K) P.rank s).submatrix e e)) := by
    have h0 := lr_equivalence_zpd (F := F) Vg Ug P
    have hVU : (Vg : Matrix (Fin n) (Fin n) K) * P *
        (Ug : Matrix (Fin n) (Fin n) K) = V * P * U := by rw [hVg, hUg]
    have h0' : IsZPDBilin (munnBilin (F := F) (B := K) P) ↔
        IsZPDBilin (munnBilin (F := F) (B := K) (V * P * U)) := by
      rwa [hVU] at h0
    rwa [hrank'] at h0'
  have hred : IsZPDBilin (munnBilin (F := F) (B := K) P) ↔
      IsZPDBilin (sandwichBilin (F := F) (blockOneK (K := K) P.rank s)) := by
    refine hlr.trans ?_
    exact (isZPDBilin_munn_iff (F := F) (B := K)
        ((blockOneK (K := K) P.rank s).submatrix e e) hn).trans
      (isZPDBilin_sandwichBilin_submatrix_equiv_K e (blockOneK (K := K) P.rank s))
  by_cases hr0 : P.rank = 0
  · constructor
    · intro _
      exact Or.inl hr0
    · intro _
      apply hred.mpr
      rw [hr0]
      exact isZPDBilin_sandwichBilin_blockOneK_zero s
  · by_cases hr2 : 2 ≤ P.rank
    · constructor
      · intro _
        exact Or.inr (Or.inl hr2)
      · intro _
        apply hred.mpr
        exact isZPDBilin_sandwichBilin_blockOneK hr2
    · have hnr2 : ¬ 2 ≤ P.rank := hr2
      have hle : P.rank ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnr2)
      have hr1 : P.rank = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
        · exact absurd h hr0
        · exact h
      have hLblock : IsZPDBilin (sandwichBilin (F := F)
          (blockOneK (K := K) P.rank s)) ↔ HasDegreeOne F K := by
        rw [hr1]
        exact isZPDBilin_sandwichBilin_blockOneK_one_iff s
      have hL : IsZPDBilin (munnBilin (F := F) (B := K) P) ↔ HasDegreeOne F K :=
        hred.trans hLblock
      constructor
      · intro hM
        exact Or.inr (Or.inr ⟨hr1, hL.mp hM⟩)
      · intro hcond
        rcases hcond with hz | h2 | ⟨h1, hdeg⟩
        · exact absurd hz hr0
        · exact absurd h2 hr2
        · exact hL.mpr hdeg

/-- `thm:field-extension`: the same criterion for zero-product
balancedness. -/
theorem field_extension_zpb_iff {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) K) :
    IsZPBBilin (munnBilin (F := F) (B := K) P) ↔
      P.rank = 0 ∨ 2 ≤ P.rank ∨ (P.rank = 1 ∧ HasDegreeOne F K) := by
  constructor
  · intro hzpb
    by_contra hcond
    have hnr0 : ¬ P.rank = 0 := fun h => hcond (Or.inl h)
    have hnr2 : ¬ 2 ≤ P.rank := fun h => hcond (Or.inr (Or.inl h))
    have hr1 : P.rank = 1 := by
      have hle : P.rank ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnr2)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
      · exact absurd h hnr0
      · exact h
    have hndeg : ¬ HasDegreeOne F K :=
      fun hdeg => hcond (Or.inr (Or.inr ⟨hr1, hdeg⟩))
    let s : ℕ := Fintype.card (Fin n) - P.rank
    obtain ⟨V, U, e, hV, hU, hrank⟩ := Matrix.exists_rank_normal_form P
    let Ug : GL (Fin n) K := hU.unit
    let Vg : GL (Fin n) K := hV.unit
    have hUg : (Ug : Matrix (Fin n) (Fin n) K) = U := hU.unit_spec
    have hVg : (Vg : Matrix (Fin n) (Fin n) K) = V := hV.unit_spec
    have hrank' : V * P * U = (blockOneK (K := K) P.rank s).submatrix e e := by
      rw [hrank]
      rfl
    have hlr : IsZPBBilin (munnBilin (F := F) (B := K) P) ↔
        IsZPBBilin (munnBilin (F := F) (B := K)
          ((blockOneK (K := K) P.rank s).submatrix e e)) := by
      have h0 := lr_equivalence_zpb (F := F) Vg Ug P
      have hVU : (Vg : Matrix (Fin n) (Fin n) K) * P *
          (Ug : Matrix (Fin n) (Fin n) K) = V * P * U := by rw [hVg, hUg]
      have h0' : IsZPBBilin (munnBilin (F := F) (B := K) P) ↔
          IsZPBBilin (munnBilin (F := F) (B := K) (V * P * U)) := by
        rwa [hVU] at h0
      rwa [hrank'] at h0'
    -- The reindexed rank-one block is a matrix unit on `Fin n`.
    have hsingle := submatrix_blockOneK_rank_one (K := K) hr1 e
    have hM : IsZPBBilin (munnBilin (F := F) (B := K)
        ((blockOneK (K := K) P.rank s).submatrix e e)) := hlr.mp hzpb
    change IsZPBBilin (munnBilin (F := F) (B := K)
        ((blockOneK (K := K) P.rank (Fintype.card (Fin n) - P.rank)).submatrix e e)) at hM
    have hM' : IsZPBBilin (munnBilin (F := F) (B := K)
        (Matrix.single (e.symm (Sum.inl ⟨0, by rw [hr1]; exact Nat.zero_lt_one⟩))
          (e.symm (Sum.inl ⟨0, by rw [hr1]; exact Nat.zero_lt_one⟩)) (1 : K))) := by
      rw [hsingle] at hM
      exact hM
    have hKzpb : Research.Zpd.IsZeroProductBalanced (K := F) (A := K) :=
      (single_entry_unit_zpb_iff
        (e.symm (Sum.inl ⟨0, by rw [hr1]; exact Nat.zero_lt_one⟩))
        (e.symm (Sum.inl ⟨0, by rw [hr1]; exact Nat.zero_lt_one⟩))).mp hM'
    exact not_isZeroProductBalanced_K_of_not_degreeOne hndeg hKzpb
  · intro hcond
    have hzpd : IsZPDBilin (munnBilin (F := F) (B := K) P) :=
      (field_extension_zpd_iff hn P).mpr hcond
    exact zpb_of_zpd (munnBilin_assoc P) hzpd

end FieldExtension

end MunnB
end Zpd
