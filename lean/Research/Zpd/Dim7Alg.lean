import Research.Zpd.Dim7Invariants
import Research.Zpd.Dim7Tensor

/-!
# Seven-dimensional algebras: intrinsic definitions

This module puts the paper's algebra-level definitions on the fixed-basis model
`Zpd.Dim7.Alg7 K` (a seven-dimensional associative `K`-algebra with its standard
basis `Fin 7 → K`).

Definitions:
* `powStep`, `apow A n` (so `apow A 0 = A`, `apow A 1 = A²`, `apow A 2 = A³`);
* `A2 A`, `A3 A`;
* `AnnL A`, `AnnR A`, `AnnA A`;
* `IsNilpotentAlg A`: some power `apow A n` vanishes;
* `InDecompClass A`: the decomposition class of Definition 1.1;
* `IsIso A B`: isomorphism of the underlying algebras (linear equivalence
  preserving multiplication);
* the intrinsic tensor-rank avoidance number `mAlg A`, defined with
  `TensorRankLe2` (sums of at most two pure tensors) and its transfer theorem
  along algebra isomorphisms.
-/

open scoped TensorProduct
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Zpd.Dim7

variable {K : Type*} [Field K]

/-! ## Powers and ideals of an `Alg7` -/

/-- One multiplication step on a subspace: `S ↦ span {x * y | x ∈ S, y ∈ A}`. -/
def powStep (A : Alg7 K) (S : Submodule K (V7 K)) : Submodule K (V7 K) :=
  Submodule.span K {z : V7 K | ∃ x ∈ S, ∃ y : V7 K, z = A.mul x y}

/-- `apow A n` is the `(n+1)`-st power of `A`: `apow A 0 = A = A¹`,
`apow A 1 = A²`, `apow A 2 = A³`, and so on. -/
def apow (A : Alg7 K) : ℕ → Submodule K (V7 K)
  | 0 => ⊤
  | n + 1 => powStep A (apow A n)

/-- The square `A²` of `A`. -/
def A2 (A : Alg7 K) : Submodule K (V7 K) := apow A 1

/-- The cube `A³` of `A`. -/
def A3 (A : Alg7 K) : Submodule K (V7 K) := apow A 2

@[simp]
lemma apow_zero (A : Alg7 K) : apow A 0 = ⊤ := rfl

@[simp]
lemma apow_one (A : Alg7 K) : apow A 1 = powStep A ⊤ := rfl

@[simp]
lemma A2_eq (A : Alg7 K) : A2 A = powStep A ⊤ := rfl

@[simp]
lemma A3_eq (A : Alg7 K) : A3 A = powStep A (A2 A) := rfl

/-- Products of an element of `S` with an element of `A` lie in `powStep A S`. -/
lemma mul_mem_powStep {A : Alg7 K} {S : Submodule K (V7 K)} {x : V7 K}
    (hx : x ∈ S) (y : V7 K) : A.mul x y ∈ powStep A S :=
  Submodule.subset_span ⟨x, hx, y, rfl⟩

/-- A product of two elements of `A` lies in `A²`. -/
lemma mul_mem_A2 (A : Alg7 K) (x y : V7 K) : A.mul x y ∈ A2 A :=
  mul_mem_powStep (Submodule.mem_top) y

/-- `powStep` is monotone in the subspace. -/
lemma powStep_mono {A : Alg7 K} {S T : Submodule K (V7 K)} (h : S ≤ T) :
    powStep A S ≤ powStep A T := by
  refine Submodule.span_mono ?_
  rintro z ⟨x, hx, y, rfl⟩
  exact ⟨x, h hx, y, rfl⟩

/-- Multiplication on the right by `y` sends `A²` into `A²`. -/
lemma mul_right_mem_A2 {A : Alg7 K} {x : V7 K} (hx : x ∈ A2 A) (y : V7 K) :
    A.mul x y ∈ A2 A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro u ⟨a, -, b, rfl⟩
    have h : A.mul (A.mul a b) y = A.mul a (A.mul b y) := A.mul_assoc a b y
    rw [h]
    exact mul_mem_A2 A a (A.mul b y)
  · rw [A.mul_zero_left]
    exact (A2 A).zero_mem
  · intro u v _ _ hu hv
    rw [A.mul_add_left]
    exact (A2 A).add_mem hu hv
  · intro c u _ hu
    rw [A.mul_smul_left]
    exact (A2 A).smul_mem c hu

/-- Multiplication on the right by any element sends `powStep A S` into itself. -/
lemma mul_right_mem_powStep {A : Alg7 K} {S : Submodule K (V7 K)}
    {x : V7 K} (hx : x ∈ powStep A S) (y : V7 K) :
    A.mul x y ∈ powStep A S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro u ⟨a, ha, b, rfl⟩
    have h : A.mul (A.mul a b) y = A.mul a (A.mul b y) := A.mul_assoc a b y
    rw [h]
    exact mul_mem_powStep ha (A.mul b y)
  · rw [A.mul_zero_left]
    exact (powStep A S).zero_mem
  · intro u v _ _ hu hv
    rw [A.mul_add_left]
    exact (powStep A S).add_mem hu hv
  · intro c u _ hu
    rw [A.mul_smul_left]
    exact (powStep A S).smul_mem c hu

/-- The powers of `A` are descending from `A²` on: `A^{n+2} ⊆ A^{n+1}`. -/
lemma apow_succ_le (A : Alg7 K) : ∀ n : ℕ, apow A (n + 2) ≤ apow A (n + 1)
  | 0 => by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro z ⟨x, hx, y, rfl⟩
        exact mul_right_mem_A2 hx y
      · exact (A2 A).zero_mem
      · intro u v _ _ hu hv
        exact (A2 A).add_mem hu hv
      · intro c u _ hu
        exact (A2 A).smul_mem c hu
  | n + 1 => powStep_mono (apow_succ_le A n)

/-- Every power `apow A n` with `n ≥ 1` is contained in `A²`. -/
lemma apow_le_A2 (A : Alg7 K) : ∀ {n : ℕ}, 1 ≤ n → apow A n ≤ A2 A
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => le_rfl
  | n + 2, _ => le_trans (apow_succ_le A n)
      (apow_le_A2 A (Nat.succ_le_succ (Nat.zero_le n)))

/-- Products of `A²` with `A` lie in `A²`. -/
lemma mul_mem_A2_of_left {A : Alg7 K} {x : V7 K} (hx : x ∈ A2 A) (y : V7 K) :
    A.mul x y ∈ A2 A := mul_right_mem_A2 hx y

/-! ## Annihilators -/

/-- Left annihilator `Ann_l(A) = {a : aA = 0}`. -/
def AnnL (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {a : V7 K | ∀ b : V7 K, A.mul a b = 0}
  zero_mem' := by
    intro b
    exact A.mul_zero_left b
  add_mem' := by
    intro x y hx hy b
    rw [A.mul_add_left, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [A.mul_smul_left, hx b, smul_zero]

/-- Right annihilator `Ann_r(A) = {a : Aa = 0}`. -/
def AnnR (A : Alg7 K) : Submodule K (V7 K) where
  carrier := {a : V7 K | ∀ b : V7 K, A.mul b a = 0}
  zero_mem' := by
    intro b
    exact A.mul_zero_right b
  add_mem' := by
    intro x y hx hy b
    rw [A.mul_add_right, hx b, hy b, add_zero]
  smul_mem' := by
    intro c x hx b
    rw [A.mul_smul_right, hx b, smul_zero]

/-- The two-sided annihilator `Ann(A) = Ann_l(A) ∩ Ann_r(A)`. -/
def AnnA (A : Alg7 K) : Submodule K (V7 K) := AnnL A ⊓ AnnR A

@[simp]
lemma mem_AnnL {A : Alg7 K} {a : V7 K} :
    a ∈ AnnL A ↔ ∀ b : V7 K, A.mul a b = 0 := Iff.rfl

@[simp]
lemma mem_AnnR {A : Alg7 K} {a : V7 K} :
    a ∈ AnnR A ↔ ∀ b : V7 K, A.mul b a = 0 := Iff.rfl

@[simp]
lemma mem_AnnA {A : Alg7 K} {a : V7 K} :
    a ∈ AnnA A ↔ (∀ b : V7 K, A.mul a b = 0) ∧ (∀ b : V7 K, A.mul b a = 0) := by
  simp [AnnA]

/-- Every product with a left-annihilator element vanishes. -/
lemma mul_eq_zero_of_mem_AnnL {A : Alg7 K} {a : V7 K} (ha : a ∈ AnnL A) (b : V7 K) :
    A.mul a b = 0 := (mem_AnnL.mp ha) b

/-- Every product with a right-annihilator element vanishes. -/
lemma mul_eq_zero_of_mem_AnnR {A : Alg7 K} {a : V7 K} (ha : a ∈ AnnR A) (b : V7 K) :
    A.mul b a = 0 := (mem_AnnR.mp ha) b

/-! ## Nilpotence and the decomposition class -/

/-- `A` is nilpotent if some power `apow A n` is zero. -/
def IsNilpotentAlg (A : Alg7 K) : Prop := ∃ n : ℕ, apow A n = ⊥

/-- `A` is not nilpotent. -/
def IsNonNilpotentAlg (A : Alg7 K) : Prop := ¬ IsNilpotentAlg A

/-- Definition 1.1: `A` has `dim A² = 5` and admits decompositions
`A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` with `X₀ ≤ Ann_l(A)`, `Y₀ ≤ Ann_r(A)` and
`dim X₁ = dim Y₁ = 3`. -/
def InDecompClass (A : Alg7 K) : Prop :=
  Module.finrank K (A2 A) = 5 ∧
    ∃ X1 X0 Y1 Y0 : Submodule K (V7 K),
      IsCompl X1 X0 ∧ IsCompl Y1 Y0 ∧
        X0 ≤ AnnL A ∧ Y0 ≤ AnnR A ∧
        Module.finrank K X1 = 3 ∧ Module.finrank K Y1 = 3

/-! ## Isomorphism of `Alg7` models -/

/-- Two seven-dimensional algebras (with fixed bases) are isomorphic if there
is an invertible linear map preserving multiplication. -/
def IsIso (A B : Alg7 K) : Prop :=
  ∃ e : V7 K ≃ₗ[K] V7 K, ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)

lemma isIso_refl (A : Alg7 K) : IsIso A A :=
  ⟨LinearEquiv.refl K (V7 K), by intro x y; rfl⟩

lemma isIso_symm {A B : Alg7 K} (h : IsIso A B) : IsIso B A := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, ?_⟩
  intro x y
  have h' := he (e.symm x) (e.symm y)
  have h2 := congrArg e.symm h'.symm
  simpa using h2

lemma isIso_trans {A B C : Alg7 K} (hAB : IsIso A B) (hBC : IsIso B C) : IsIso A C := by
  rcases hAB with ⟨e, he⟩
  rcases hBC with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  intro x y
  change f (e (A.mul x y)) = C.mul (f (e x)) (f (e y))
  rw [he x y, hf (e x) (e y)]

/-! ## Isomorphism invariance of powers and annihilators -/

lemma powStep_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (S : Submodule K (V7 K)) :
    powStep B (S.map e.toLinearMap) = (powStep A S).map e.toLinearMap := by
  have hset : Submodule.span K {z : V7 K | ∃ x ∈ S.map e.toLinearMap,
        ∃ y : V7 K, z = B.mul x y} =
      Submodule.map e.toLinearMap
        (Submodule.span K {z : V7 K | ∃ x ∈ S, ∃ y : V7 K, z = A.mul x y}) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, y, rfl⟩
      rcases hx with ⟨x0, hx0, rfl⟩
      refine ⟨A.mul x0 (e.symm y), ⟨x0, hx0, e.symm y, rfl⟩, ?_⟩
      show e (A.mul x0 (e.symm y)) = B.mul (e x0) y
      simpa using he x0 (e.symm y)
    · rintro ⟨w, ⟨x, hx, y, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, e y, ?_⟩
      show e (A.mul x y) = B.mul (e x) (e y)
      exact he x y
  rw [powStep, powStep, hset]

lemma apow_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) (n : ℕ) :
    apow B n = (apow A n).map e.toLinearMap := by
  induction n with
  | zero => simp [apow]
  | succ n ih =>
      simp only [apow]
      rw [ih, powStep_map e he]

lemma A2_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    A2 B = (A2 A).map e.toLinearMap :=
  apow_map e he 1

lemma AnnL_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnL B = (AnnL A).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    intro y
    have h := congrArg e.symm (hx (e y))
    have hB : B.mul x (e y) = e (A.mul (e.symm x) y) := by
      simpa using (he (e.symm x) y).symm
    rw [hB] at h
    simpa using h
  · rintro ⟨a, ha, rfl⟩ y
    have h := ha (e.symm y)
    have hB : B.mul (e a) y = e (A.mul a (e.symm y)) := by
      simpa using (he a (e.symm y)).symm
    change B.mul (e a) y = 0
    rw [hB, h, map_zero]

lemma AnnR_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnR B = (AnnR A).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    intro y
    have h := congrArg e.symm (hx (e y))
    have hB : B.mul (e y) x = e (A.mul y (e.symm x)) := by
      simpa using (he y (e.symm x)).symm
    rw [hB] at h
    simpa using h
  · rintro ⟨a, ha, rfl⟩ y
    have h := ha (e.symm y)
    have hB : B.mul y (e a) = e (A.mul (e.symm y) a) := by
      simpa using (he (e.symm y) a).symm
    change B.mul y (e a) = 0
    rw [hB, h, map_zero]

lemma finrank_A2_eq_of_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (A2 A) = Module.finrank K (A2 B) := by
  rcases h with ⟨e, he⟩
  rw [A2_map e he, LinearEquiv.finrank_map_eq e (A2 A)]

lemma finrank_AnnL_eq_of_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (AnnL A) = Module.finrank K (AnnL B) := by
  rcases h with ⟨e, he⟩
  rw [AnnL_map e he, LinearEquiv.finrank_map_eq e (AnnL A)]

lemma finrank_AnnR_eq_of_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (AnnR A) = Module.finrank K (AnnR B) := by
  rcases h with ⟨e, he⟩
  rw [AnnR_map e he, LinearEquiv.finrank_map_eq e (AnnR A)]

lemma isNilpotentAlg_iff_of_iso {A B : Alg7 K} (h : IsIso A B) :
    IsNilpotentAlg A ↔ IsNilpotentAlg B := by
  rcases h with ⟨e, he⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [apow_map e he n, hn]
    exact Submodule.map_bot e.toLinearMap
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmap : (apow A n).map e.toLinearMap = ⊥ := by
      rw [← apow_map e he n, hn]
    apply le_antisymm ?_ bot_le
    intro x hx
    have hmem : e x ∈ (apow A n).map e.toLinearMap := ⟨x, hx, rfl⟩
    rw [hmap] at hmem
    have hx0 : e x = 0 := by simpa using hmem
    exact e.injective (by simpa using hx0)

lemma isNonNilpotentAlg_iff_of_iso {A B : Alg7 K} (h : IsIso A B) :
    IsNonNilpotentAlg A ↔ IsNonNilpotentAlg B := by
  simp only [IsNonNilpotentAlg, isNilpotentAlg_iff_of_iso h]

/-! ## Intrinsic rank-avoidance number `mAlg`

The tensor square `V7 K ⊗[K] V7 K` is identified with `Mat7 K` by
`matTensorEquiv`; tensor rank is matrix rank in this basis (as in the paper).
The invariant `mAlg A` is the maximal affine dimension of an affine subspace
of `ker μ_A` all of whose matrices have rank at least three. -/

/-- The multiplication map `A ⊗ A → A` of an `Alg7`. -/
noncomputable def mulTensorMap (A : Alg7 K) : V7 K ⊗[K] V7 K →ₗ[K] V7 K :=
  TensorProduct.lift A.mulBilin

@[simp]
lemma mulTensorMap_tmul (A : Alg7 K) (x y : V7 K) :
    mulTensorMap A (x ⊗ₜ[K] y) = A.mul x y := rfl

/-- The multiplication map in matrix coordinates: `M ↦ μ_A (matTensorEquiv⁻¹ M)`. -/
noncomputable def mulMatrixMap (A : Alg7 K) : Mat7 K →ₗ[K] V7 K :=
  (mulTensorMap A).comp (matTensorEquiv (K := K)).symm.toLinearMap

/-- An affine subspace `v + W` of `ker μ_A` on which every matrix has rank ≥ 3. -/
def AvoidsAlg (A : Alg7 K) (v : Mat7 K) (W : Submodule K (Mat7 K)) : Prop :=
  W ≤ LinearMap.ker (mulMatrixMap A) ∧ v ∈ LinearMap.ker (mulMatrixMap A) ∧
    ∀ w ∈ W, 3 ≤ Matrix.rank (v + w)

/-- Attainable affine dimensions of rank-at-least-three affine subspaces of `ker μ_A`. -/
noncomputable def mAlgSet (A : Alg7 K) : Set ℕ :=
  insert 0 {d : ℕ | ∃ (W : Submodule K (Mat7 K)) (v : Mat7 K),
    AvoidsAlg A v W ∧ Module.finrank K W = d}

lemma finrank_Mat7 : Module.finrank K (Mat7 K) = 49 := by
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin]
  norm_num

lemma finrank_V7 : Module.finrank K (V7 K) = 7 := by
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma mAlgSet_bddAbove (A : Alg7 K) : BddAbove (mAlgSet A) := by
  refine ⟨49, ?_⟩
  rintro d (rfl | ⟨W, v, -, rfl⟩)
  · norm_num
  · calc Module.finrank K W ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le W
      _ = 49 := finrank_Mat7

/-- The intrinsic affine rank-avoidance number `m(A)` of an `Alg7`. -/
noncomputable def mAlg (A : Alg7 K) : ℕ := sSup (mAlgSet A)

lemma le_mAlg {A : Alg7 K} {v : Mat7 K} {W : Submodule K (Mat7 K)}
    (h : AvoidsAlg A v W) : Module.finrank K W ≤ mAlg A := by
  apply le_csSup (mAlgSet_bddAbove A)
  exact Set.mem_insert_of_mem _ ⟨W, v, h, rfl⟩

lemma mAlg_le_of_forall {A : Alg7 K} {D : ℕ}
    (h : ∀ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsAlg A v W → Module.finrank K W ≤ D) : mAlg A ≤ D := by
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨W, v, hav, rfl⟩)
    · exact Nat.zero_le D
    · exact h v W hav

lemma mAlg_eq_of_bounds {A : Alg7 K} {n : ℕ}
    (hlow : ∃ v W, AvoidsAlg A v W ∧ Module.finrank K W = n)
    (hup : ∀ v W, AvoidsAlg A v W → Module.finrank K W ≤ n) :
    mAlg A = n := by
  apply le_antisymm
  · exact mAlg_le_of_forall hup
  · rcases hlow with ⟨v, W, hAW, hdim⟩
    rw [← hdim]
    exact le_mAlg hAW

/-! ## Invariance of `mAlg` under algebra isomorphisms -/

lemma mulTensorMap_congr {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y))
    (z : V7 K ⊗[K] V7 K) :
    mulTensorMap B (TensorProduct.congr e e z) = e (mulTensorMap A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      show B.mul (e x) (e y) = e (A.mul x y)
      exact (he x y).symm
  | add x y hx hy =>
      simp only [map_add, hx, hy]

lemma mAlg_le_of_iso {A B : Alg7 K} (h : IsIso A B) : mAlg A ≤ mAlg B := by
  rcases h with ⟨e, he⟩
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨W, v, ⟨hW, hv, hav⟩, rfl⟩)
    · exact Nat.zero_le _
    · let Φ : Mat7 K ≃ₗ[K] Mat7 K :=
        (matTensorEquiv (K := K)).symm.trans
          ((TensorProduct.congr e e).trans (matTensorEquiv (K := K)))
      have hker_iff : ∀ M : Mat7 K,
          mulMatrixMap B (Φ M) = e (mulMatrixMap A M) := by
        intro M
        change mulTensorMap B ((matTensorEquiv (K := K)).symm (Φ M)) =
          e (mulTensorMap A ((matTensorEquiv (K := K)).symm M))
        have hφM : (matTensorEquiv (K := K)).symm (Φ M) =
            TensorProduct.congr e e ((matTensorEquiv (K := K)).symm M) := by
          simp [Φ]
        rw [hφM]
        exact mulTensorMap_congr e he _
      have hAvoid : AvoidsAlg B (Φ v) (W.map Φ.toLinearMap) := by
        refine ⟨?_, ?_, ?_⟩
        · intro w hw
          rw [Submodule.mem_map] at hw
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          rw [LinearMap.mem_ker]
          change mulMatrixMap B (Φ w₀) = 0
          rw [hker_iff w₀]
          have hw0 := LinearMap.mem_ker.mp (hW hw₀)
          simp [hw0]
        · rw [LinearMap.mem_ker]
          change mulMatrixMap B (Φ v) = 0
          rw [hker_iff v]
          have hv0 := LinearMap.mem_ker.mp hv
          simp [hv0]
        · intro w hw
          rw [Submodule.mem_map] at hw
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          change 3 ≤ Matrix.rank (Φ v + Φ w₀)
          have hsum : Φ v + Φ w₀ = Φ (v + w₀) := (map_add Φ v w₀).symm
          rw [hsum]
          change 3 ≤ Matrix.rank (matTensorEquiv (K := K)
            (TensorProduct.congr e e ((matTensorEquiv (K := K)).symm (v + w₀))))
          rw [matTensorEquiv_congr_rank e (v + w₀)]
          exact hav w₀ hw₀
      have hdim : Module.finrank K (W.map Φ.toLinearMap) = Module.finrank K W :=
        LinearEquiv.finrank_map_eq Φ W
      calc Module.finrank K W
          = Module.finrank K (W.map Φ.toLinearMap) := hdim.symm
        _ ≤ mAlg B := le_mAlg hAvoid

lemma mAlg_eq_of_iso {A B : Alg7 K} (h : IsIso A B) : mAlg A = mAlg B :=
  le_antisymm (mAlg_le_of_iso h) (mAlg_le_of_iso (isIso_symm h))

end Zpd.Dim7
