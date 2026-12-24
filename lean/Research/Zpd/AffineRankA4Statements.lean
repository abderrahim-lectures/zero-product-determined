import Research.Zpd.AffineRankA4Defs
import Research.Zpd.AffineRankK3Data

/-!
# Faithful statement ledger for `zpd-affine-rank-a4.tex`

Every numbered theorem, proposition, corollary and lemma of the paper is
recorded here as a Lean `Prop`.  The statements use the paper's definitions
from `AuditDefs.lean`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

abbrev Mat7q (K : Type*) (q : ℕ) := Matrix (Fin 7) (Fin q) K

/-! ## General affine / rank predicates -/

/-- An affine subspace `S` is contained in a linear subspace `V`. -/
def AffContained {q : ℕ} (S : AffineSubspace K (Mat7q K q))
    (V : Submodule K (Mat7q K q)) : Prop :=
  ∀ A ∈ S, A ∈ V

/-- Codimension of an affine subspace `S` inside a linear space `V`. -/
noncomputable def AffCodim {q : ℕ} (V : Submodule K (Mat7q K q))
    (S : AffineSubspace K (Mat7q K q)) : ℕ :=
  Module.finrank K V - Module.finrank K S.direction

/-- `S` avoids matrices of rank at most two (every member has rank at least 3). -/
def AffAvoidsRankLe2 {q : ℕ} (S : AffineSubspace K (Mat7q K q)) : Prop :=
  ∀ A ∈ S, 3 ≤ A.rank

/-- An affine subspace of codimension `d` in `V`; also requires containment. -/
def HasAffineCodim {q : ℕ} (V : Submodule K (Mat7q K q)) (d : ℕ)
    (S : AffineSubspace K (Mat7q K q)) : Prop :=
  AffContained S V ∧ AffCodim V S = d

/-! ## Column-plane orthogonality for the pair dichotomy -/

/-- The orthogonality space `τ^⊥` inside `K^7`, using the standard dot product. -/
def vecPerp (τ : Submodule K (Fin 7 → K)) : Submodule K (Fin 7 → K) where
  carrier := {v | ∀ t ∈ τ, t ⬝ᵥ v = 0}
  add_mem' := by
    intro x y hx hy t ht
    simp [dotProduct_add, hx t ht, hy t ht]
  zero_mem' := by
    intro t ht
    simp
  smul_mem' := by
    intro a x hx t ht
    simp [dotProduct_smul, hx t ht]

/-- The column plane (column space) of `A` is not contained in `τ^⊥`. -/
def ColPlaneNotInPerp {q : ℕ} (A : Mat7q K q) (τ : Submodule K (Fin 7 → K)) : Prop :=
  ¬ LinearMap.range A.mulVecLin ≤ vecPerp τ

/-- Theorem `thm:pair-dichotomy` for one kernel block `K_i ⊂ M_{7×q}(K)`. -/
def PairDichotomy (q : ℕ) (Ki : Submodule K (Mat7q K q)) : Prop :=
  ∀ T : AffineSubspace K (Mat7q K q),
    AffContained T Ki → AffCodim Ki T = 2 →
    (0 : Mat7q K q) ∉ (T : Set (Mat7q K q)) →
    ∀ τ : Submodule K (Fin 7 → K), τ ≠ ⊥ →
      (∃ A ∈ T, A.rank ≤ 1) ∨
        (∃ A ∈ T, A.rank = 2 ∧ ColPlaneNotInPerp A τ)

/-- Theorem `thm:pair-dichotomy` (both `K_3` and `K_4`). -/
def Statement_pair_dichotomy : Prop :=
  PairDichotomy 4 (paperK3 (K := K)) ∧
    PairDichotomy 3 (paperK4 (K := K))

/-! ## Slice / border fiber definitions for `V_{K_3}` and `V_{K_4}` -/

/-- The border subspace `U` of `V_{K_4}`: matrices with first three columns zero. -/
def border4 : Submodule K (Mat77 K) where
  carrier := {M | ∀ i j : Fin 7, (j : ℕ) < 3 → M i j = 0}
  add_mem' := by
    intro A B hA hB i j hj
    simp [hA i j hj, hB i j hj]
  zero_mem' := by
    intro i j hj
    simp
  smul_mem' := by
    intro c A hA i j hj
    simp [hA i j hj]

/-- The border subspace `U` of `V_{K_3}`: matrices with first four columns zero. -/
def border3 : Submodule K (Mat77 K) where
  carrier := {M | ∀ i j : Fin 7, (j : ℕ) < 4 → M i j = 0}
  add_mem' := by
    intro A B hA hB i j hj
    simp [hA i j hj, hB i j hj]
  zero_mem' := by
    intro i j hj
    simp
  smul_mem' := by
    intro c A hA i j hj
    simp [hA i j hj]

lemma border4_le_VK4 : border4 (K := K) ≤ paperVK4 (K := K) := by
  intro M hM
  change M ∈ Zpd.A4Lower.VK4 (K := K)
  rw [Zpd.A4Lower.mem_VK4_iff]
  have h := hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h 0 0 (by decide)
  · exact h 1 0 (by decide)
  · exact h 2 0 (by decide)
  · exact h 3 0 (by decide)
  · have h40 := h 4 0 (by decide)
    have h51 := h 5 1 (by decide)
    have h62 := h 6 2 (by decide)
    simp [h40, h51, h62]

lemma border3_le_VK3 : border3 (K := K) ≤ paperVK3 (K := K) := by
  intro M hM
  change M ∈ Zpd.A4Lower.VK3 K
  rw [Zpd.A4Lower.mem_VK3_iff]
  have h := hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h 0 0 (by decide)
  · exact h 1 0 (by decide)
  · exact h 4 3 (by decide)
  · have h20 := h 2 0 (by decide)
    have h51 := h 5 1 (by decide)
    simp [h20, h51]
  · have h30 := h 3 0 (by decide)
    have h42 := h 4 2 (by decide)
    have h61 := h 6 1 (by decide)
    simp [h30, h42, h61]

/-- Inclusion of a subspace into a bigger subspace as a linear map. -/
def subIncl {M : Type*} [AddCommGroup M] [Module K M]
    {U V : Submodule K M} (h : U ≤ V) : U →ₗ[K] V where
  toFun x := ⟨x.1, h x.2⟩
  map_add' x y := by ext; rfl
  map_smul' a x := by ext; rfl

/-- The affine fibre `{A ∈ V : π(A) = b}` inside the ambient matrix space. -/
def FiberSet (V : Submodule K (Mat77 K)) (c : ℕ)
    (π : V →ₗ[K] (Fin c → K)) (b : Fin c → K) : Set (Mat77 K) :=
  {A | ∃ hA : A ∈ V, π ⟨A, hA⟩ = b}

/-- A set of matrices avoids rank at most two. -/
def AvoidsSetRankLe2 (S : Set (Mat77 K)) : Prop :=
  ∀ A ∈ S, 3 ≤ A.rank

/-- Data of a codimension-three avoiding fibre with `s = dim π(U)`. -/
def HasAvoidingCodimThreeS (V U : Submodule K (Mat77 K)) (hU : U ≤ V)
    (π : V →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K) (s : ℕ) : Prop :=
  Function.Surjective π ∧
    AvoidsSetRankLe2 (FiberSet V 3 π b) ∧
    Module.finrank K (LinearMap.range (π.comp (subIncl hU))) = s

/-- There is no codimension-three avoiding fibre with the given value of `s`. -/
def NoAvoidingCodimThreeS (V U : Submodule K (Mat77 K)) (hU : U ≤ V) (s : ℕ) : Prop :=
  ¬ ∃ (π : V →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K),
      HasAvoidingCodimThreeS V U hU π b s

/-- Proposition `prop:no-s2`. -/
def Statement_prop_no_s2 : Prop :=
  NoAvoidingCodimThreeS (paperVK3 (K := K)) (border3 (K := K)) border3_le_VK3 2 ∧
    NoAvoidingCodimThreeS (paperVK4 (K := K)) (border4 (K := K)) border4_le_VK4 2

/-- Theorem `thm:no-s1`. -/
def Statement_thm_no_s1 : Prop :=
  NoAvoidingCodimThreeS (paperVK3 (K := K)) (border3 (K := K)) border3_le_VK3 1 ∧
    NoAvoidingCodimThreeS (paperVK4 (K := K)) (border4 (K := K)) border4_le_VK4 1

/-- The slice set `T = {A ∈ K_i : b - π(A) ∈ W}` from Lemma `lem:slice-reduction`. -/
def SliceTset (V Ki : Submodule K (Mat77 K)) (hKi : Ki ≤ V)
    (π : V →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K)
    (W : Submodule K (Fin 3 → K)) : Set (Mat77 K) :=
  {A | ∃ hA : A ∈ Ki, b - π ⟨A, hKi hA⟩ ∈ W}

/-- Lemma `lem:slice-reduction` for one kernel block. -/
def SliceReductionStatement (V U Ki : Submodule K (Mat77 K))
    (hU : U ≤ V) (hKi : Ki ≤ V) : Prop :=
  ∀ (π : V →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K),
    Function.Surjective π →
    AvoidsSetRankLe2 (FiberSet V 3 π b) →
      let W : Submodule K (Fin 3 → K) := LinearMap.range (π.comp (subIncl hU))
      let s : ℕ := Module.finrank K W
      s ≤ 2 ∧ b ∉ W ∧
        ∃ T : AffineSubspace K (Mat77 K),
          (∀ A, A ∈ T ↔ A ∈ SliceTset V Ki hKi π b W) ∧
            AffContained T Ki ∧ AffCodim Ki T = 3 - s ∧
            (0 : Mat77 K) ∉ (T : Set (Mat77 K))

/-- The embedded `K_3` block inside `Mat77`. -/
noncomputable def block3 : Submodule K (Mat77 K) := Zpd.A4Lower.K3Block K

/-- The embedded `K_4` block inside `Mat77`. -/
noncomputable def block4 : Submodule K (Mat77 K) := Zpd.A4Lower.K4Block K

lemma block3_le_VK3 : block3 (K := K) ≤ paperVK3 (K := K) := by
  intro M hM
  have h := hM
  simp only [block3, Zpd.A4Lower.K3Block, Submodule.mem_inf] at h
  change M ∈ Zpd.A4Lower.VK3 K
  exact h.1

lemma block4_le_VK4 : block4 (K := K) ≤ paperVK4 (K := K) := by
  intro M hM
  have h := hM
  simp only [block4, Zpd.A4Lower.K4Block, Submodule.mem_inf] at h
  change M ∈ Zpd.A4Lower.VK4 (K := K)
  exact h.1

/-- Lemma `lem:slice-reduction`. -/
def Statement_lem_slice_reduction : Prop :=
  SliceReductionStatement (paperVK3 (K := K)) (border3 (K := K)) (block3 (K := K))
      border3_le_VK3 block3_le_VK3 ∧
    SliceReductionStatement (paperVK4 (K := K)) (border4 (K := K)) (block4 (K := K))
      border4_le_VK4 block4_le_VK4

/-! ## Theorem `thm:a4-s0` -/

/-- Theorem `thm:a4-s0`: every affine codimension-three subspace of `K_4`
contains a matrix of rank at most two. -/
def Statement_thm_a4_s0 : Prop :=
  ∀ T : AffineSubspace K (Mat73 K),
    AffContained T (paperK4 (K := K)) → AffCodim (paperK4 (K := K)) T = 3 →
      ∃ A ∈ T, A.rank ≤ 2

/-! ## Lemma `lem:rank-one-fibre` -/

/-- Linear independence of two linear forms. -/
def IndependentForms {M : Type*} [AddCommGroup M] [Module K M]
    (ℓ₁ ℓ₂ : M →ₗ[K] K) : Prop :=
  ∀ a b : K, a • ℓ₁ + b • ℓ₂ = 0 → a = 0 ∧ b = 0

/-- Lemma `lem:rank-one-fibre` for `U = M_{7×m}(K)`, `m ≥ 1`. -/
def Statement_lem_rank_one_fibre : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (ℓ₁ ℓ₂ : Matrix (Fin 7) (Fin m) K →ₗ[K] K),
      IndependentForms ℓ₁ ℓ₂ →
        ∀ t : Fin 2 → K,
          ∃ B : Matrix (Fin 7) (Fin m) K,
            B.rank = 1 ∧ ℓ₁ B = t 0 ∧ ℓ₂ B = t 1

/-! ## Lemma `lem:rank-one-bases` -/

/-- Coordinate map of `K_4` from the display in Definition `def:kernels`. -/
noncomputable def K4coord : Mat73 K →ₗ[K] (Fin 16 → K) where
  toFun M := ![M 4 0, M 5 0, M 6 0, M 0 1, M 1 1, M 2 1, M 3 1, M 4 1,
    M 5 1, M 6 1, M 0 2, M 1 2, M 2 2, M 3 2, M 4 2, M 5 2]
  map_add' M N := by ext k; fin_cases k <;> simp
  map_smul' c M := by ext k; fin_cases k <;> simp

/-- Coordinate map of `K_3` from the display in Definition `def:kernels`. -/
noncomputable def K3coord : Mat74 K →ₗ[K] (Fin 23 → K) where
  toFun M := ![M 0 1, M 0 2, M 0 3, M 1 1, M 1 2, M 1 3, M 2 0, M 2 1,
    M 2 2, M 2 3, M 3 0, M 3 1, M 3 2, M 3 3, M 4 0, M 4 1, M 4 2, M 5 0,
    M 5 2, M 5 3, M 6 0, M 6 2, M 6 3]
  map_add' M N := by ext k; fin_cases k <;> simp
  map_smul' c M := by ext k; fin_cases k <;> simp

/-- Matrix of coordinate vectors of a family `B : Fin n → ...`. -/
def coordMatrix {q n : ℕ} (coord : Mat7q K q →ₗ[K] (Fin n → K))
    (B : Fin n → Mat7q K q) : Matrix (Fin n) (Fin n) K :=
  fun i j => coord (B j) i

/-- Coordinate basis vectors in `K^4` and `K^7` for the `K_3` basis. -/
def e4v (j : Fin 4) : Fin 4 → K := Pi.single j 1

/-- The 23 matrices listed in `lem:rank-one-bases` for `K_3`: 20 coordinate
units and three rank-one matrices (definition from the K3 computation layer). -/
noncomputable def K3Basis : Fin 23 → Mat74 K :=
  ZpdAffineA3.K3Data.K3Basis (K := K)

/-- Lemma `lem:rank-one-bases`: spanning by rank-one matrices and the
coordinate determinants `-1` (K3) and `1` (K4). -/
def Statement_lem_rank_one_bases : Prop :=
  ((∀ k : Fin 23,
      K3Basis (K := K) k ∈ paperK3 (K := K) ∧
        (K3Basis (K := K) k).rank = 1) ∧
    Submodule.span K (Set.range (K3Basis (K := K))) = paperK3 (K := K) ∧
    (coordMatrix (K3coord (K := K)) (K3Basis (K := K))).det = -1) ∧
  ((∀ k : Fin 16,
      ZpdAffineRankA4.K4Basis (K := K) k ∈ paperK4 (K := K) ∧
        (ZpdAffineRankA4.K4Basis (K := K) k).rank = 1) ∧
    Submodule.span K (Set.range (ZpdAffineRankA4.K4Basis (K := K))) =
        paperK4 (K := K) ∧
    (coordMatrix (K4coord (K := K)) (ZpdAffineRankA4.K4Basis (K := K))).det = 1)

/-! ## Lemma `lem:outside-line` -/

/-- Proportionality of right factors in `K^4`. -/
def PropLine4 (w t : Fin 4 → K) : Prop := ∃ c : K, w = c • t

/-- Rank-one matrices in `K_3` whose right factor is not proportional to `v0`. -/
def RightFactorNotProp4 (v0 : Fin 4 → K) (M : Mat74 K) : Prop :=
  ∃ u : Fin 7 → K, ∃ v : Fin 4 → K,
    M = Matrix.vecMulVec u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ ¬ PropLine4 v v0

/-- The set of rank-one matrices in `K_3` with right factor outside `K v0`. -/
def rankOneOutsideK3 (v0 : Fin 4 → K) : Set (Mat74 K) :=
  {M | M ∈ paperK3 (K := K) ∧ RightFactorNotProp4 (K := K) v0 M}

/-- Its linear span. -/
noncomputable def outsideSpanK3 (v0 : Fin 4 → K) : Submodule K (Mat74 K) :=
  Submodule.span K (rankOneOutsideK3 (K := K) v0)

/-- Lemma `lem:outside-line` for `K_3` and `K_4`. -/
def Statement_lem_outside_line : Prop :=
  (∀ v0 : Fin 4 → K, v0 ≠ 0 →
      22 ≤ Module.finrank K (outsideSpanK3 (K := K) v0)) ∧
    (∀ v0 : Fin 3 → K, v0 ≠ 0 →
      15 ≤ Module.finrank K (ZpdAffineRankA4.outsideSpanK4 (K := K) v0))

/-! ## Lemmas `lem:rank-one-plane` and `lem:rank-one-two-space` -/

/-- Lemma `lem:rank-one-plane`, over an algebraic closure of `K`. -/
def Statement_lem_rank_one_plane : Prop :=
  let L := AlgebraicClosure K
  ∀ C : Submodule L (Matrix (Fin 3) (Fin 3) L),
    Module.finrank L C = 3 → (1 : Matrix (Fin 3) (Fin 3) L) ∈ C →
      ∃ ℓ : Submodule L (Fin 3 → L),
        (ℓ = ⊥ ∨ Module.finrank L ℓ = 2) ∧
        ∃ p : Fin 4 → Submodule L (Fin 3 → L),
          (∀ i, p i = ⊥ ∨ Module.finrank L (p i) = 1) ∧
          ∀ A ∈ C, A.rank ≤ 1 → A ≠ 0 →
            ∀ v : Fin 3 → L, v ≠ 0 →
              (∃ u : Fin 3 → L, A = Matrix.vecMulVec u v) →
                v ∈ ℓ ∨ ∃ i, v ∈ p i

/-- Linear map `a ↦ a u^T` from `K^4` to `M_{4×2}(K)`. -/
noncomputable def vecMulVecRight (u : Fin 2 → K) :
    (Fin 4 → K) →ₗ[K] Matrix (Fin 4) (Fin 2) K where
  toFun a := Matrix.vecMulVec a u
  map_add' a b := by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
  map_smul' c a := by ext i j; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring

/-- Linear map `u ↦ a u^T` from `K^2` to `M_{4×2}(K)`. -/
noncomputable def vecMulVecLeft (a : Fin 4 → K) :
    (Fin 2 → K) →ₗ[K] Matrix (Fin 4) (Fin 2) K where
  toFun u := Matrix.vecMulVec a u
  map_add' u v := by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
  map_smul' c u := by ext i j; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring

/-- `P_u = {a u^T : a ∈ K^4}`. -/
noncomputable def PLine2 (u : Fin 2 → K) : Submodule K (Matrix (Fin 4) (Fin 2) K) :=
  LinearMap.range (vecMulVecRight (K := K) u)

/-- `{a₀ u^T : u ∈ K^2}`. -/
noncomputable def PLineLeft2 (a0 : Fin 4 → K) : Submodule K (Matrix (Fin 4) (Fin 2) K) :=
  LinearMap.range (vecMulVecLeft (K := K) a0)

/-- Lemma `lem:rank-one-two-space`. -/
def Statement_lem_rank_one_two_space : Prop :=
  ∀ U : Submodule K (Matrix (Fin 4) (Fin 2) K),
    Module.finrank K U = 2 →
      (∀ u : Fin 2 → K, u ≠ 0 → U ⊓ PLine2 (K := K) u ≠ ⊥) →
        ∃ a0 : Fin 4 → K, a0 ≠ 0 ∧ U = PLineLeft2 (K := K) a0

/-! ## Lemma `lem:upper-41`, Corollary `cor:upper-41` -/

/-- No codimension-two avoiding affine subspace in a linear matrix space. -/
def NoCodim2Avoiding (V : Submodule K (Mat77 K)) : Prop :=
  ∀ S : AffineSubspace K (Mat77 K),
    AffContained S V → AffCodim V S = 2 → ¬ AffAvoidsRankLe2 S

/-- Lemma `lem:upper-41`. -/
def Statement_lem_upper_41 : Prop :=
  NoCodim2Avoiding (paperVK3 (K := K)) ∧
    NoCodim2Avoiding (paperVK4 (K := K))

/-- Corollary `cor:upper-41`. -/
def Statement_cor_upper_41 : Prop :=
  paperMA3 (K := K) ≤ 41 ∧ paperMA4 (K := K) ≤ 41

/-! ## Theorem `thm:main-a4` -/

/-- Theorem `thm:main-a4`, first part: over every field, `m(A_4)=40` and
`40 ≤ m(A_3) ≤ 41`. -/
def Statement_thm_main_a4 : Prop :=
  paperMA4 (K := K) = 40 ∧ 40 ≤ paperMA3 (K := K) ∧ paperMA3 (K := K) ≤ 41

/-- Theorem `thm:main-a4`, finite-field part: over `𝔽₂`, `m(A_3)=40`. -/
def Statement_thm_main_a3_F2 : Prop :=
  paperMA3 (K := ZMod 2) = 40

/-! ## General theorem `thm:affine-rank-bound` -/

/-- Maximum affine dimension of a family of `m × n` matrices of rank at least `s`. -/
noncomputable def maxAffineRankGe (K : Type*) [Field K] (m n s : ℕ) : ℕ :=
  sSup {d : ℕ |
    ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
      (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
        (∀ A ∈ S, s ≤ A.rank) ∧
        Module.finrank K S.direction = d}

/-- Theorem `thm:affine-rank-bound` (Rubei's affine rank bound). -/
def Statement_thm_affine_rank_bound : Prop :=
  ∀ (m n s : ℕ), s ≤ min m n →
    maxAffineRankGe K m n s = m * n - s * (s + 1) / 2

/-! ## Lemmas `lem:affine-fibre` and `lem:lower` -/

/-- Dimension of `A²` for a seven-dimensional structure-constant algebra. -/
noncomputable def dimSq (A : StructAlgebra K 7) : ℕ :=
  Module.finrank K (LinearMap.range A.mulMatLinear)

/-- Lemma `lem:affine-fibre` in the exact algebra-kernel setting of the paper. -/
def Statement_lem_affine_fibre : Prop :=
  ∀ (A : StructAlgebra K 7), dimSq A = 5 →
    ∀ (c : ℕ) (π : A.kerMuMat →ₗ[K] (Fin c → K)) (b : Fin c → K),
      Function.Surjective π →
        let X : Set A.kerMuMat := {x | (x : Mat77 K).rank ≤ 2}
        {v : A.kerMuMat | π v = b} ∩ X = ∅ ↔
          b ≠ 0 ∧ b ∉ π '' X

/-- A `d`-dimensional affine subspace of `V` avoiding rank at most two. -/
def HasAvoidingFlat77 (V : Submodule K (Mat77 K)) (d : ℕ) : Prop :=
  ∃ S : AffineSubspace K (Mat77 K),
    AffContained S V ∧ (↑S : Set (Mat77 K)).Nonempty ∧
      Module.finrank K S.direction = d ∧ AffAvoidsRankLe2 S

/-- Lemma `lem:lower`. -/
def Statement_lem_lower : Prop :=
  HasAvoidingFlat77 (paperVK3 (K := K)) 40 ∧
    HasAvoidingFlat77 (paperVK4 (K := K)) 40

end ZpdPaperAudit
