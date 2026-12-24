import Mathlib
import Research.Zpd.Foundation

open scoped Matrix

namespace ZpdPaper

/-! ## Concrete matrix model for 7-dimensional algebras with a 3×3 kernel block -/

abbrev Mat3 (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K

variable {K : Type*} [Field K]

/-- Restriction of a 7×7 matrix to its top-left 3×3 block. -/
def topLeft : Mat7 K →ₗ[K] Mat3 K where
  toFun M := M.submatrix (Fin.castLE (by norm_num : 3 ≤ 7)) (Fin.castLE (by norm_num : 3 ≤ 7))
  map_add' := by intro M N; ext i j; rfl
  map_smul' := by intro c M; ext i j; rfl

@[simp] lemma topLeft_apply (M : Mat7 K) (i j : Fin 3) :
    topLeft M i j = M (Fin.castLE (by norm_num : 3 ≤ 7) i)
                     (Fin.castLE (by norm_num : 3 ≤ 7) j) := rfl

/-- The space `V_𝒦` of 7×7 matrices whose top-left 3×3 block lies in `𝒦`. -/
def VK (𝒦 : Submodule K (Mat3 K)) : Submodule K (Mat7 K) := 𝒦.comap topLeft

@[simp] lemma mem_VK {𝒦 : Submodule K (Mat3 K)} {M : Mat7 K} :
    M ∈ VK 𝒦 ↔ topLeft M ∈ 𝒦 := Iff.rfl

/-- Matrix rank at least 3. -/
def RankAtLeast3 (M : Mat7 K) : Prop := 3 ≤ M.rank

/-- Affine subspace `v + W` contained in `V_𝒦` on which every matrix has rank at least 3. -/
def Avoids (𝒦 : Submodule K (Mat3 K)) (v : Mat7 K) (W : Submodule K (Mat7 K)) : Prop :=
  W ≤ VK 𝒦 ∧ ∀ w ∈ W, RankAtLeast3 (v + w)

/-- `m(𝒦)`: maximal affine dimension of an affine subspace of `V_𝒦` avoiding rank ≤ 2. -/
noncomputable def m (𝒦 : Submodule K (Mat3 K)) : ℕ :=
  sSup (insert 0 {d : ℕ | ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
    W ≤ VK 𝒦 ∧ (∀ w ∈ W, RankAtLeast3 (v + w)) ∧ Module.finrank K W = d})

lemma finrank_Mat7 : Module.finrank K (Mat7 K) = 49 := by
  rw [Module.finrank_matrix]
  simp

lemma finrank_Mat3 : Module.finrank K (Mat3 K) = 9 := by
  rw [Module.finrank_matrix]
  simp

lemma mem_m_set_bound {𝒦 : Submodule K (Mat3 K)} {d : ℕ}
    (hd : ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      W ≤ VK 𝒦 ∧ (∀ w ∈ W, RankAtLeast3 (v + w)) ∧ Module.finrank K W = d) :
    d ≤ 49 := by
  rcases hd with ⟨v, W, -, -, rfl⟩
  calc Module.finrank K W ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le W
    _ = 49 := finrank_Mat7

lemma bddAbove_m_set (𝒦 : Submodule K (Mat3 K)) :
    BddAbove (insert 0 {d : ℕ | ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      W ≤ VK 𝒦 ∧ (∀ w ∈ W, RankAtLeast3 (v + w)) ∧ Module.finrank K W = d}) := by
  refine ⟨49, ?_⟩
  rintro d (rfl | hd)
  · norm_num
  · exact mem_m_set_bound hd

lemma le_m {𝒦 : Submodule K (Mat3 K)} {v : Mat7 K} {W : Submodule K (Mat7 K)}
    (hW : W ≤ VK 𝒦) (hrank : ∀ w ∈ W, RankAtLeast3 (v + w)) :
    Module.finrank K W ≤ m 𝒦 := by
  apply le_csSup (bddAbove_m_set 𝒦)
  exact Set.mem_insert_of_mem _ ⟨v, W, hW, hrank, rfl⟩

lemma m_le_of_forall {𝒦 : Submodule K (Mat3 K)} {D : ℕ}
    (h : ∀ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      W ≤ VK 𝒦 → (∀ w ∈ W, RankAtLeast3 (v + w)) → Module.finrank K W ≤ D) :
    m 𝒦 ≤ D := by
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨v, W, hW, hrank, rfl⟩)
    · exact Nat.zero_le D
    · exact h v W hW hrank

/-- Transpose map on a 3×3 submodule. -/
def transposeSub (𝒦 : Submodule K (Mat3 K)) : Submodule K (Mat3 K) :=
  𝒦.map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap

lemma mem_transposeSub {𝒦 : Submodule K (Mat3 K)} {M : Mat3 K} :
    M ∈ transposeSub 𝒦 ↔ Mᵀ ∈ 𝒦 := by
  constructor
  · rintro ⟨N, hN, hNM⟩
    have hMN : Mᵀ = N := by
      have hNM' : Nᵀ = M := by simpa using hNM
      rw [← hNM']; simp
    simpa [hMN] using hN
  · intro hM
    exact ⟨Mᵀ, hM, by simp⟩

/-! ## Coordinate functionals and the five kernel normal forms -/

/-- Evaluation of a matrix entry as a linear functional. -/
def entryLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun M := M i j
  map_add' := by intro A B; rfl
  map_smul' := by intro c A; rfl

@[simp] lemma entryLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) K) :
    entryLM (K := K) i j M = M i j := rfl

/-- Evaluation of all entries indexed by a finite set of positions. -/
noncomputable def entryProj {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) K →ₗ[K] (Z → K) :=
  LinearMap.pi (fun p : Z => entryLM (K := K) p.1.1 p.1.2)

@[simp] lemma entryProj_apply {n : ℕ} (Z : Finset (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) K) (p : Z) :
    entryProj (K := K) Z M p = M p.1.1 p.1.2 := rfl

lemma entryProj_surjective {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    Function.Surjective (entryProj (K := K) Z) := by
  intro f
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (fun i j => if h : (i, j) ∈ Z then f ⟨(i, j), h⟩ else 0)
  refine ⟨M, ?_⟩
  ext p
  simp [M, p.2]

lemma mem_ker_entryProj {n : ℕ} {Z : Finset (Fin n × Fin n)}
    {M : Matrix (Fin n) (Fin n) K} :
    M ∈ LinearMap.ker (entryProj (K := K) Z) ↔ ∀ p ∈ Z, M p.1 p.2 = 0 := by
  constructor
  · intro h p hp
    have := congrFun (LinearMap.mem_ker.mp h) ⟨p, hp⟩
    simpa using this
  · intro h
    apply LinearMap.mem_ker.mpr
    ext p
    simpa using h p.1 p.2

lemma finrank_ker_entryProj {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    Module.finrank K (LinearMap.ker (entryProj (K := K) Z)) = n * n - Z.card := by
  have hrange : LinearMap.range (entryProj (K := K) Z) = ⊤ :=
    LinearMap.range_eq_top.mpr (entryProj_surjective Z)
  have hrn := LinearMap.finrank_range_add_finrank_ker (entryProj (K := K) Z)
  rw [hrange] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Z → K)) = Z.card := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hM : Module.finrank K (Matrix (Fin n) (Fin n) K) = n * n := by
    rw [Module.finrank_matrix]
    simp
  rw [htop, hM] at hrn
  omega

/-- The coordinate subspace of `M₃(K)` vanishing on a finite set of positions. -/
noncomputable def coordSub {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (entryProj (K := K) Z)

lemma coordSub_entry_eq_zero {n : ℕ} {Z : Finset (Fin n × Fin n)}
    {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ coordSub (K := K) Z) {p : Fin n × Fin n} (hp : p ∈ Z) : M p.1 p.2 = 0 :=
  (mem_ker_entryProj.mp hM) p hp

lemma coordSub_finrank (Z : Finset (Fin 3 × Fin 3)) :
    Module.finrank K (coordSub (K := K) Z) = 9 - Z.card := by
  rw [coordSub]
  exact finrank_ker_entryProj (K := K) Z

def ZKA : Finset (Fin 3 × Fin 3) := {(0,0),(0,1),(0,2),(1,0),(2,0)}
def ZKAp : Finset (Fin 3 × Fin 3) := {(0,0),(0,1),(1,0),(1,1),(2,0)}
def ZKB : Finset (Fin 3 × Fin 3) := {(0,0),(1,1),(1,2),(2,1),(2,2)}

/-- `K_A`: only the bottom-right 2×2 block may be nonzero. -/
noncomputable def KA : Submodule K (Mat3 K) := coordSub (K := K) ZKA
/-- `K_A'`: positions `(1,3),(2,3),(3,2),(3,3)` (1-indexed). -/
noncomputable def KAp : Submodule K (Mat3 K) := coordSub (K := K) ZKAp
/-- `K_A'' = K_A'ᵀ`. -/
noncomputable def KApp : Submodule K (Mat3 K) := transposeSub KAp
/-- `K_B`: support on `(1,2),(1,3),(2,1),(3,1)`. -/
noncomputable def KB : Submodule K (Mat3 K) := coordSub (K := K) ZKB

/-- The five linear equations defining `K_C`. -/
noncomputable def ΦC : Mat3 K →ₗ[K] (Fin 5 → K) where
  toFun M := ![M 0 0, M 0 2, M 2 0, M 2 2, M 0 1 - M 1 0]
  map_add' := by
    intro A B
    ext t
    fin_cases t <;> simp [Matrix.add_apply] <;> ring
  map_smul' := by
    intro c A
    ext t
    fin_cases t <;> simp [Matrix.smul_apply] <;> ring

/-- `K_C`: symmetric form with `a` off-diagonal and `b,c,d` on the last row/column. -/
noncomputable def KC : Submodule K (Mat3 K) := LinearMap.ker (ΦC (K := K))

lemma ΦC_surjective : Function.Surjective (ΦC (K := K)) := by
  intro f
  let M : Mat3 K := Matrix.of (fun i j =>
    if (i, j) = (0, 0) then f 0 else
    if (i, j) = (0, 2) then f 1 else
    if (i, j) = (2, 0) then f 2 else
    if (i, j) = (2, 2) then f 3 else
    if (i, j) = (0, 1) then f 4 else 0)
  refine ⟨M, ?_⟩
  ext t
  fin_cases t <;> simp [ΦC, M]

lemma finrank_KC : Module.finrank K (KC (K := K)) = 4 := by
  have hrange : LinearMap.range (ΦC (K := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr ΦC_surjective
  have hrn := LinearMap.finrank_range_add_finrank_ker (ΦC (K := K))
  rw [hrange] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Fin 5 → K)) = 5 := by
    simp
  have hM : Module.finrank K (Mat3 K) = 9 := finrank_Mat3 (K := K)
  rw [htop, hM] at hrn
  change Module.finrank K (LinearMap.ker (ΦC (K := K))) = 4
  omega

/-- Membership in `K_C` gives the structural zero and symmetry relations. -/
lemma KC_props {M : Mat3 K} (hM : M ∈ KC (K := K)) :
    M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 0 1 = M 1 0 := by
  have h := LinearMap.mem_ker.mp hM
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp [ΦC] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, sub_eq_zero.mp h4⟩

lemma coordSub_finrank_KA : Module.finrank K (KA (K := K)) = 4 := by
  have h : ZKA.card = 5 := by decide
  rw [KA, coordSub_finrank, h]

lemma coordSub_finrank_KAp : Module.finrank K (KAp (K := K)) = 4 := by
  have h : ZKAp.card = 5 := by decide
  rw [KAp, coordSub_finrank, h]

lemma coordSub_finrank_KB : Module.finrank K (KB (K := K)) = 4 := by
  have h : ZKB.card = 5 := by decide
  rw [KB, coordSub_finrank, h]


/-- Affine-fibre criterion (lem:affine-fibre). -/
lemma affine_fibre_criterion {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (X : Set V) (h0 : (0 : V) ∈ X)
    (π : V →ₗ[K] W) (b : W) :
    ({v : V | π v = b} ∩ X = ∅) ↔ b ≠ 0 ∧ b ∉ π '' X := by
  constructor
  · intro hdisj
    have hb : b ≠ 0 := by
      intro hb0
      have : (0 : V) ∈ ({v : V | π v = b} ∩ X) := by
        refine ⟨?_, h0⟩
        simp [hb0]
      rw [hdisj] at this
      exact this
    refine ⟨hb, ?_⟩
    rintro ⟨x, hx, hxb⟩
    have : x ∈ ({v : V | π v = b} ∩ X) := ⟨hxb, hx⟩
    rw [hdisj] at this
    exact this
  · rintro ⟨hb, hbX⟩
    ext v
    constructor
    · rintro ⟨hvπ, hvX⟩
      exact hbX ⟨v, hvX, hvπ⟩
    · simp

lemma topLeft_transpose (M : Mat7 K) (i j : Fin 3) :
    topLeft (Mᵀ) i j = (topLeft M)ᵀ i j := by
  simp [topLeft]

lemma mem_VK_transposeSub_iff (𝒦 : Submodule K (Mat3 K)) (M : Mat7 K) :
    M ∈ VK (transposeSub 𝒦) ↔ Mᵀ ∈ VK 𝒦 := by
  have h : topLeft (Mᵀ) = (topLeft M)ᵀ := by ext i j; simp [topLeft]
  simp only [mem_VK]
  rw [h]
  exact mem_transposeSub

/-- Transpose invariance of `m` (second part of lem:left-right). -/
theorem m_transpose (𝒦 : Submodule K (Mat3 K)) : m (transposeSub 𝒦) = m 𝒦 := by
  have key : ∀ (𝒦₁ 𝒦₂ : Submodule K (Mat3 K)),
      (∀ M : Mat7 K, M ∈ VK 𝒦₁ ↔ Mᵀ ∈ VK 𝒦₂) → m 𝒦₁ ≤ m 𝒦₂ := by
    intro 𝒦₁ 𝒦₂ hmem
    apply m_le_of_forall
    intro v W hW hrank
    let tr7 : Mat7 K ≃ₗ[K] Mat7 K := Matrix.transposeLinearEquiv (Fin 7) (Fin 7) K K
    let Wt : Submodule K (Mat7 K) := W.map tr7.toLinearMap
    have hWt : Wt ≤ VK 𝒦₂ := by
      intro M hM
      rcases hM with ⟨N, hN, hMN⟩
      have hNmem : N ∈ VK 𝒦₁ := hW hN
      have hNt : (tr7 N) ∈ VK 𝒦₂ := by
        change Nᵀ ∈ VK 𝒦₂
        exact (hmem N).mp hNmem
      have hMN' : M = tr7 N := hMN.symm
      rw [hMN']
      exact hNt
    have hrankt : ∀ w ∈ Wt, RankAtLeast3 (vᵀ + w) := by
      intro w hw
      rcases hw with ⟨u, hu, hwu⟩
      have hvu : 3 ≤ (v + u).rank := hrank u hu
      have htr : (tr7 u : Mat7 K) = uᵀ := by simp [tr7]
      have hwt : w = uᵀ := hwu.symm.trans htr
      rw [hwt]
      have hsum : vᵀ + uᵀ = (v + u)ᵀ := by simp
      rw [hsum]
      show 3 ≤ ((v + u)ᵀ).rank
      rw [Matrix.rank_transpose]
      exact hvu
    have hfr : Module.finrank K Wt = Module.finrank K W := by
      let e : W ≃ₗ[K] Wt :=
        { toFun := fun u => ⟨tr7 u, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun w => ⟨tr7 w.1, by
            rcases w.2 with ⟨u, hu, huw⟩
            have : w.1 = tr7 u := by simpa using huw.symm
            rw [this]
            have : tr7 (tr7 u) = u := by simp [tr7]
            rw [this]
            exact hu⟩
          map_add' := by intro a b; ext; simp
          map_smul' := by intro c a; ext; simp
          left_inv := by intro u; ext; simp [tr7]
          right_inv := by intro w; ext; simp [tr7] }
      exact e.finrank_eq.symm
    rw [← hfr]
    exact le_m hWt hrankt
  have h1 : m (transposeSub 𝒦) ≤ m 𝒦 := by
    apply key (transposeSub 𝒦) 𝒦
    intro M
    exact mem_VK_transposeSub_iff 𝒦 M
  have h2 : m 𝒦 ≤ m (transposeSub 𝒦) := by
    apply key 𝒦 (transposeSub 𝒦)
    intro M
    rw [mem_VK_transposeSub_iff]
    simp
  exact le_antisymm h1 h2


/-- Zero-padding a 3×3 matrix to a 7×7 matrix. -/
noncomputable def extend3 (A : Mat3 K) : Mat7 K :=
  Matrix.of (fun i j => if h : i.val < 3 ∧ j.val < 3 then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0)

lemma topLeft_extend3 (A : Mat3 K) : topLeft (extend3 (K := K) A) = A := by
  ext i j
  simp [topLeft, extend3, i.isLt, j.isLt]

lemma topLeft_surjective : Function.Surjective (topLeft (K := K)) := by
  intro A
  exact ⟨extend3 A, topLeft_extend3 A⟩

lemma finrank_ker_topLeft :
    Module.finrank K (LinearMap.ker (topLeft (K := K))) = 40 := by
  have hrange : LinearMap.range (topLeft (K := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr topLeft_surjective
  have hrn := LinearMap.finrank_range_add_finrank_ker (topLeft (K := K))
  rw [hrange] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Mat3 K)) = 9 := by
    simp [finrank_Mat3]
  rw [htop, finrank_Mat7] at hrn
  omega

/-- The dimension of `V_𝒦` is `40 + dim 𝒦`. -/
lemma finrank_VK (𝒦 : Submodule K (Mat3 K)) :
    Module.finrank K (VK 𝒦) = 40 + Module.finrank K 𝒦 := by
  let g : VK 𝒦 →ₗ[K] Mat3 K := (topLeft (K := K)).comp (VK 𝒦).subtype
  have hrange : LinearMap.range g = 𝒦 := by
    ext A
    constructor
    · rintro ⟨x, hx⟩
      have hx' : g x = A := hx
      change topLeft x.1 = A at hx'
      rw [← hx']
      exact x.2
    · intro hA
      refine ⟨⟨extend3 A, ?_⟩, ?_⟩
      · change topLeft (extend3 A) ∈ 𝒦
        rw [topLeft_extend3]
        exact hA
      · change topLeft (extend3 A) = A
        exact topLeft_extend3 A
  have hker : Module.finrank K (LinearMap.ker g) =
      Module.finrank K (LinearMap.ker (topLeft (K := K))) := by
    let e : LinearMap.ker g ≃ₗ[K] LinearMap.ker (topLeft (K := K)) :=
      { toFun := fun x => ⟨x.1.1, by
          have hx := LinearMap.mem_ker.mp x.2
          change topLeft x.1.1 = 0 at hx
          exact hx⟩
        invFun := fun y => ⟨⟨y.1, by
          change topLeft y.1 ∈ 𝒦
          have hy := LinearMap.mem_ker.mp y.2
          rw [hy]
          exact Submodule.zero_mem _⟩, by
          change topLeft y.1 = 0
          exact LinearMap.mem_ker.mp y.2⟩
        map_add' := by intro a b; ext; rfl
        map_smul' := by intro c a; ext; rfl
        left_inv := by intro x; ext; rfl
        right_inv := by intro y; ext; rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker, finrank_ker_topLeft] at hrn
  omega

/-- The affine subspace defined by `c` linear equations on `V_𝒦`. -/
noncomputable def Wfix {c : ℕ} (𝒦 : Submodule K (Mat3 K))
    (Φ : Mat7 K →ₗ[K] (Fin c → K)) : Submodule K (Mat7 K) :=
  VK 𝒦 ⊓ LinearMap.ker Φ

lemma finrank_Wfix {c : ℕ} {𝒦 : Submodule K (Mat3 K)}
    (hK : Module.finrank K 𝒦 = 4)
    (Φ : Mat7 K →ₗ[K] (Fin c → K))
    (hsurj : ∀ f : Fin c → K, ∃ M ∈ VK 𝒦, Φ M = f) :
    Module.finrank K (Wfix 𝒦 Φ) = 44 - c := by
  let g : VK 𝒦 →ₗ[K] (Fin c → K) := Φ.comp (VK 𝒦).subtype
  have hrange : LinearMap.range g = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro f
    rcases hsurj f with ⟨M, hM, hΦ⟩
    exact ⟨⟨M, hM⟩, hΦ⟩
  have hker : Module.finrank K (LinearMap.ker g) =
      Module.finrank K (Wfix 𝒦 Φ) := by
    let e : LinearMap.ker g ≃ₗ[K] Wfix 𝒦 Φ :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, by
          change Φ x.1.1 = 0
          exact LinearMap.mem_ker.mp x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
          change Φ y.1 = 0
          exact LinearMap.mem_ker.mp y.2.2⟩
        map_add' := by intro a b; ext; rfl
        map_smul' := by intro c a; ext; rfl
        left_inv := by intro x; ext; rfl
        right_inv := by intro y; ext; rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker] at hrn
  have htop : Module.finrank K (⊤ : Submodule K (Fin c → K)) = c := by
    simp [Module.finrank_fin_fun]
  rw [htop] at hrn
  have hVK : Module.finrank K (VK 𝒦) = 44 := by
    rw [finrank_VK, hK]
  rw [hVK] at hrn
  omega



/-! ## Coordinate maps and basic matrix-unit lemmas -/

/-- Projection to a list of matrix entries. -/
noncomputable def coordMap7 {c : ℕ} (p : Fin c → Fin 7 × Fin 7) :
    Mat7 K →ₗ[K] (Fin c → K) :=
  LinearMap.pi (fun t : Fin c => entryLM (K := K) (p t).1 (p t).2)

@[simp] lemma coordMap7_apply {c : ℕ} (p : Fin c → Fin 7 × Fin 7)
    (M : Mat7 K) (t : Fin c) :
    coordMap7 (K := K) p M t = M (p t).1 (p t).2 := rfl

lemma single_mem_coordSub {n : ℕ} {Z : Finset (Fin n × Fin n)}
    {i j : Fin n} {a : K} (h : (i, j) ∉ Z) :
    Matrix.single i j a ∈ coordSub (K := K) Z := by
  rw [coordSub]
  apply (mem_ker_entryProj (K := K) (Z := Z)).mpr
  intro p hp
  have hne : (i, j) ≠ p := fun hpq => h (hpq ▸ hp)
  rw [Matrix.single_apply]
  by_cases hc : i = p.1 ∧ j = p.2
  · exfalso
    have hpij : p = (i, j) := Prod.ext hc.1.symm hc.2.symm
    rw [hpij] at hp
    exact h hp
  · simp [hc]

lemma topLeft_single_of_lt (i j : Fin 7) (hi : i.val < 3) (hj : j.val < 3) (a : K) :
    topLeft (K := K) (Matrix.single i j a) =
      Matrix.single (⟨i.val, hi⟩ : Fin 3) (⟨j.val, hj⟩ : Fin 3) a := by
  ext u v
  simp [topLeft_apply, Matrix.single_apply, Fin.ext_iff]

lemma topLeft_single_of_border (i j : Fin 7)
    (h : ¬(i.val < 3 ∧ j.val < 3)) (a : K) :
    topLeft (K := K) (Matrix.single i j a) = 0 := by
  ext u v
  rw [topLeft_apply, Matrix.single_apply, Matrix.zero_apply]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  constructor
  · rw [h1]; exact u.isLt
  · rw [h2]; exact v.isLt

lemma single_mem_VK_left (𝒦 : Submodule K (Mat3 K)) {i j : Fin 7} {a : K}
    (h : topLeft (K := K) (Matrix.single i j a) ∈ 𝒦) :
    Matrix.single i j a ∈ VK 𝒦 := h

/-- A 3×3 submatrix with nonzero determinant forces matrix rank at least 3. -/
lemma rankAtLeast3_of_det_ne_zero (M : Mat7 K) (r c : Fin 3 → Fin 7)
    (h : (M.submatrix r c).det ≠ 0) : RankAtLeast3 M := by
  have hrank : (M.submatrix r c).rank = 3 := by
    have := Matrix.rank_of_det_ne_zero h
    simpa using this
  have hle : (M.submatrix r c).rank ≤ M.rank := Matrix.rank_submatrix_le_of_finite_height M r c
  unfold RankAtLeast3
  omega

/-- A matrix with at most two nonzero entries has rank at most two. -/
lemma rank_le_two_of_support_card_le_two (M : Mat7 K) (s : Finset (Fin 7))
    (hs : ∀ i j, M i j ≠ 0 → i ∈ s) (hcard : s.card ≤ 2) : M.rank ≤ 2 := by
  have hrow : Function.support M.row ⊆ (s : Set (Fin 7)) := by
    intro i hi
    simp only [Function.mem_support] at hi
    -- M.row i ≠ 0 means some entry in row i nonzero
    by_contra hnot
    apply hi
    ext j
    by_contra hne
    exact hnot (hs i j hne)
  have := Matrix.rank_le_card_of_support_subset M s hrow
  omega

/-! ## Lower bounds (lem:lower-A, lem:lower-Ap, lem:lower-B, lem:lower-C) -/

noncomputable def pKA : Fin 3 → Fin 7 × Fin 7 := ![(0, 3), (1, 1), (3, 0)]
noncomputable def ΦKA : Mat7 K →ₗ[K] (Fin 3 → K) := coordMap7 (K := K) pKA
noncomputable def vKA : Mat7 K :=
  Matrix.single 0 3 (1 : K) + Matrix.single 1 1 1 + Matrix.single 3 0 1

lemma vKA_mem : vKA (K := K) ∈ VK (KA (K := K)) := by
  unfold vKA
  have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
    apply single_mem_VK_left
    rw [topLeft_single_of_border]
    · exact Submodule.zero_mem _
    · norm_num
  have h1 : Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
    apply single_mem_VK_left
    rw [topLeft_single_of_lt _ _ (by norm_num) (by norm_num)]
    apply single_mem_coordSub
    decide
  have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
    apply single_mem_VK_left
    rw [topLeft_single_of_border]
    · exact Submodule.zero_mem _
    · norm_num
  exact (VK (KA (K := K))).add_mem ((VK (KA (K := K))).add_mem h0 h1) h2

lemma ΦKA_surj : ∀ f : Fin 3 → K, ∃ M ∈ VK (KA (K := K)), ΦKA (K := K) M = f := by
  intro f
  let M : Mat7 K := f 0 • Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K)
    + f 1 • Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K)
    + f 2 • Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K)
  have hM : M ∈ VK (KA (K := K)) := by
    have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
      apply single_mem_VK_left
      rw [topLeft_single_of_border]
      · exact Submodule.zero_mem _
      · norm_num
    have h1 : Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
      apply single_mem_VK_left
      rw [topLeft_single_of_lt _ _ (by norm_num) (by norm_num)]
      apply single_mem_coordSub
      decide
    have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KA (K := K)) := by
      apply single_mem_VK_left
      rw [topLeft_single_of_border]
      · exact Submodule.zero_mem _
      · norm_num
    exact (VK (KA (K := K))).add_mem
      ((VK (KA (K := K))).add_mem (Submodule.smul_mem _ (f 0) h0)
        (Submodule.smul_mem _ (f 1) h1)) (Submodule.smul_mem _ (f 2) h2)
  refine ⟨M, hM, ?_⟩
  ext t
  fin_cases t <;> simp [ΦKA, coordMap7, pKA, M, Matrix.single_apply]

/-- lem:lower-A: `V_{K_A}` contains a 41-dimensional affine space of rank ≥ 3. -/
theorem lower_A :
    ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      W ≤ VK (KA (K := K)) ∧ (∀ w ∈ W, RankAtLeast3 (v + w)) ∧
        Module.finrank K W = 41 := by
  refine ⟨vKA, Wfix (KA (K := K)) (ΦKA (K := K)), ?_, ?_, ?_⟩
  · exact inf_le_left
  · intro w hw
    have hwVK : w ∈ VK (KA (K := K)) := hw.1
    have hwΦ : ΦKA (K := K) w = 0 := LinearMap.mem_ker.mp hw.2
    let M : Mat7 K := vKA + w
    have hMVK : M ∈ VK (KA (K := K)) := by
      exact (VK (KA (K := K))).add_mem vKA_mem hwVK
    have hTL : topLeft M ∈ KA (K := K) := hMVK
    have h00 : M 0 0 = 0 := by
      have := coordSub_entry_eq_zero (K := K) (Z := ZKA) hTL (p := ((0 : Fin 3), (0 : Fin 3))) (by decide)
      simpa [topLeft_apply] using this
    have h01 : M 0 1 = 0 := by
      have := coordSub_entry_eq_zero (K := K) (Z := ZKA) hTL (p := ((0 : Fin 3), (1 : Fin 3))) (by decide)
      simpa [topLeft_apply] using this
    have h10 : M 1 0 = 0 := by
      have := coordSub_entry_eq_zero (K := K) (Z := ZKA) hTL (p := ((1 : Fin 3), (0 : Fin 3))) (by decide)
      simpa [topLeft_apply] using this
    have hw03 : w 0 3 = 0 := by
      have := congrFun hwΦ 0
      simpa [ΦKA, coordMap7, pKA] using this
    have hw11 : w 1 1 = 0 := by
      have := congrFun hwΦ 1
      simpa [ΦKA, coordMap7, pKA] using this
    have hw30 : w 3 0 = 0 := by
      have := congrFun hwΦ 2
      simpa [ΦKA, coordMap7, pKA] using this
    have h03 : M 0 3 = 1 := by simp [M, vKA, hw03]
    have h11 : M 1 1 = 1 := by simp [M, vKA, hw11]
    have h30 : M 3 0 = 1 := by simp [M, vKA, hw30]
    have hdet : (M.submatrix ![0, 1, 3] ![0, 1, 3]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [h00, h01, h10, h03, h11, h30]
    exact rankAtLeast3_of_det_ne_zero M ![0, 1, 3] ![0, 1, 3] hdet
  · have h := finrank_Wfix (K := K) (c := 3) (𝒦 := KA) coordSub_finrank_KA
      (ΦKA (K := K)) ΦKA_surj
    simpa using h

end ZpdPaper
