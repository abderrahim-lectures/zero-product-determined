import Research.Zpd.Foundation

open Research.Zpd

/-!
# Loop-arrow algebras `A_{0;k}` and the loop-arrow defect formula

This file formalizes Section `sec:submodules` of
`papers/zpd-zad-modules.tex` (Theorem `thm:loop-arrow`, Corollaries
`cor:loop-arrow-criterion`, `cor:submodule-failure`, `cor:submodule-minimal`).

The algebra `A_{0;k}` is the radical-square-zero path algebra of the quiver
with a loop `x` at vertex `0` and `k` arrows `a_j : 0 → j` to sinks.  Its basis
is `e_0,...,e_k, x, a_1,...,a_k`; products are

* `e_i e_i = e_i`,
* `e_0 x = x e_0 = x`,
* `e_0 a_j = a_j e_{j+1} = a_j`,
* all other products are zero.

Instead of building the ring structure on `A_{0;k}` and tensor products over
it, we use the equivalent basis-coordinate presentation: an `A_{0;k}`-module
is a vector space `V` with linear operators `e i`, `x`, `a j` satisfying the
multiplication relations (`LoopModule`).  The tensor product `A_{0;k} ⊗ V`
is identified with `(Fin (k+1) → V) × V × (Fin k → V)`.
-/

set_option linter.unusedSectionVars false

open LinearMap

namespace Zpd
namespace LoopArrow

/-! ## The module model for `A_{0;k}` -/

/-- An `A_{0;k}`-module in basis coordinates: linear operators `e i` (vertex
idempotents), `x` (the loop), and `a j` (the `k` arrows) satisfying the
structure constants of `A_{0;k}`. -/
structure LoopModule (k : ℕ) (F : Type*) [Field F] (V : Type*)
    [AddCommGroup V] [Module F V] where
  /-- Vertex idempotents `e_0,...,e_k`. -/
  e : Fin (k + 1) → V →ₗ[F] V
  /-- The loop `x` at vertex `0`. -/
  x : V →ₗ[F] V
  /-- The arrows `a_j : 0 → j+1`, `j : Fin k`. -/
  a : Fin k → V →ₗ[F] V
  /-- `e_i^2 = e_i`. -/
  e_idem : ∀ i : Fin (k + 1), (e i).comp (e i) = e i
  /-- `e_i e_j = 0` for `i ≠ j`. -/
  e_orth : ∀ i j : Fin (k + 1), i ≠ j → (e i).comp (e j) = 0
  /-- `∑ e_i = 1`. -/
  e_sum : (∑ i : Fin (k + 1), e i) = LinearMap.id
  /-- `x e_0 = x`. -/
  x_e0 : x.comp (e ⟨0, Nat.succ_pos k⟩) = x
  /-- `e_0 x = x`. -/
  e0_x : (e ⟨0, Nat.succ_pos k⟩).comp x = x
  /-- `x^2 = 0`. -/
  x_sq : x.comp x = 0
  /-- `a_j e_{j+1} = a_j`. -/
  a_e : ∀ j : Fin k, (a j).comp (e j.succ) = a j
  /-- `e_0 a_j = a_j`. -/
  e0_a : ∀ j : Fin k, (e ⟨0, Nat.succ_pos k⟩).comp (a j) = a j
  /-- `x a_j = 0`. -/
  x_a : ∀ j : Fin k, x.comp (a j) = 0
  /-- `a_j x = 0`. -/
  a_x : ∀ j : Fin k, (a j).comp x = 0
  /-- `a_i a_j = 0`. -/
  a_a : ∀ i j : Fin k, (a i).comp (a j) = 0

namespace LoopModule

variable {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Index of the `0`-th vertex idempotent. -/
abbrev zeroIdx (k : ℕ) : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩

@[simp] lemma zeroIdx_val (k : ℕ) : (zeroIdx k).val = 0 := rfl

/-- `e_i` is idempotent on vectors. -/
@[simp] lemma e_apply_self (M : LoopModule k F V) (i : Fin (k + 1)) (v : V) :
    M.e i (M.e i v) = M.e i v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.e_idem i)
  simpa only [LinearMap.comp_apply] using h

/-- Distinct vertex idempotents annihilate each other on vectors. -/
@[simp] lemma e_apply_other (M : LoopModule k F V) {i j : Fin (k + 1)} (hij : i ≠ j)
    (v : V) : M.e i (M.e j v) = 0 := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.e_orth i j hij)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- The sum of the vertex idempotents is the identity on vectors. -/
@[simp] lemma e_sum_apply (M : LoopModule k F V) (v : V) :
    (∑ i : Fin (k + 1), M.e i) v = v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) M.e_sum
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h

/-- A reindexed form of `e_sum_apply`: the tail idempotents sum to `1-e_0`. -/
lemma e_sum_succ_apply (M : LoopModule k F V) (v : V) :
    M.e (zeroIdx k) v + (∑ j : Fin k, M.e j.succ v) = v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) M.e_sum
  rw [LinearMap.sum_apply] at h
  rw [Fin.sum_univ_succ] at h
  change M.e (0 : Fin (k + 1)) v + (∑ j : Fin k, M.e j.succ v) = v
  exact h

/-- `x` commutes with `e_0` on the left. -/
@[simp] lemma x_apply_e0 (M : LoopModule k F V) (v : V) :
    M.x (M.e (zeroIdx k) v) = M.x v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) M.x_e0
  simpa only [LinearMap.comp_apply, zeroIdx] using h

/-- `e_0` commutes with `x` on the left. -/
@[simp] lemma e0_apply_x (M : LoopModule k F V) (v : V) :
    M.e (zeroIdx k) (M.x v) = M.x v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) M.e0_x
  simpa only [LinearMap.comp_apply, zeroIdx] using h

/-- `x` is square-zero. -/
@[simp] lemma x_apply_x (M : LoopModule k F V) (v : V) : M.x (M.x v) = 0 := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) M.x_sq
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- `a_j` acts only on the `j+1`-th vertex component. -/
@[simp] lemma a_apply_e_succ (M : LoopModule k F V) (j : Fin k) (v : V) :
    M.a j (M.e j.succ v) = M.a j v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.a_e j)
  simpa only [LinearMap.comp_apply] using h

/-- `e_0` fixes the image of every arrow `a_j`. -/
@[simp] lemma e0_apply_a (M : LoopModule k F V) (j : Fin k) (v : V) :
    M.e (zeroIdx k) (M.a j v) = M.a j v := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.e0_a j)
  simpa only [LinearMap.comp_apply, zeroIdx] using h

/-- `x` kills the image of every arrow `a_j`. -/
@[simp] lemma x_apply_a (M : LoopModule k F V) (j : Fin k) (v : V) :
    M.x (M.a j v) = 0 := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.x_a j)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- Every arrow kills the image of `x`. -/
@[simp] lemma a_apply_x (M : LoopModule k F V) (j : Fin k) (v : V) :
    M.a j (M.x v) = 0 := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.a_x j)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- Products of two arrows vanish. -/
@[simp] lemma a_apply_a (M : LoopModule k F V) (i j : Fin k) (v : V) :
    M.a i (M.a j v) = 0 := by
  have h := congrArg (fun f : V →ₗ[F] V => f v) (M.a_a i j)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- `e_i` kills the image of `a_j` when `i ≠ 0`. -/
@[simp] lemma e_apply_a_of_ne_zero (M : LoopModule k F V) {i : Fin (k + 1)}
    (hi : i ≠ zeroIdx k) (j : Fin k) (v : V) : M.e i (M.a j v) = 0 := by
  have h := M.e_orth i (zeroIdx k) hi
  calc
    M.e i (M.a j v) = M.e i (M.e (zeroIdx k) (M.a j v)) := by
      rw [M.e0_apply_a j v]
    _ = 0 := by
      have h2 := congrArg (fun f : V →ₗ[F] V => f (M.a j v)) h
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h2

/-- `a_j` kills the image of `e_i` when `i ≠ j+1`. -/
@[simp] lemma a_apply_e_of_ne_succ (M : LoopModule k F V) {i : Fin (k + 1)}
    {j : Fin k} (hij : i ≠ j.succ) (v : V) : M.a j (M.e i v) = 0 := by
  have hother : M.e j.succ (M.e i v) = 0 :=
    M.e_apply_other (Ne.symm hij) v
  calc
    M.a j (M.e i v) = M.a j (M.e j.succ (M.e i v)) := by
      rw [M.a_apply_e_succ j (M.e i v)]
    _ = M.a j 0 := by rw [hother]
    _ = 0 := by rw [map_zero]

/-- `j.succ` is not the zero vertex index. -/
lemma succ_ne_zeroIdx (j : Fin k) : j.succ ≠ zeroIdx k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.succ, zeroIdx_val] at hv
  exact Nat.succ_ne_zero j.val hv

/-! ## The vertex decomposition `V = V_0 ⊕ ker e_0` -/

/-- The vertex-`0` component `V_0 = im e_0`. -/
noncomputable def V0 (M : LoopModule k F V) : Submodule F V :=
  LinearMap.range (M.e (zeroIdx k))

/-- The complement `W = ker e_0 = ⨁_{i≥1} V_i`. -/
noncomputable def W (M : LoopModule k F V) : Submodule F V :=
  LinearMap.ker (M.e (zeroIdx k))

/-- Membership in `V_0` is being fixed by `e_0`. -/
lemma mem_V0_iff (M : LoopModule k F V) (v : V) : v ∈ V0 M ↔ M.e (zeroIdx k) v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [M.e_apply_self]
  · intro h
    exact ⟨v, h⟩

/-- Membership in `W` is being killed by `e_0`. -/
lemma mem_W_iff (M : LoopModule k F V) (v : V) : v ∈ W M ↔ M.e (zeroIdx k) v = 0 := by
  rfl

/-- `V_0` and `W` are complementary subspaces. -/
lemma isCompl_V0_W (M : LoopModule k F V) : IsCompl (V0 M) (W M) := by
  constructor
  · rw [disjoint_iff_inf_le]
    intro v hv
    rw [Submodule.mem_bot]
    rw [Submodule.mem_inf] at hv
    obtain ⟨hV0, hW⟩ := hv
    rw [mem_V0_iff] at hV0
    rw [mem_W_iff] at hW
    rw [← hV0]
    exact hW
  · rw [codisjoint_iff_le_sup]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨M.e (zeroIdx k) v, ⟨v, rfl⟩, v - M.e (zeroIdx k) v, ?_, ?_⟩
    · rw [mem_W_iff, map_sub, M.e_apply_self, sub_self]
    · rw [add_comm]
      rw [sub_add_cancel]

/-- The restriction of `x` to `V_0`, with codomain `V_0`. -/
noncomputable def x0 (M : LoopModule k F V) : V0 M →ₗ[F] V0 M :=
  LinearMap.codRestrict (V0 M) (M.x.comp (V0 M).subtype)
    (fun v => (mem_V0_iff M (M.x (v : V))).mpr (M.e0_apply_x (v : V)))

@[simp] lemma x0_apply_coe (M : LoopModule k F V) (v : V0 M) :
    (M.x0 v : V) = M.x (v : V) := rfl

/-- `x` on `V_0` is square-zero. -/
@[simp] lemma x0_apply_x0 (M : LoopModule k F V) (v : V0 M) :
    M.x0 (M.x0 v) = 0 := by
  apply Subtype.ext
  rw [x0_apply_coe, x0_apply_coe, M.x_apply_x]
  rfl

/-- The map `Θ : W → V_0`, `z ↦ Σ_j a_j z`. -/
noncomputable def theta (M : LoopModule k F V) : W M →ₗ[F] V0 M :=
  ∑ j : Fin k,
    LinearMap.codRestrict (V0 M) ((M.a j).comp (W M).subtype)
      (fun z => (mem_V0_iff M (M.a j (z : V))).mpr (M.e0_apply_a j (z : V)))

@[simp] lemma theta_apply_coe (M : LoopModule k F V) (z : W M) :
    (M.theta z : V) = ∑ j : Fin k, M.a j (z : V) := by
  unfold theta
  rw [LinearMap.sum_apply]
  rw [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- `x` kills the image of `Θ`. -/
@[simp] lemma x0_theta (M : LoopModule k F V) (z : W M) : M.x0 (M.theta z) = 0 := by
  apply Subtype.ext
  rw [x0_apply_coe, theta_apply_coe]
  simp only [map_sum, M.x_apply_a, Finset.sum_const_zero]
  rfl

/-- The subspace `S = Σ_j im a_j = im Θ` inside `V_0`. -/
noncomputable def S (M : LoopModule k F V) : Submodule F (V0 M) :=
  LinearMap.range (M.theta)

/-- The image of `x` inside `V_0`. -/
noncomputable def imx (M : LoopModule k F V) : Submodule F (V0 M) :=
  LinearMap.range (M.x0)

/-- `e_{j+1}` kills `V_0`. -/
@[simp] lemma e_succ_apply_of_mem_V0 (M : LoopModule k F V) {v : V} (hv : v ∈ V0 M)
    (j : Fin k) : M.e j.succ v = 0 := by
  have hv0 : M.e (zeroIdx k) v = v := (mem_V0_iff M v).mp hv
  calc
    M.e j.succ v = M.e j.succ (M.e (zeroIdx k) v) := by rw [hv0]
    _ = 0 := M.e_apply_other (succ_ne_zeroIdx j) v

/-- Every arrow kills `V_0`. -/
@[simp] lemma a_apply_of_mem_V0 (M : LoopModule k F V) {v : V} (hv : v ∈ V0 M)
    (j : Fin k) : M.a j v = 0 := by
  have hv0 : M.e (zeroIdx k) v = v := (mem_V0_iff M v).mp hv
  calc
    M.a j v = M.a j (M.e j.succ v) := (M.a_apply_e_succ j v).symm
    _ = M.a j (M.e j.succ (M.e (zeroIdx k) v)) := by rw [hv0]
    _ = M.a j 0 := by rw [M.e_apply_other (succ_ne_zeroIdx j) v]
    _ = 0 := by rw [map_zero]

/-- `x` kills `W = ker e_0`. -/
@[simp] lemma x_apply_of_mem_W (M : LoopModule k F V) {v : V} (hv : v ∈ W M) :
    M.x v = 0 := by
  have hv0 : M.e (zeroIdx k) v = 0 := (mem_W_iff M v).mp hv
  rw [← M.x_apply_e0 v, hv0, map_zero]

/-- On `W = ker e_0`, the tail idempotents sum to the identity. -/
lemma sum_e_succ_eq_self_of_mem_W (M : LoopModule k F V) {z : V} (hz : z ∈ W M) :
    ∑ j : Fin k, M.e j.succ z = z := by
  have h := M.e_sum_succ_apply z
  rw [(mem_W_iff M z).mp hz] at h
  simpa only [zero_add] using h

/-! ## Coordinate model of `A_{0;k} ⊗ V` and the spaces `K`, `Z` -/

/-- Coordinate model of `A_{0;k} ⊗ V`:
`(coefficients of e_i)`, `(coefficient of x)`, `(coefficients of a_j)`. -/
abbrev TensorCoord (k : ℕ) (V : Type*) :=
  (Fin (k + 1) → V) × (V × (Fin k → V))

/-- Coordinate model of the residual space `V_0 × V_0 × W`. -/
abbrev ResSpace {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (M : LoopModule k F V) := V0 M × (V0 M × W M)

/-- A pure tensor `α ⊗ v` in coordinates, where `α` has coefficients
`ce` on the `e_i`, `cx` on `x`, and `ca` on the `a_j`. -/
def pure (k : ℕ) {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ce : Fin (k + 1) → F) (cx : F) (ca : Fin k → F) (v : V) :
    TensorCoord k V :=
  (fun i => ce i • v, cx • v, fun j => ca j • v)

/-- The action of the `e_i`-coordinates on `V`. -/
noncomputable def ePart (M : LoopModule k F V) : (Fin (k + 1) → V) →ₗ[F] V :=
  ∑ i : Fin (k + 1), (M.e i).comp (LinearMap.proj i)

/-- The action of the `a_j`-coordinates on `V`. -/
noncomputable def aPart (M : LoopModule k F V) : (Fin k → V) →ₗ[F] V :=
  ∑ j : Fin k, (M.a j).comp (LinearMap.proj j)

/-- Projection of `TensorCoord` to the `e_i`-coordinates. -/
abbrev fstE (k : ℕ) :
    TensorCoord k V →ₗ[F] (Fin (k + 1) → V) :=
  LinearMap.fst F (Fin (k + 1) → V) (V × (Fin k → V))

/-- Projection of `TensorCoord` to the `x`-coordinate. -/
abbrev sndX (k : ℕ) : TensorCoord k V →ₗ[F] V :=
  (LinearMap.fst F V (Fin k → V)).comp
    (LinearMap.snd F (Fin (k + 1) → V) (V × (Fin k → V)))

/-- Projection of `TensorCoord` to the `a_j`-coordinates. -/
abbrev sndA (k : ℕ) : TensorCoord k V →ₗ[F] (Fin k → V) :=
  (LinearMap.snd F V (Fin k → V)).comp
    (LinearMap.snd F (Fin (k + 1) → V) (V × (Fin k → V)))

/-- The action map `A_{0;k} ⊗ V → V` in coordinates. -/
noncomputable def act (M : LoopModule k F V) : TensorCoord k V →ₗ[F] V :=
  (ePart M).comp (fstE k) + M.x.comp (sndX k) + (aPart M).comp (sndA k)

/-- Evaluation of the action map on coordinates. -/
@[simp] lemma act_apply (M : LoopModule k F V) (E : Fin (k + 1) → V) (Xc : V)
    (Ac : Fin k → V) :
    M.act (E, Xc, Ac) = (∑ i : Fin (k + 1), M.e i (E i)) + M.x Xc +
      ∑ j : Fin k, M.a j (Ac j) := by
  unfold act ePart aPart fstE sndX sndA
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply]

/-- Evaluation of the action on a pure tensor. -/
@[simp] lemma act_pure (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) :
    M.act (pure k ce cx ca v) =
      (∑ i : Fin (k + 1), ce i • M.e i v) + cx • M.x v +
        ∑ j : Fin k, ca j • M.a j v := by
  rw [pure, M.act_apply]
  simp only [map_smul]

/-- `K(A_{0;k}, V)` in coordinates: the kernel of the action map. -/
noncomputable def K (M : LoopModule k F V) : Submodule F (TensorCoord k V) :=
  LinearMap.ker M.act

/-- `Z(A_{0;k}, V)` in coordinates: the span of zero-action pure tensors. -/
noncomputable def Z (M : LoopModule k F V) : Submodule F (TensorCoord k V) :=
  Submodule.span F {t : TensorCoord k V |
    ∃ (ce : Fin (k + 1) → F) (cx : F) (ca : Fin k → F) (v : V),
      M.act (pure k ce cx ca v) = 0 ∧ t = pure k ce cx ca v}

/-- `Z(A,V)` is contained in `K(A,V)`. -/
lemma Z_le_K (M : LoopModule k F V) : M.Z ≤ M.K := by
  rw [Z, Submodule.span_le]
  rintro t ⟨ce, cx, ca, v, h, rfl⟩
  exact h

/-! ## The residual map `π : A_{0;k} ⊗ V → V_0 × V_0 × W` -/

/-- First residual coordinate `e_0(E_0) ∈ V_0`. -/
noncomputable def pi1 (M : LoopModule k F V) : TensorCoord k V →ₗ[F] V0 M :=
  LinearMap.codRestrict (V0 M)
    ((M.e (zeroIdx k)).comp ((LinearMap.proj (zeroIdx k)).comp (fstE k)))
    (fun t => by
      rw [V0, LinearMap.mem_range]
      refine ⟨t.1 (zeroIdx k), ?_⟩
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, fstE, LinearMap.fst_apply])

/-- Second residual coordinate `e_0(X) ∈ V_0`. -/
noncomputable def pi2 (M : LoopModule k F V) : TensorCoord k V →ₗ[F] V0 M :=
  LinearMap.codRestrict (V0 M)
    ((M.e (zeroIdx k)).comp (sndX k))
    (fun t => by
      rw [V0, LinearMap.mem_range]
      refine ⟨t.2.1, ?_⟩
      simp only [LinearMap.comp_apply, sndX, LinearMap.fst_apply, LinearMap.snd_apply])

/-- The raw third residual coordinate `Σ_j e_{j+1}(A_j) ∈ W`. -/
noncomputable def zCoordV (M : LoopModule k F V) : (Fin k → V) →ₗ[F] V :=
  ∑ j : Fin k, (M.e j.succ).comp (LinearMap.proj j)

/-- `zCoordV` lands in `W = ker e_0`. -/
lemma zCoordV_mem_W (M : LoopModule k F V) (Ac : Fin k → V) :
    (zCoordV M) Ac ∈ W M := by
  rw [mem_W_iff]
  unfold zCoordV
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact M.e_apply_other (succ_ne_zeroIdx j).symm (Ac j)

/-- Third residual coordinate as a linear map into `W`. -/
noncomputable def pi3 (M : LoopModule k F V) : TensorCoord k V →ₗ[F] W M :=
  LinearMap.codRestrict (W M) ((zCoordV M).comp (sndA k))
    (fun t => by
      show (zCoordV M) ((sndA k) t) ∈ W M
      exact zCoordV_mem_W M ((sndA k) t))

/-- The residual projection `π = (e_0(E_0), e_0(X), Σ_j e_{j+1}(A_j))`. -/
noncomputable def proj (M : LoopModule k F V) :
    TensorCoord k V →ₗ[F] ResSpace M :=
  LinearMap.prod (pi1 M) (LinearMap.prod (pi2 M) (pi3 M))

@[simp] lemma pi1_apply_coe (M : LoopModule k F V) (t : TensorCoord k V) :
    ((M.pi1 t : V0 M) : V) = M.e (zeroIdx k) (t.1 (zeroIdx k)) := by
  rw [pi1, LinearMap.codRestrict_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, fstE, LinearMap.fst_apply]

@[simp] lemma pi2_apply_coe (M : LoopModule k F V) (t : TensorCoord k V) :
    ((M.pi2 t : V0 M) : V) = M.e (zeroIdx k) t.2.1 := by
  rw [pi2, LinearMap.codRestrict_apply]
  simp only [LinearMap.comp_apply, sndX, LinearMap.fst_apply, LinearMap.snd_apply]

@[simp] lemma pi3_apply_coe (M : LoopModule k F V) (t : TensorCoord k V) :
    ((M.pi3 t : W M) : V) = ∑ j : Fin k, M.e j.succ (t.2.2 j) := by
  rw [pi3, LinearMap.codRestrict_apply]
  show (zCoordV M) ((sndA k) t) = ∑ j : Fin k, M.e j.succ (t.2.2 j)
  unfold zCoordV
  rw [LinearMap.sum_apply]
  rw [LinearMap.comp_apply]
  rfl

@[simp] lemma proj_apply (M : LoopModule k F V) (t : TensorCoord k V) :
    M.proj t = (M.pi1 t, M.pi2 t, M.pi3 t) := rfl

@[simp] lemma proj_fst (M : LoopModule k F V) (t : TensorCoord k V) :
    (M.proj t).1 = M.pi1 t := rfl

@[simp] lemma proj_snd_fst (M : LoopModule k F V) (t : TensorCoord k V) :
    (M.proj t).2.1 = M.pi2 t := rfl

@[simp] lemma proj_snd_snd (M : LoopModule k F V) (t : TensorCoord k V) :
    (M.proj t).2.2 = M.pi3 t := rfl

/-! ## The residual kernel `K~`, the spaces `R`, `Q`, and `Z~` -/

/-- The residual kernel equation `u + x w + Θ z = 0`. -/
noncomputable def ktMap (M : LoopModule k F V) : ResSpace M →ₗ[F] V0 M :=
  LinearMap.fst F (V0 M) (V0 M × W M) +
    (M.x0.comp ((LinearMap.fst F (V0 M) (W M)).comp
      (LinearMap.snd F (V0 M) (V0 M × W M)))) +
    (M.theta.comp ((LinearMap.snd F (V0 M) (W M)).comp
      (LinearMap.snd F (V0 M) (V0 M × W M))))

@[simp] lemma ktMap_apply (M : LoopModule k F V) (p : ResSpace M) :
    M.ktMap p = p.1 + M.x0 p.2.1 + M.theta p.2.2 := by
  unfold ktMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply]

/-- The residual kernel subspace `K~`. -/
noncomputable def Ktilde (M : LoopModule k F V) : Submodule F (ResSpace M) :=
  LinearMap.ker (M.ktMap)

/-- The subspace `R = {(-Θ z, 0, z) : z ∈ W}`. -/
noncomputable def rMap (M : LoopModule k F V) : W M →ₗ[F] ResSpace M :=
  LinearMap.prod (-M.theta) (LinearMap.prod (0 : W M →ₗ[F] V0 M) LinearMap.id)

@[simp] lemma rMap_apply (M : LoopModule k F V) (z : W M) :
    M.rMap z = (-M.theta z, 0, z) := by
  unfold rMap
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.neg_apply,
    LinearMap.zero_apply, LinearMap.id_apply]

noncomputable def R (M : LoopModule k F V) : Submodule F (ResSpace M) :=
  LinearMap.range (M.rMap)

lemma rMap_injective (M : LoopModule k F V) : Function.Injective (M.rMap) := by
  intro z₁ z₂ h
  have hz := congrArg (fun p : ResSpace M => p.2.2) h
  simpa only [rMap_apply] using hz

/-- The map `(w,z) ↦ x w + Θ z`. -/
noncomputable def psi (M : LoopModule k F V) : (V0 M × W M) →ₗ[F] V0 M :=
  M.x0.coprod M.theta

@[simp] lemma psi_apply (M : LoopModule k F V) (w : V0 M) (z : W M) :
    M.psi (w, z) = M.x0 w + M.theta z := by
  unfold psi
  rw [LinearMap.coprod_apply]

/-- The kernel of `(w,z) ↦ x w + Θ z`. -/
noncomputable def Kpsi (M : LoopModule k F V) : Submodule F (V0 M × W M) :=
  LinearMap.ker (M.psi)

/-- Inclusion `(w,z) ↦ (0,w,z)`. -/
noncomputable def qMap (M : LoopModule k F V) :
    (V0 M × W M) →ₗ[F] ResSpace M :=
  LinearMap.prod (0 : (V0 M × W M) →ₗ[F] V0 M)
    (LinearMap.prod (LinearMap.fst F (V0 M) (W M))
      (LinearMap.snd F (V0 M) (W M)))

@[simp] lemma qMap_apply (M : LoopModule k F V) (w : V0 M) (z : W M) :
    M.qMap (w, z) = (0, w, z) := by
  unfold qMap
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.zero_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]

@[simp] lemma qMap_apply_prod (M : LoopModule k F V) (p : V0 M × W M) :
    M.qMap p = (0, p.1, p.2) := by
  rcases p with ⟨w, z⟩
  exact qMap_apply M w z

/-- The subspace `Q = {(0,w,z) : x w + Θ z = 0}`. -/
noncomputable def Q (M : LoopModule k F V) : Submodule F (ResSpace M) :=
  LinearMap.range ((M.qMap).comp (M.Kpsi).subtype)

lemma qMap_comp_subtype_injective (M : LoopModule k F V) :
    Function.Injective ((M.qMap).comp (M.Kpsi).subtype) := by
  intro a b h
  apply Subtype.ext
  have h1 := congrArg (fun p : ResSpace M => p.2.1) h
  have h2 := congrArg (fun p : ResSpace M => p.2.2) h
  apply Prod.ext
  · simpa only [LinearMap.comp_apply, Submodule.subtype_apply, qMap_apply_prod] using h1
  · simpa only [LinearMap.comp_apply, Submodule.subtype_apply, qMap_apply_prod] using h2

lemma mem_Q_iff (M : LoopModule k F V) (p : ResSpace M) :
    p ∈ M.Q ↔ p.1 = 0 ∧ M.x0 p.2.1 + M.theta p.2.2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have hpsi : M.psi (k : V0 M × W M) = 0 := k.2
    have h1 : (M.qMap (k : V0 M × W M)).1 = 0 := by
      simp only [qMap_apply_prod]
    have h2 : M.x0 (M.qMap (k : V0 M × W M)).2.1 +
        M.theta (M.qMap (k : V0 M × W M)).2.2 = 0 := by
      simp only [qMap_apply_prod]
      have hh := hpsi
      unfold psi at hh
      rw [LinearMap.coprod_apply] at hh
      exact hh
    rw [← hk]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hmem : ((p.2.1, p.2.2) : V0 M × W M) ∈ M.Kpsi := by
      change M.psi (p.2.1, p.2.2) = 0
      rw [psi_apply]
      exact h2
    refine ⟨⟨(p.2.1, p.2.2), hmem⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, qMap_apply_prod]
    apply Prod.ext
    · exact h1.symm
    · rfl

/-- The residual zero-action span `Z~ = R + Q`. -/
noncomputable def Ztilde (M : LoopModule k F V) : Submodule F (ResSpace M) :=
  M.R ⊔ M.Q

/-! ## Elementary calculations for `e_0` and `a_j` on sums -/

/-- `e_0` applied to `Σ_i e_i(v_i)` is `e_0(v_0)`. -/
lemma e_zeroIdx_apply_sum_e (M : LoopModule k F V) (E : Fin (k + 1) → V) :
    M.e (zeroIdx k) (∑ i : Fin (k + 1), M.e i (E i)) = M.e (zeroIdx k) (E (zeroIdx k)) := by
  rw [map_sum]
  rw [Finset.sum_eq_single (zeroIdx k)]
  · rw [M.e_apply_self]
  · intro i _ hi
    exact M.e_apply_other (Ne.symm hi) (E i)
  · intro hnot
    exact absurd (Finset.mem_univ (zeroIdx k)) hnot

/-- `a_j` applied to `Σ_l e_{l+1}(v_l)` is `a_j(v_j)`. -/
lemma a_apply_sum_e_succ (M : LoopModule k F V) (j : Fin k) (Ac : Fin k → V) :
    M.a j (∑ l : Fin k, M.e l.succ (Ac l)) = M.a j (Ac j) := by
  rw [map_sum]
  rw [Finset.sum_eq_single j]
  · rw [M.a_apply_e_succ]
  · intro l _ hlj
    have hne : l.succ ≠ j.succ := by
      intro h
      apply hlj
      have hv := congrArg Fin.val h
      simp only [Fin.succ] at hv
      exact Fin.ext (Nat.succ.inj hv)
    exact M.a_apply_e_of_ne_succ hne (Ac l)
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- Compatibility of `ktMap` and the residual projection: `ktMap ∘ π = e_0 ∘ act`. -/
lemma ktMap_proj_coe (M : LoopModule k F V) (t : TensorCoord k V) :
    ((M.ktMap (M.proj t) : V0 M) : V) = M.e (zeroIdx k) (M.act t) := by
  have hL : ((M.ktMap (M.proj t) : V0 M) : V) =
      M.e (zeroIdx k) (t.1 (zeroIdx k)) + M.x t.2.1 +
        ∑ j : Fin k, M.a j (t.2.2 j) := by
    rw [ktMap_apply]
    simp only [Submodule.coe_add, Submodule.coe_zero, proj_fst, pi1_apply_coe,
      proj_snd_fst, pi2_apply_coe, x0_apply_coe, x_apply_e0, proj_snd_snd,
      theta_apply_coe, pi3_apply_coe]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact M.a_apply_sum_e_succ j (fun l => t.2.2 l)
  have hR : M.e (zeroIdx k) (M.act t) =
      M.e (zeroIdx k) (t.1 (zeroIdx k)) + M.x t.2.1 +
        ∑ j : Fin k, M.a j (t.2.2 j) := by
    rw [M.act_apply]
    rw [map_add, map_add]
    rw [e_zeroIdx_apply_sum_e, M.e0_apply_x]
    rw [map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact M.e0_apply_a j (t.2.2 j)
  rw [hL, hR]

/-- A section `V_0 × V_0 × W → A ⊗ V` of the residual projection. -/
def liftRes (M : LoopModule k F V) (p : ResSpace M) : TensorCoord k V :=
  (fun i => if i = zeroIdx k then (p.1 : V) else 0,
    (p.2.1 : V),
    fun j => M.e j.succ (p.2.2 : V))

lemma proj_liftRes (M : LoopModule k F V) (p : ResSpace M) :
    M.proj (M.liftRes p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    rw [proj_fst, pi1_apply_coe]
    simp only [liftRes, if_pos rfl]
    exact (mem_V0_iff M (p.1 : V)).mp p.1.2
  · apply Prod.ext
    · apply Subtype.ext
      rw [proj_snd_fst, pi2_apply_coe]
      simp only [liftRes]
      exact (mem_V0_iff M (p.2.1 : V)).mp p.2.1.2
    · apply Subtype.ext
      rw [proj_snd_snd, pi3_apply_coe]
      simp only [liftRes]
      calc
        (∑ j : Fin k, M.e j.succ (M.e j.succ (p.2.2 : V))) =
            ∑ j : Fin k, M.e j.succ (p.2.2 : V) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [M.e_apply_self]
        _ = (p.2.2 : V) := sum_e_succ_eq_self_of_mem_W M p.2.2.2

lemma act_liftRes_coe (M : LoopModule k F V) (p : ResSpace M) :
    M.act (M.liftRes p) = (M.ktMap p : V) := by
  rw [liftRes, M.act_apply]
  -- Simplify the `e_i` part: only `i = 0` survives.
  have hE : (∑ i : Fin (k + 1), M.e i ((fun i => if i = zeroIdx k then (p.1 : V) else 0) i)) =
      (p.1 : V) := by
    rw [Finset.sum_eq_single (zeroIdx k)]
    · simp only [if_pos rfl]
      exact (mem_V0_iff M (p.1 : V)).mp p.1.2
    · intro i _ hi
      simp only [if_neg hi, map_zero]
    · intro hnot
      exact absurd (Finset.mem_univ (zeroIdx k)) hnot
  rw [hE]
  have hA : (∑ j : Fin k, M.a j (M.e j.succ (p.2.2 : V))) =
      ∑ j : Fin k, M.a j (p.2.2 : V) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [M.a_apply_e_succ]
  rw [hA]
  rw [ktMap_apply]
  simp only [Submodule.coe_add, x0_apply_coe, theta_apply_coe]

lemma proj_mem_Ktilde_of_mem_K (M : LoopModule k F V) {t : TensorCoord k V} (ht : t ∈ M.K) :
    M.proj t ∈ M.Ktilde := by
  change M.ktMap (M.proj t) = 0
  apply Subtype.ext
  rw [ktMap_proj_coe]
  have : M.act t = 0 := ht
  rw [this, map_zero]
  rfl

lemma Ktilde_le_proj_K (M : LoopModule k F V) (p : ResSpace M) (hp : p ∈ M.Ktilde) :
    ∃ t ∈ M.K, M.proj t = p := by
  refine ⟨M.liftRes p, ?_, M.proj_liftRes p⟩
  change M.act (M.liftRes p) = 0
  rw [act_liftRes_coe]
  have hp0 : M.ktMap p = 0 := hp
  rw [hp0]
  rfl

lemma proj_K_eq_Ktilde (M : LoopModule k F V) :
    M.proj '' (M.K : Set (TensorCoord k V)) = (M.Ktilde : Set (ResSpace M)) := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact proj_mem_Ktilde_of_mem_K M ht
  · intro hp
    obtain ⟨t, ht, rfl⟩ := Ktilde_le_proj_K M p hp
    exact ⟨t, ht, rfl⟩

/-! ## Pure tensor projections -/

/-- The vector `e_0 v` viewed in `V_0`. -/
noncomputable def e0Vec (M : LoopModule k F V) (v : V) : V0 M :=
  ⟨M.e (zeroIdx k) v, ⟨v, rfl⟩⟩

@[simp] lemma e0Vec_coe (M : LoopModule k F V) (v : V) :
    (M.e0Vec v : V) = M.e (zeroIdx k) v := rfl

lemma pi1_pure_eq (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) :
    M.pi1 (pure k ce cx ca v) = ce (zeroIdx k) • M.e0Vec v := by
  apply Subtype.ext
  rw [pi1_apply_coe]
  simp only [pure, map_smul, e0Vec_coe]
  rfl

lemma pi2_pure_eq (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) :
    M.pi2 (pure k ce cx ca v) = cx • M.e0Vec v := by
  apply Subtype.ext
  rw [pi2_apply_coe]
  simp only [pure, map_smul, e0Vec_coe]
  rfl

@[simp] lemma pi3_pure_coe (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) :
    ((M.pi3 (pure k ce cx ca v) : W M) : V) =
      ∑ j : Fin k, ca j • M.e j.succ v := by
  rw [pi3_apply_coe]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure, map_smul]

/-- `a_j` applied to `Σ_l c_l e_{l+1} v` is `c_j a_j v`. -/
lemma a_apply_sum_smul_e_succ (M : LoopModule k F V) (j : Fin k) (ca : Fin k → F) (v : V) :
    M.a j (∑ l : Fin k, ca l • M.e l.succ v) = ca j • M.a j v := by
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single j]
  · rw [M.a_apply_e_succ]
  · intro l _ hlj
    have hne : l.succ ≠ j.succ := by
      intro h
      apply hlj
      have hv := congrArg Fin.val h
      simp only [Fin.succ] at hv
      exact Fin.ext (Nat.succ.inj hv)
    rw [M.a_apply_e_of_ne_succ hne v, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- `Θ` on the third coordinate of a pure tensor is `Σ_j c_j a_j v`. -/
lemma theta_pi3_pure_coe (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) :
    (M.theta (M.pi3 (pure k ce cx ca v)) : V) =
      ∑ j : Fin k, ca j • M.a j v := by
  rw [theta_apply_coe]
  apply Finset.sum_congr rfl
  intro j _
  rw [pi3_pure_coe]
  exact M.a_apply_sum_smul_e_succ j ca v


/-- The projection of a zero-action pure tensor lies in `Z~ = R + Q`. -/
lemma pure_projection_mem_Ztilde (M : LoopModule k F V) (ce : Fin (k + 1) → F) (cx : F)
    (ca : Fin k → F) (v : V) (ht : M.act (pure k ce cx ca v) = 0) :
    M.proj (pure k ce cx ca v) ∈ M.Ztilde := by
  let t := pure k ce cx ca v
  let p := M.proj t
  change p ∈ M.Ztilde
  have htK : t ∈ M.K := ht
  have hpK : p ∈ M.Ktilde := proj_mem_Ktilde_of_mem_K M htK
  have heq : p.1 + M.x0 p.2.1 + M.theta p.2.2 = 0 := by
    rw [← ktMap_apply M p]
    exact hpK
  have hu : p.1 = ce (zeroIdx k) • M.e0Vec v := by
    change (M.proj t).1 = ce (zeroIdx k) • M.e0Vec v
    rw [proj_fst, pi1_pure_eq]
  have hw : p.2.1 = cx • M.e0Vec v := by
    change (M.proj t).2.1 = cx • M.e0Vec v
    rw [proj_snd_fst, pi2_pure_eq]
  by_cases h0 : ce (zeroIdx k) = 0
  · have hu0 : p.1 = 0 := by
      rw [hu, h0, zero_smul]
    have hQ : p ∈ M.Q := by
      apply (mem_Q_iff M p).mpr
      refine ⟨hu0, ?_⟩
      rw [hu0, zero_add] at heq
      exact heq
    exact Submodule.mem_sup_right hQ
  · have hx1 : M.x0 p.1 = 0 := by
      have hh := congrArg M.x0 heq
      simp only [map_add, map_zero, x0_apply_x0, x0_theta, add_zero] at hh
      exact hh
    have hxv0 : M.x0 (M.e0Vec v) = 0 := by
      rw [hu, map_smul] at hx1
      exact (smul_eq_zero.mp hx1).resolve_left h0
    have hxw : M.x0 p.2.1 = 0 := by
      rw [hw, map_smul, hxv0, smul_zero]
    have hfirst : p.1 = - M.theta p.2.2 := by
      rw [hxw, add_zero] at heq
      exact eq_neg_of_add_eq_zero_left heq
    have hr : M.rMap p.2.2 ∈ M.R := ⟨p.2.2, rfl⟩
    have hq : ((0 : V0 M), p.2.1, (0 : W M)) ∈ M.Q := by
      apply (mem_Q_iff M _).mpr
      refine ⟨rfl, ?_⟩
      simp only [map_zero, add_zero]
      exact hxw
    have hdecomp : p = M.rMap p.2.2 + ((0 : V0 M), p.2.1, (0 : W M)) := by
      rcases p with ⟨u, w, z⟩
      apply Prod.ext
      · change u = (-M.theta z + 0 : V0 M)
        rw [add_zero]
        exact hfirst
      · apply Prod.ext
        · change w = (0 : V0 M) + w
          rw [zero_add]
        · change z = z + (0 : W M)
          rw [add_zero]
    rw [hdecomp]
    exact Submodule.add_mem_sup hr hq

/-- A sum involving `Pi.single`: `Σ_i single a c i • f i = c • f a`. -/
lemma sum_pi_single_smul {ι : Type*} [DecidableEq ι] [Fintype ι]
    (a : ι) (c : F) (f : ι → V) :
    (∑ i : ι, (Pi.single a c : ι → F) i • f i) = c • f a := by
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same]
  · intro i _ hi
    simp only [Pi.single_apply, if_neg hi, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_univ a) hnot

/-- The action of the pure tensor `(e_0 + a_j) ⊗ u`. -/
lemma act_pure_e0_add_a (M : LoopModule k F V) (j : Fin k) (u : V) :
    M.act (pure k (Pi.single (zeroIdx k) (1 : F)) 0 (Pi.single j (1 : F)) u) =
      M.e (zeroIdx k) u + M.a j u := by
  rw [act_pure]
  rw [sum_pi_single_smul (zeroIdx k) (1 : F) (fun i => M.e i u)]
  rw [sum_pi_single_smul j (1 : F) (fun l => M.a l u)]
  simp only [one_smul, zero_smul, zero_add, add_zero]

/-- `Θ` on `e_{j+1} z` is `a_j z`. -/
lemma theta_apply_e_succ_coe (M : LoopModule k F V) (j : Fin k) (z : V) :
    (M.theta ⟨M.e j.succ z, by
      rw [mem_W_iff]
      exact M.e_apply_other (succ_ne_zeroIdx j).symm z⟩ : V) = M.a j z := by
  rw [theta_apply_coe]
  rw [Finset.sum_eq_single j]
  · rw [M.a_apply_e_succ]
  · intro l _ hlj
    have hne : j.succ ≠ l.succ := by
      intro h
      apply hlj
      have hv := congrArg Fin.val h
      simp only [Fin.succ] at hv
      exact Fin.ext (Nat.succ.inj hv).symm
    exact M.a_apply_e_of_ne_succ hne z
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- The generator `(e_0 + a_j) ⊗ (e_{j+1} z - a_j z)` is a zero-action tensor. -/
lemma pure_e0_add_a_shift_mem_Z (M : LoopModule k F V) (j : Fin k) (z : W M) :
    pure k (Pi.single (zeroIdx k) (1 : F)) 0 (Pi.single j (1 : F))
      (M.e j.succ (z : V) - M.a j (M.e j.succ (z : V))) ∈ M.Z := by
  apply Submodule.subset_span
  refine ⟨Pi.single (zeroIdx k) (1 : F), 0, Pi.single j (1 : F),
    M.e j.succ (z : V) - M.a j (M.e j.succ (z : V)), ?_, rfl⟩
  rw [act_pure_e0_add_a]
  have hzjW : M.e j.succ (z : V) ∈ W M := by
    rw [mem_W_iff]
    exact M.e_apply_other (succ_ne_zeroIdx j).symm (z : V)
  have he0zj : M.e (zeroIdx k) (M.e j.succ (z : V)) = 0 :=
    (mem_W_iff M _).mp hzjW
  let A : V := M.a j (M.e j.succ (z : V))
  have hA : M.e (zeroIdx k) A = A := M.e0_apply_a j (M.e j.succ (z : V))
  have he0 : M.e (zeroIdx k) (M.e j.succ (z : V) - A) = -A := by
    rw [map_sub, he0zj, hA, zero_sub]
  have ha : M.a j (M.e j.succ (z : V) - A) = A := by
    rw [map_sub, M.a_apply_a, sub_zero]
  rw [he0, ha]
  exact neg_add_cancel A

/-- Projection of the generator `(e_0 + a_j) ⊗ (e_{j+1} z - a_j z)` is `rMap (e_{j+1} z)`. -/
lemma proj_pure_e0_add_a_shift (M : LoopModule k F V) (j : Fin k) (z : W M) :
    M.proj (pure k (Pi.single (zeroIdx k) (1 : F)) 0 (Pi.single j (1 : F))
      (M.e j.succ (z : V) - M.a j (M.e j.succ (z : V)))) =
      M.rMap ⟨M.e j.succ (z : V), by
        rw [mem_W_iff]
        exact M.e_apply_other (succ_ne_zeroIdx j).symm (z : V)⟩ := by
  have hzjW : M.e j.succ (z : V) ∈ W M := by
    rw [mem_W_iff]
    exact M.e_apply_other (succ_ne_zeroIdx j).symm (z : V)
  let zj : W M := ⟨M.e j.succ (z : V), hzjW⟩
  let u : V := M.e j.succ (z : V) - M.a j (M.e j.succ (z : V))
  have htheta : (M.theta zj : V) = M.a j (M.e j.succ (z : V)) := by
    change (M.theta ⟨M.e j.succ (z : V), hzjW⟩ : V) = _
    rw [theta_apply_e_succ_coe, M.a_apply_e_succ]
  apply Prod.ext
  · apply Subtype.ext
    rw [proj_fst, pi1_pure_eq, rMap_apply]
    simp only [Submodule.coe_neg, Pi.single_eq_same, one_smul, e0Vec_coe]
    change (M.e (zeroIdx k) (M.e j.succ (z : V) - M.a j (M.e j.succ (z : V))) : V) =
      - (M.theta zj : V)
    rw [map_sub, htheta]
    have he0zj : M.e (zeroIdx k) (M.e j.succ (z : V)) = 0 := (mem_W_iff M _).mp hzjW
    rw [he0zj, M.e0_apply_a, zero_sub]
  · apply Prod.ext
    · apply Subtype.ext
      rw [proj_snd_fst, pi2_pure_eq, rMap_apply]
      simp only [Submodule.coe_zero, zero_smul]
    · apply Subtype.ext
      rw [proj_snd_snd, pi3_pure_coe, rMap_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_smul]
        change (M.e j.succ u : V) = (zj : V)
        have hu : u = M.e j.succ (z : V) - M.a j (M.e j.succ (z : V)) := rfl
        rw [hu, map_sub, M.e_apply_self]
        have hkill : M.e j.succ (M.a j (M.e j.succ (z : V))) = 0 := by
          have hmemV0 : M.a j (M.e j.succ (z : V)) ∈ V0 M :=
            (mem_V0_iff M _).mpr (M.e0_apply_a j _)
          exact M.e_succ_apply_of_mem_V0 hmemV0 j
        rw [hkill, sub_zero]
      · intro l _ hlj
        simp only [Pi.single_apply, if_neg hlj, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot


/-- The projection of `Z` is contained in `Z~`. -/
lemma proj_Z_le_Ztilde (M : LoopModule k F V) :
    Submodule.map M.proj M.Z ≤ M.Ztilde := by
  rw [Z, Submodule.map_span, Submodule.span_le]
  rintro q ⟨t, ⟨ce, cx, ca, v, hact, rfl⟩, rfl⟩
  exact pure_projection_mem_Ztilde M ce cx ca v hact

/-- `R` is contained in the projection of `Z`. -/
lemma R_le_proj_Z (M : LoopModule k F V) :
    M.R ≤ Submodule.map M.proj M.Z := by
  rintro _ ⟨z, rfl⟩
  let zj : Fin k → W M := fun j =>
    ⟨M.e j.succ (z : V), by
      rw [mem_W_iff]
      exact M.e_apply_other (succ_ne_zeroIdx j).symm (z : V)⟩
  let tj : Fin k → TensorCoord k V := fun j =>
    pure k (Pi.single (zeroIdx k) (1 : F)) 0 (Pi.single j (1 : F))
      (M.e j.succ (z : V) - M.a j (M.e j.succ (z : V)))
  have hmem : (∑ j : Fin k, tj j) ∈ M.Z := by
    apply Submodule.sum_mem
    intro j _
    exact pure_e0_add_a_shift_mem_Z M j z
  have hproj : M.proj (∑ j : Fin k, tj j) = M.rMap z := by
    rw [map_sum]
    have hterm : ∀ j : Fin k, M.proj (tj j) = M.rMap (zj j) := by
      intro j
      exact proj_pure_e0_add_a_shift M j z
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact sum_e_succ_eq_self_of_mem_W M z.2
  rw [← hproj]
  exact Submodule.mem_map.mpr ⟨∑ j : Fin k, tj j, hmem, rfl⟩


/-- `Q` is contained in the projection of `Z`. -/
lemma Q_le_proj_Z (M : LoopModule k F V) :
    M.Q ≤ Submodule.map M.proj M.Z := by
  rintro p hp
  obtain ⟨hfirst, hpsi⟩ := (mem_Q_iff M p).mp hp
  let y : V := (p.2.1 : V)
  let z : V := (p.2.2 : V)
  let t : TensorCoord k V := pure k (fun _ : Fin (k + 1) => (0 : F)) 1
    (fun _ : Fin k => (1 : F)) (y + z)
  have hy : y ∈ V0 M := p.2.1.2
  have hz : z ∈ W M := p.2.2.2
  have hmem : t ∈ M.Z := by
    apply Submodule.subset_span
    refine ⟨fun _ : Fin (k + 1) => (0 : F), 1, fun _ : Fin k => (1 : F),
      y + z, ?_, rfl⟩
    change M.act (pure k (fun _ : Fin (k + 1) => (0 : F)) 1
      (fun _ : Fin k => (1 : F)) (y + z)) = 0
    rw [act_pure]
    simp only [zero_smul, Finset.sum_const_zero, zero_add, one_smul]
    have hxz : M.x z = 0 := M.x_apply_of_mem_W hz
    have hxy : M.x y = (M.x0 p.2.1 : V) := (M.x0_apply_coe p.2.1).symm
    have hA : (∑ j : Fin k, M.a j (y + z)) = (M.theta p.2.2 : V) := by
      rw [theta_apply_coe]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_add, M.a_apply_of_mem_V0 hy j, zero_add]
    rw [map_add, hxz, add_zero, hxy, hA]
    have hco := congrArg (fun q : V0 M => (q : V)) hpsi
    simpa only [Submodule.coe_add, Submodule.coe_zero] using hco
  have hproj : M.proj t = p := by
    apply Prod.ext
    · rw [hfirst]
      apply Subtype.ext
      rw [proj_fst, pi1_pure_eq]
      simp only [zero_smul, Submodule.coe_zero]
    · apply Prod.ext
      · apply Subtype.ext
        rw [proj_snd_fst, pi2_pure_eq]
        simp only [one_smul, e0Vec_coe, map_add]
        have hy0 : M.e (zeroIdx k) y = y := (mem_V0_iff M y).mp hy
        have hz0 : M.e (zeroIdx k) z = 0 := (mem_W_iff M z).mp hz
        rw [hy0, hz0, add_zero]
      · apply Subtype.ext
        rw [proj_snd_snd, pi3_pure_coe]
        simp only [one_smul, map_add]
        have hsumY : (∑ j : Fin k, M.e j.succ y) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          exact M.e_succ_apply_of_mem_V0 hy j
        rw [Finset.sum_add_distrib, hsumY, zero_add]
        exact sum_e_succ_eq_self_of_mem_W M hz
  rw [← hproj]
  exact Submodule.mem_map.mpr ⟨t, hmem, rfl⟩


/-! ## Coordinate pure tensors and the common subspace `K ∩ ker π` -/

/-- A pure tensor supported on `e_i` with zero action is in `Z`. -/
lemma pure_e_single_mem_Z (M : LoopModule k F V) (i : Fin (k + 1)) {u : V}
    (hu : M.e i u = 0) :
    pure k (Pi.single i (1 : F)) 0 (fun _ : Fin k => (0 : F)) u ∈ M.Z := by
  apply Submodule.subset_span
  refine ⟨Pi.single i (1 : F), 0, fun _ : Fin k => (0 : F), u, ?_, rfl⟩
  rw [act_pure]
  rw [sum_pi_single_smul i (1 : F) (fun l => M.e l u)]
  simp only [one_smul, zero_smul, Finset.sum_const_zero, add_zero, zero_add, hu]

/-- A pure tensor supported on `x` with zero action is in `Z`. -/
lemma pure_x_mem_Z (M : LoopModule k F V) {u : V} (hu : M.x u = 0) :
    pure k (fun _ : Fin (k + 1) => (0 : F)) 1 (fun _ : Fin k => (0 : F)) u ∈ M.Z := by
  apply Submodule.subset_span
  refine ⟨fun _ : Fin (k + 1) => (0 : F), 1, fun _ : Fin k => (0 : F), u, ?_, rfl⟩
  rw [act_pure]
  simp only [zero_smul, Finset.sum_const_zero, zero_add, one_smul, hu]

/-- A pure tensor supported on `a_j` with zero action is in `Z`. -/
lemma pure_a_single_mem_Z (M : LoopModule k F V) (j : Fin k) {u : V}
    (hu : M.a j u = 0) :
    pure k (fun _ : Fin (k + 1) => (0 : F)) 0 (Pi.single j (1 : F)) u ∈ M.Z := by
  apply Submodule.subset_span
  refine ⟨fun _ : Fin (k + 1) => (0 : F), 0, Pi.single j (1 : F), u, ?_, rfl⟩
  rw [act_pure]
  rw [sum_pi_single_smul j (1 : F) (fun l => M.a l u)]
  simp only [one_smul, zero_smul, Finset.sum_const_zero, zero_add, hu]

/-- Coordinate decomposition of an arbitrary tensor in `TensorCoord`. -/
lemma tensorCoord_decomp (M : LoopModule k F V) (t : TensorCoord k V) :
    t = (∑ i : Fin (k + 1), pure k (Pi.single i (1 : F)) 0
          (fun _ : Fin k => (0 : F)) (t.1 i)) +
        pure k (fun _ : Fin (k + 1) => (0 : F)) 1
          (fun _ : Fin k => (0 : F)) t.2.1 +
        (∑ j : Fin k, pure k (fun _ : Fin (k + 1) => (0 : F)) 0
          (Pi.single j (1 : F)) (t.2.2 j)) := by
  rcases t with ⟨E, Xc, Ac⟩
  apply Prod.ext
  · funext l
    simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Pi.add_apply, pure,
      zero_smul, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single l]
    · simp only [Pi.single_eq_same, one_smul]
    · intro i _ hil
      simp only [Pi.single_apply, if_neg (Ne.symm hil), zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ l) hnot
  · apply Prod.ext
    · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, pure,
        zero_smul, one_smul, Finset.sum_const_zero, add_zero]
      rw [zero_add]
    · funext l
      simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_apply, Pi.add_apply, pure,
        zero_smul, add_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single l]
      · simp only [Pi.single_eq_same, one_smul, zero_add]
      · intro j _ hjl
        simp only [Pi.single_apply, if_neg (Ne.symm hjl), zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ l) hnot


/-- The common subspace `K ∩ ker π` is contained in `Z`. -/
lemma mem_Z_of_mem_K_of_proj_eq_zero (M : LoopModule k F V) {t : TensorCoord k V}
    (ht : t ∈ M.K) (hproj : M.proj t = 0) : t ∈ M.Z := by
  rcases t with ⟨E, Xc, Ac⟩
  have hE0 : M.e (zeroIdx k) (E (zeroIdx k)) = 0 := by
    have h1 := congrArg (fun p : ResSpace M => (p.1 : V)) hproj
    change ((M.proj (E, Xc, Ac)).1 : V) = 0 at h1
    rw [proj_fst, pi1_apply_coe] at h1
    exact h1
  have hXW : M.e (zeroIdx k) Xc = 0 := by
    have h2 := congrArg (fun p : ResSpace M => (p.2.1 : V)) hproj
    change ((M.proj (E, Xc, Ac)).2.1 : V) = 0 at h2
    rw [proj_snd_fst, pi2_apply_coe] at h2
    exact h2
  have hzsum : ∑ j : Fin k, M.e j.succ (Ac j) = 0 := by
    have h3 := congrArg (fun p : ResSpace M => (p.2.2 : V)) hproj
    change ((M.proj (E, Xc, Ac)).2.2 : V) = 0 at h3
    rw [proj_snd_snd, pi3_apply_coe] at h3
    exact h3
  have hXx : M.x Xc = 0 := by
    rw [← M.x_apply_e0 Xc, hXW, map_zero]
  have he_succ : ∀ j : Fin k, M.e j.succ (Ac j) = 0 := by
    intro j
    have h := congrArg (M.e j.succ) hzsum
    rw [map_zero, map_sum] at h
    rw [Finset.sum_eq_single j] at h
    · rwa [M.e_apply_self] at h
    · intro l _ hlj
      have hne : j.succ ≠ l.succ := by
        intro heq
        apply hlj
        have hv := congrArg Fin.val heq
        simp only [Fin.succ] at hv
        exact Fin.ext (Nat.succ.inj hv).symm
      exact M.e_apply_other hne (Ac l)
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have ha_zero : ∀ j : Fin k, M.a j (Ac j) = 0 := by
    intro j
    rw [← M.a_apply_e_succ j (Ac j), he_succ j, map_zero]
  have hsumE : ∑ i : Fin (k + 1), M.e i (E i) = 0 := by
    have hact : M.act (E, Xc, Ac) = 0 := ht
    rw [M.act_apply] at hact
    have ha_sum : (∑ j : Fin k, M.a j (Ac j)) = 0 :=
      Finset.sum_eq_zero (fun j _ => ha_zero j)
    rw [hXx, ha_sum, add_zero, add_zero] at hact
    exact hact
  have he_i : ∀ i : Fin (k + 1), M.e i (E i) = 0 := by
    intro i
    have h := congrArg (M.e i) hsumE
    rw [map_zero, map_sum] at h
    rw [Finset.sum_eq_single i] at h
    · rwa [M.e_apply_self] at h
    · intro l _ hli
      exact M.e_apply_other (Ne.symm hli) (E l)
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hE_mem : (∑ i : Fin (k + 1), pure k (Pi.single i (1 : F)) 0
      (fun _ : Fin k => (0 : F)) (E i)) ∈ M.Z := by
    apply Submodule.sum_mem
    intro i _
    exact pure_e_single_mem_Z M i (he_i i)
  have hX_mem : pure k (fun _ : Fin (k + 1) => (0 : F)) 1
      (fun _ : Fin k => (0 : F)) Xc ∈ M.Z :=
    pure_x_mem_Z M hXx
  have hA_mem : (∑ j : Fin k, pure k (fun _ : Fin (k + 1) => (0 : F)) 0
      (Pi.single j (1 : F)) (Ac j)) ∈ M.Z := by
    apply Submodule.sum_mem
    intro j _
    exact pure_a_single_mem_Z M j (ha_zero j)
  have hdecomp := tensorCoord_decomp M (E, Xc, Ac)
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ hE_mem hX_mem) hA_mem


section Dimension

variable [FiniteDimensional F V]

/-- Dimension of the residual space `V_0 × V_0 × W`. -/
lemma finrank_resSpace (M : LoopModule k F V) :
    Module.finrank F (ResSpace M) =
      Module.finrank F (V0 M) +
        (Module.finrank F (V0 M) + Module.finrank F (W M)) := by
  unfold ResSpace
  rw [Module.finrank_prod, Module.finrank_prod]

/-- `ktMap` is surjective onto `V_0`. -/
lemma ktMap_surjective (M : LoopModule k F V) : Function.Surjective M.ktMap := by
  intro v
  refine ⟨(v, (0 : V0 M), (0 : W M)), ?_⟩
  rw [ktMap_apply]
  simp only [map_zero, add_zero]

/-- Rank-nullity for `ktMap`, giving the dimension of `K~`. -/
lemma finrank_Ktilde_add (M : LoopModule k F V) :
    Module.finrank F (V0 M) + Module.finrank F (M.Ktilde) =
      Module.finrank F (ResSpace M) := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.ktMap)
  rw [LinearMap.range_eq_top.mpr (ktMap_surjective M), finrank_top] at h
  exact h

/-- `dim K~ = dim V_0 + dim W`. -/
lemma finrank_Ktilde (M : LoopModule k F V) :
    Module.finrank F (M.Ktilde) =
      Module.finrank F (V0 M) + Module.finrank F (W M) := by
  have h := finrank_Ktilde_add M
  rw [finrank_resSpace M] at h
  exact Nat.add_left_cancel h

/-- Rank-nullity for `psi : V_0 × W → V_0`, whose range is `S + im x`. -/
lemma finrank_Kpsi_add (M : LoopModule k F V) :
    Module.finrank F ↥(M.S ⊔ M.imx) + Module.finrank F (M.Kpsi) =
      Module.finrank F (V0 M) + Module.finrank F (W M) := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.psi)
  have hrange : LinearMap.range M.psi = M.S ⊔ M.imx := by
    unfold psi S imx
    rw [LinearMap.range_coprod, sup_comm]
  rw [hrange] at h
  rw [Module.finrank_prod] at h
  exact h

/-- `dim Q = dim ker psi`. -/
lemma finrank_Q (M : LoopModule k F V) :
    Module.finrank F (M.Q) = Module.finrank F (M.Kpsi) :=
  LinearMap.finrank_range_of_inj (qMap_comp_subtype_injective M)

/-- `dim R = dim W`. -/
lemma finrank_R (M : LoopModule k F V) :
    Module.finrank F (M.R) = Module.finrank F (W M) :=
  LinearMap.finrank_range_of_inj (rMap_injective M)

/-- `R ∩ Q` is `range (rMap ∘ ker theta)`, of dimension `dim ker theta`. -/
lemma finrank_R_inf_Q (M : LoopModule k F V) :
    Module.finrank F ↥(M.R ⊓ M.Q) =
      Module.finrank F ↥(LinearMap.ker M.theta) := by
  let f : (LinearMap.ker M.theta) →ₗ[F] ResSpace M :=
    M.rMap.comp (LinearMap.ker M.theta).subtype
  have hrange : LinearMap.range f = M.R ⊓ M.Q := by
    apply Submodule.ext
    intro p
    constructor
    · rintro ⟨z, rfl⟩
      have hz : M.theta (z : W M) = 0 := z.2
      constructor
      · exact ⟨z, rfl⟩
      · apply (mem_Q_iff M (M.rMap z)).mpr
        constructor
        · rw [rMap_apply]
          simp only [Submodule.coe_neg, hz, neg_zero]
        · rw [rMap_apply]
          simp only [Submodule.coe_neg, Submodule.coe_zero, map_zero, zero_add, hz]
    · intro hp
      obtain ⟨hr, hq⟩ := hp
      rcases hr with ⟨z, rfl⟩
      have hz : M.theta z = 0 := by
        have hfirst := ((mem_Q_iff M (M.rMap z)).mp hq).1
        rw [rMap_apply] at hfirst
        exact neg_eq_zero.mp hfirst
      exact ⟨⟨z, hz⟩, rfl⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact rMap_injective M h
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- Rank-nullity for `theta : W → V_0`. -/
lemma finrank_ker_theta_add (M : LoopModule k F V) :
    Module.finrank F ↥(LinearMap.ker M.theta) + Module.finrank F (M.S) =
      Module.finrank F (W M) := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.theta)
  change Module.finrank F (M.S) +
      Module.finrank F ↥(LinearMap.ker M.theta) = Module.finrank F (W M) at h
  rw [Nat.add_comm] at h
  exact h

/-- The dimension identity for `Z~`. -/
lemma finrank_Ztilde_add (M : LoopModule k F V) :
    Module.finrank F (M.Ztilde) +
        Module.finrank F ↥(LinearMap.ker M.theta) =
      Module.finrank F (W M) + Module.finrank F (M.Kpsi) := by
  change Module.finrank F ↥(M.R ⊔ M.Q) +
      Module.finrank F ↥(LinearMap.ker M.theta) = _
  rw [← finrank_R_inf_Q M]
  rw [Submodule.finrank_sup_add_finrank_inf_eq]
  rw [finrank_R, finrank_Q]


/-- Elementary arithmetic for the loop-arrow dimension count. -/
lemma nat_dim_arith {m N r s t k b u z : ℕ}
    (h1 : z + k = N + b) (h2 : b + u = m + N) (h3 : k + s = N)
    (h4 : u + t = r + s) (h5 : t ≤ r) :
    z + (r - t) = m + N := by
  have h4' : u + t = ((r - t) + s) + t := by
    calc
      u + t = r + s := h4
      _ = ((r - t) + t) + s := by rw [Nat.sub_add_cancel h5]
      _ = ((r - t) + s) + t := by
        rw [Nat.add_assoc, Nat.add_assoc]
        congr 1
        exact Nat.add_comm t s
  have hu : u = (r - t) + s := Nat.add_right_cancel h4'
  have h2' : b + ((r - t) + s) = m + N := by
    rw [← hu]
    exact h2
  have h1' : z + (r - t) + (k + s) = N + (b + ((r - t) + s)) := by
    calc
      z + (r - t) + (k + s) = (z + k) + ((r - t) + s) := by ring
      _ = (N + b) + ((r - t) + s) := by rw [h1]
      _ = N + (b + ((r - t) + s)) := by ring
  have hfinal : z + (r - t) + N = (m + N) + N := by
    calc
      z + (r - t) + N = z + (r - t) + (k + s) := by rw [h3]
      _ = N + (b + ((r - t) + s)) := h1'
      _ = N + (m + N) := by rw [h2']
      _ = (m + N) + N := by ring
  exact Nat.add_right_cancel hfinal

/-- The dimension of `Z~` plus `r - dim(S ∩ im x)` equals `dim V_0 + dim W`. -/
lemma finrank_Ztilde_add_sub (M : LoopModule k F V) :
    Module.finrank F (M.Ztilde) +
      (Module.finrank F (LoopModule.imx M) -
        Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M)) =
      Module.finrank F (V0 M) + Module.finrank F (W M) := by
  apply nat_dim_arith
    (m := Module.finrank F (V0 M)) (N := Module.finrank F (W M))
    (r := Module.finrank F (LoopModule.imx M))
    (s := Module.finrank F (LoopModule.S M))
    (t := Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M))
    (k := Module.finrank F ↥(LinearMap.ker M.theta))
    (b := Module.finrank F (M.Kpsi))
    (u := Module.finrank F ↥(LoopModule.S M ⊔ LoopModule.imx M))
    (z := Module.finrank F (M.Ztilde))
  · exact finrank_Ztilde_add M
  · rw [Nat.add_comm]
    exact finrank_Kpsi_add M
  · exact finrank_ker_theta_add M
  · have h := Submodule.finrank_sup_add_finrank_inf_eq (LoopModule.S M) (LoopModule.imx M)
    rw [Nat.add_comm (Module.finrank F ↥(LoopModule.S M))
      (Module.finrank F ↥(LoopModule.imx M))] at h
    exact h
  · exact Submodule.finrank_mono inf_le_right

end Dimension


section ZadDefect

/-- `V` is zero action determined iff `K(A_{0;k}, V) = Z(A_{0;k}, V)`. -/
def IsZad (M : LoopModule k F V) : Prop := M.K = M.Z

/-- The defect `δ(A_{0;k}, V) = dim K - dim Z`. -/
noncomputable def defect (M : LoopModule k F V) [FiniteDimensional F V] : ℕ :=
  Module.finrank F (M.K) - Module.finrank F (M.Z)

/-- The projection of `Z` equals `Z~`. -/
lemma map_proj_Z_eq_Ztilde (M : LoopModule k F V) :
    Submodule.map M.proj M.Z = M.Ztilde := by
  apply le_antisymm (proj_Z_le_Ztilde M)
  change M.R ⊔ M.Q ≤ Submodule.map M.proj M.Z
  exact sup_le (R_le_proj_Z M) (Q_le_proj_Z M)

lemma range_projK (M : LoopModule k F V) :
    LinearMap.range (M.proj.comp (M.K).subtype) = M.Ktilde := by
  ext p
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk]
    exact proj_mem_Ktilde_of_mem_K M k.2
  · intro hp
    obtain ⟨t, ht, hpt⟩ := Ktilde_le_proj_K M p hp
    refine ⟨⟨t, ht⟩, ?_⟩
    change M.proj t = p
    exact hpt

lemma range_projZ (M : LoopModule k F V) :
    LinearMap.range (M.proj.comp (M.Z).subtype) = M.Ztilde := by
  ext p
  constructor
  · rintro ⟨z, hz⟩
    have hmem : M.proj z.1 ∈ Submodule.map M.proj M.Z :=
      Submodule.mem_map.mpr ⟨z.1, z.2, rfl⟩
    rw [map_proj_Z_eq_Ztilde] at hmem
    rw [← hz]
    exact hmem
  · intro hp
    rw [← map_proj_Z_eq_Ztilde] at hp
    rcases Submodule.mem_map.mp hp with ⟨t, ht, hpt⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    change M.proj t = p
    exact hpt

/-- The natural equivalence `ker π|_K ≃ ker π|_Z`, using `K ∩ ker π ⊆ Z`. -/
noncomputable def kerEquiv (M : LoopModule k F V) :
    LinearMap.ker (M.proj.comp (M.K).subtype) ≃ₗ[F]
      LinearMap.ker (M.proj.comp (M.Z).subtype) where
  toFun k := by
    have hkK : (k : K M).1 ∈ M.K := (k : K M).2
    have hkproj : M.proj (k : K M).1 = 0 := by
      have h := k.2
      change M.proj (k : K M).1 = 0 at h
      exact h
    have hkZ : (k : K M).1 ∈ M.Z :=
      mem_Z_of_mem_K_of_proj_eq_zero M hkK hkproj
    refine ⟨⟨(k : K M).1, hkZ⟩, ?_⟩
    change M.proj (k : K M).1 = 0
    exact hkproj
  invFun z := by
    have hzproj : M.proj (z : Z M).1 = 0 := by
      have h := z.2
      change M.proj (z : Z M).1 = 0 at h
      exact h
    have hzK : (z : Z M).1 ∈ M.K := Z_le_K M (z : Z M).2
    refine ⟨⟨(z : Z M).1, hzK⟩, ?_⟩
    change M.proj (z : Z M).1 = 0
    exact hzproj
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c a := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

lemma finrank_ker_proj_eq (M : LoopModule k F V) [FiniteDimensional F V] :
    Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.K).subtype)) =
      Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.Z).subtype)) :=
  LinearEquiv.finrank_eq (kerEquiv M)

lemma finrank_K_eq_Ktilde_add (M : LoopModule k F V) [FiniteDimensional F V] :
    Module.finrank F (M.K) =
      Module.finrank F (M.Ktilde) +
        Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.K).subtype)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.proj.comp (M.K).subtype)
  rw [range_projK] at h
  exact h.symm

lemma finrank_Z_eq_Ztilde_add (M : LoopModule k F V) [FiniteDimensional F V] :
    Module.finrank F (M.Z) =
      Module.finrank F (M.Ztilde) +
        Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.Z).subtype)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.proj.comp (M.Z).subtype)
  rw [range_projZ] at h
  exact h.symm

/-- **Theorem `thm:loop-arrow`**: the exact loop-arrow defect formula
`δ(A_{0;k}, V) = rank(x) - dim(S ∩ im x)`. -/
theorem defect_eq_loop_arrow (M : LoopModule k F V) [FiniteDimensional F V] :
    M.defect =
      Module.finrank F (LoopModule.imx M) -
        Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M) := by
  let cK := Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.K).subtype))
  let cZ := Module.finrank F ↥(LinearMap.ker (M.proj.comp (M.Z).subtype))
  have hc : cK = cZ := finrank_ker_proj_eq M
  have hK : Module.finrank F (M.K) = Module.finrank F (M.Ktilde) + cK :=
    finrank_K_eq_Ktilde_add M
  have hZ : Module.finrank F (M.Z) = Module.finrank F (M.Ztilde) + cZ :=
    finrank_Z_eq_Ztilde_add M
  have hsum : Module.finrank F (M.Z) +
      (Module.finrank F (LoopModule.imx M) -
        Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M)) =
      Module.finrank F (M.K) := by
    calc
      Module.finrank F (M.Z) +
          (Module.finrank F (LoopModule.imx M) -
            Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M))
          = (Module.finrank F (M.Ztilde) + cZ) +
              (Module.finrank F (LoopModule.imx M) -
                Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M)) := by rw [hZ]
      _ = (Module.finrank F (M.Ztilde) +
              (Module.finrank F (LoopModule.imx M) -
                Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M))) + cK := by
            rw [hc]; ring
      _ = (Module.finrank F (V0 M) + Module.finrank F (W M)) + cK := by
            rw [finrank_Ztilde_add_sub M]
      _ = Module.finrank F (M.Ktilde) + cK := by rw [finrank_Ktilde M]
      _ = Module.finrank F (M.K) := hK.symm
  rw [defect, ← hsum, Nat.add_sub_cancel_left]

/-- `IsZad` is equivalent to `defect = 0`. -/
lemma isZad_iff_defect_eq_zero (M : LoopModule k F V) [FiniteDimensional F V] :
    M.IsZad ↔ M.defect = 0 := by
  constructor
  · intro h
    rw [defect, h, Nat.sub_self]
  · intro h0
    have hle : M.Z ≤ M.K := Z_le_K M
    have hdimle : Module.finrank F (M.Z) ≤ Module.finrank F (M.K) :=
      Submodule.finrank_mono hle
    have hle' : Module.finrank F (M.K) ≤ Module.finrank F (M.Z) :=
      Nat.sub_eq_zero_iff_le.mp h0
    have hdim : Module.finrank F (M.Z) = Module.finrank F (M.K) :=
      le_antisymm hdimle hle'
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- **Corollary `cor:loop-arrow-criterion`**: `V` is zero action determined
iff `im x ⊆ S`. -/
theorem isZad_iff (M : LoopModule k F V) [FiniteDimensional F V] :
    M.IsZad ↔ LoopModule.imx M ≤ LoopModule.S M := by
  constructor
  · intro hzad
    have h0 : M.defect = 0 := (isZad_iff_defect_eq_zero M).mp hzad
    rw [defect_eq_loop_arrow] at h0
    have hle1 : Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M) ≤
        Module.finrank F (LoopModule.imx M) := Submodule.finrank_mono inf_le_right
    have hle2 : Module.finrank F (LoopModule.imx M) ≤
        Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M) :=
      Nat.sub_eq_zero_iff_le.mp h0
    have hdim : Module.finrank F ↥(LoopModule.S M ⊓ LoopModule.imx M) =
        Module.finrank F (LoopModule.imx M) := le_antisymm hle1 hle2
    have hinf : LoopModule.S M ⊓ LoopModule.imx M = LoopModule.imx M :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right hdim
    intro v hv
    have hv' : v ∈ LoopModule.S M ⊓ LoopModule.imx M := by
      rw [hinf]
      exact hv
    exact hv'.1
  · intro himx
    apply (isZad_iff_defect_eq_zero M).mpr
    rw [defect_eq_loop_arrow]
    have hinf : LoopModule.S M ⊓ LoopModule.imx M = LoopModule.imx M :=
      inf_eq_right.mpr himx
    rw [hinf, Nat.sub_self]

end ZadDefect

end LoopModule

end LoopArrow
end Zpd
