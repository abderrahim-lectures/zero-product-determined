import Research.Zpd.Dim7Paper
import Research.Zpd.Dim7Kernels

/-!
# Exact affine rank avoidance values for the five normal forms

This module completes the concrete matrix-space part of
`papers/zpd-affine-rank-dim7.tex`: the corrected definition `mA` of
`m(𝒦)` (with the base point required to lie in `V_𝒦`), the sparse-point
lemma `lem:sparse`, the reciprocal-pair lemma `lem:reciprocal`, the lower
bounds `lem:lower-A`, `lem:lower-Ap`, `lem:lower-B`, `lem:lower-C`,
and the exact values `thm:typeA`, `thm:typeB`, `thm:typeC`.

The ambient matrix helpers come from `ZpdPaper` (`Dim7Paper.lean`); the
five normal-form subspaces are compared with `ZpdDim7` (`Dim7Kernels.lean`).
-/

open Matrix
open scoped Matrix

namespace ZpdDim7Exact

open ZpdPaper

variable {K : Type*} [Field K]

/-! ## The corrected affine-avoidance definition -/

/-- `AvoidsV 𝒦 v W`: the affine subspace `v + W` is contained in `V_𝒦`
and every matrix in it has rank at least three.  The containment of the
base point `v` is essential and is part of the paper's definition. -/
def AvoidsV (𝒦 : Submodule K (Mat3 K)) (v : Mat7 K) (W : Submodule K (Mat7 K)) : Prop :=
  W ≤ VK 𝒦 ∧ v ∈ VK 𝒦 ∧ ∀ w ∈ W, RankAtLeast3 (v + w)

/-- `mA 𝒦`: maximal affine dimension of an affine subspace of `V_𝒦`
whose matrices all have rank at least three. -/
noncomputable def mA (𝒦 : Submodule K (Mat3 K)) : ℕ :=
  sSup (insert 0 {d : ℕ | ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
    AvoidsV 𝒦 v W ∧ Module.finrank K W = d})

lemma finrank_mat7_le (W : Submodule K (Mat7 K)) : Module.finrank K W ≤ 49 := by
  calc Module.finrank K W ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le W
    _ = 49 := finrank_Mat7

lemma bddAbove_mA (𝒦 : Submodule K (Mat3 K)) :
    BddAbove (insert 0 {d : ℕ | ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV 𝒦 v W ∧ Module.finrank K W = d}) := by
  refine ⟨49, ?_⟩
  rintro d (rfl | ⟨v, W, _h, rfl⟩)
  · norm_num
  · exact finrank_mat7_le W

/-- A concrete affine subspace gives a lower bound for `mA`. -/
lemma le_mA {𝒦 : Submodule K (Mat3 K)} {v : Mat7 K} {W : Submodule K (Mat7 K)}
    (h : AvoidsV 𝒦 v W) : Module.finrank K W ≤ mA 𝒦 := by
  apply le_csSup (bddAbove_mA 𝒦)
  exact Set.mem_insert_of_mem _ ⟨v, W, h, rfl⟩

/-- To bound `mA` above it suffices to bound every avoiding affine subspace. -/
lemma mA_le_of_forall {𝒦 : Submodule K (Mat3 K)} {D : ℕ}
    (h : ∀ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV 𝒦 v W → Module.finrank K W ≤ D) : mA 𝒦 ≤ D := by
  apply csSup_le
  · exact ⟨0, Set.mem_insert _ _⟩
  · rintro d (rfl | ⟨v, W, hAW, rfl⟩)
    · exact Nat.zero_le D
    · exact h v W hAW

lemma mA_eq_of_bounds {𝒦 : Submodule K (Mat3 K)} {n : ℕ}
    (hlow : ∃ v W, AvoidsV 𝒦 v W ∧ Module.finrank K W = n)
    (hup : ∀ v W, AvoidsV 𝒦 v W → Module.finrank K W ≤ n) : mA 𝒦 = n := by
  apply le_antisymm (mA_le_of_forall hup)
  rcases hlow with ⟨v, W, hAW, hd⟩
  rw [← hd]
  exact le_mA hAW

/-! ## Coordinate subspaces of `M₇(K)` -/

/-- The embedding of `Fin 3 × Fin 3` into `Fin 7 × Fin 7`. -/
def emb3 (p : Fin 3 × Fin 3) : Fin 7 × Fin 7 :=
  (Fin.castLE (by norm_num : 3 ≤ 7) p.1, Fin.castLE (by norm_num : 3 ≤ 7) p.2)

lemma emb3_injective : Function.Injective emb3 := by
  intro p q h
  simp only [emb3, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castLE_injective (by norm_num : 3 ≤ 7) h.1)
    (Fin.castLE_injective (by norm_num : 3 ≤ 7) h.2)

/-- A `7 × 7` matrix vanishing on a prescribed finite set of positions. -/
def coordZero7 (Z : Finset (Fin 7 × Fin 7)) : Submodule K (Mat7 K) where
  carrier := {M | ∀ p ∈ Z, M p.1 p.2 = 0}
  zero_mem' := by intro p _; rfl
  add_mem' := by
    intro M N hM hN p hp
    simp only [Matrix.add_apply, hM p hp, hN p hp, add_zero]
  smul_mem' := by
    intro c M hM p hp
    simp only [Matrix.smul_apply, hM p hp, smul_zero]

@[simp] lemma mem_coordZero7 {Z : Finset (Fin 7 × Fin 7)} {M : Mat7 K} :
    M ∈ coordZero7 (K := K) Z ↔ ∀ p ∈ Z, M p.1 p.2 = 0 := Iff.rfl

/-- `VK (coordSub Z₃)` is the coordinate subspace of matrices vanishing on
the image of `Z₃` under `emb3`. -/
lemma mem_VK_coordSub_iff {Z3 : Finset (Fin 3 × Fin 3)} {M : Mat7 K} :
    M ∈ VK (coordSub (K := K) Z3) ↔
      ∀ p ∈ Z3, M (emb3 p).1 (emb3 p).2 = 0 := by
  constructor
  · intro hM p hp
    have hTL : topLeft M ∈ coordSub (K := K) Z3 := hM
    have h0 := coordSub_entry_eq_zero (K := K) (Z := Z3) hTL hp
    simpa [emb3, topLeft_apply] using h0
  · intro h
    show topLeft M ∈ coordSub (K := K) Z3
    rw [coordSub]
    apply (mem_ker_entryProj (K := K) (Z := Z3)).mpr
    intro p hp
    have h0 := h p hp
    simpa [emb3, topLeft_apply] using h0

lemma VK_coordSub_eq_coordZero7 (Z3 : Finset (Fin 3 × Fin 3)) :
    VK (coordSub (K := K) Z3) = coordZero7 (K := K) (Z3.image emb3) := by
  ext M
  simp only [mem_coordZero7]
  constructor
  · intro hM p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact (mem_VK_coordSub_iff).mp hM q hq
  · intro h
    apply (mem_VK_coordSub_iff).mpr
    intro q hq
    exact h (emb3 q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

lemma card_image_emb3 (Z3 : Finset (Fin 3 × Fin 3)) :
    (Z3.image emb3).card = Z3.card :=
  Finset.card_image_of_injective Z3 emb3_injective

lemma finrank_VK_coordSub_KA : Module.finrank K (VK (KA (K := K))) = 44 := by
  rw [finrank_VK, coordSub_finrank_KA]

lemma finrank_VK_coordSub_KAp : Module.finrank K (VK (KAp (K := K))) = 44 := by
  rw [finrank_VK, coordSub_finrank_KAp]

lemma finrank_VK_coordSub_KB : Module.finrank K (VK (KB (K := K))) = 44 := by
  rw [finrank_VK, coordSub_finrank_KB]

/-! ## Support of a matrix -/

/-- The finite set of positions at which `M` is nonzero. -/
noncomputable def entrySupport (M : Mat7 K) : Finset (Fin 7 × Fin 7) := by
  classical
  exact Finset.univ.filter (fun p => M p.1 p.2 ≠ 0)

/-- The number of nonzero entries of `M`. -/
noncomputable def supportCard (M : Mat7 K) : ℕ := (entrySupport M).card

lemma mem_entrySupport {M : Mat7 K} {p : Fin 7 × Fin 7} :
    p ∈ entrySupport M ↔ M p.1 p.2 ≠ 0 := by
  classical
  simp only [entrySupport, Finset.mem_filter, Finset.mem_univ, true_and]

lemma entrySupport_subset_iff {M : Mat7 K} {S : Finset (Fin 7 × Fin 7)} :
    entrySupport M ⊆ S ↔ ∀ p, p ∉ S → M p.1 p.2 = 0 := by
  constructor
  · intro h p hp
    by_contra hne
    exact hp (h (by rw [mem_entrySupport]; exact hne))
  · intro h p hp
    rw [mem_entrySupport] at hp
    by_contra hmem
    exact hp (h p hmem)

/-- A matrix with at most two nonzero entries has rank at most two. -/
lemma rank_le_two_of_supportCard_le_two {M : Mat7 K} (h : supportCard M ≤ 2) :
    M.rank ≤ 2 := by
  classical
  let s : Finset (Fin 7) := Finset.univ.filter (fun i => ∃ j, M i j ≠ 0)
  have hsub : Function.support M.row ⊆ (s : Set (Fin 7)) := by
    intro i hi
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnone
    push_neg at hnone
    apply hi
    funext j
    exact hnone j
  have h1 : M.rank ≤ s.card := Matrix.rank_le_card_of_support_subset M s hsub
  have hs_eq : s = (entrySupport M).image Prod.fst := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(i, j), by rw [mem_entrySupport]; exact hj, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, mem_entrySupport.mp hp⟩
  have h2 : s.card ≤ (entrySupport M).card := by
    rw [hs_eq]
    exact Finset.card_image_le
  have h3 : (entrySupport M).card ≤ 2 := h
  exact le_trans h1 (le_trans h2 h3)

/-! ## The sparse point lemma (coordinate form) -/

section CoordinateSelection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The submodule of functions vanishing on a finite set `Z`. -/
def zeroCoord (Z : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i ∈ Z, x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    simp only [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    simp only [Pi.smul_apply, hx i hi, smul_zero]

@[simp] lemma mem_zeroCoord {Z : Finset ι} {x : ι → K} :
    x ∈ zeroCoord (K := K) Z ↔ ∀ i ∈ Z, x i = 0 := Iff.rfl

/-- The coordinate functional on `K^ι`. -/
def coordFun (j : ι) : (ι → K) →ₗ[K] K := LinearMap.proj j

/-- If a subspace `W` has a nonzero `j`-th coordinate, intersecting with the
hyperplane `x j = 0` lowers the dimension by exactly one. -/
private lemma finrank_inf_ker_coordFun {W : Submodule K (ι → K)} {j : ι}
    (h : ∃ w ∈ W, w j ≠ 0) :
    Module.finrank K (W ⊓ LinearMap.ker (coordFun (K := K) j) : Submodule K (ι → K)) =
      Module.finrank K W - 1 := by
  let φ : W →ₗ[K] K := (coordFun (K := K) j).comp W.subtype
  have hφ : ∃ w : W, φ w ≠ 0 := by
    rcases h with ⟨w, hw, hj⟩
    exact ⟨⟨w, hw⟩, hj⟩
  have hrange : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro c
    rcases hφ with ⟨w, hw⟩
    refine ⟨(c / φ w) • w, ?_⟩
    simp only [LinearMap.map_smul, smul_eq_mul]
    field_simp [hw]
  let Ksub : Submodule K (ι → K) := W ⊓ LinearMap.ker (coordFun (K := K) j)
  have hker : LinearMap.ker φ ≃ₗ[K] Ksub :=
    { toFun := fun x =>
        ⟨x.1.1, ⟨x.1.2, by
          have hx : (coordFun (K := K) j) x.1.1 = 0 := LinearMap.mem_ker.mp x.2
          exact LinearMap.mem_ker.mpr hx⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, (Submodule.mem_inf.mp y.2).1⟩, by
          have hy : (coordFun (K := K) j) y.1 = 0 :=
            LinearMap.mem_ker.mp (Submodule.mem_inf.mp y.2).2
          exact LinearMap.mem_ker.mpr hy⟩
      map_add' := by intro a b; ext; rfl
      map_smul' := by intro c a; ext; rfl
      left_inv := by intro x; ext; rfl
      right_inv := by intro y; ext; rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at hrn
  have htop : Module.finrank K (⊤ : Submodule K K) = 1 := by
    simpa using Module.finrank_self (R := K)
  rw [htop] at hrn
  rw [← hker.finrank_eq]
  have hfinW : Module.finrank K W = Module.finrank K (LinearMap.ker φ) + 1 := by
    rw [← hrn, Nat.add_comm]
  exact (Nat.sub_eq_of_eq_add hfinW).symm

/-- Choose a finite set `F` of coordinates, disjoint from `Z`, on which the
restriction map of `W` is injective.  Its cardinality is `dim W`. -/
lemma exists_coord_finset (W : Submodule K (ι → K)) (Z : Finset ι)
    (hWZ : ∀ w ∈ W, ∀ i ∈ Z, w i = 0) :
    ∃ F : Finset ι, Disjoint F Z ∧ F.card = Module.finrank K W ∧
      ∀ w ∈ W, (∀ i ∈ F, w i = 0) → w = 0 := by
  suffices hmain : ∀ d : ℕ, ∀ W : Submodule K (ι → K), ∀ Z : Finset ι,
      Module.finrank K W = d →
      (∀ w ∈ W, ∀ i ∈ Z, w i = 0) →
      ∃ F : Finset ι, Disjoint F Z ∧ F.card = d ∧
        ∀ w ∈ W, (∀ i ∈ F, w i = 0) → w = 0 from
    hmain _ W Z rfl hWZ
  intro d
  induction d with
  | zero =>
      intro W Z hdim hWZ
      refine ⟨∅, by simp, ?_, ?_⟩
      · rw [Finset.card_empty, ← hdim]
      · intro w hw _
        have hbot : W = ⊥ := by
          exact (Submodule.finrank_eq_zero).mp hdim
        have hw0 : w ∈ (⊥ : Submodule K (ι → K)) := by
          rw [← hbot]
          exact hw
        exact (Submodule.mem_bot (R := K)).mp hw0
  | succ d ih =>
      intro W Z hdim hWZ
      have hne : W ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank K W = 0 := by
          rw [hbot]
          exact finrank_bot K (ι → K)
        rw [hdim] at h0
        exact Nat.succ_ne_zero d h0
      obtain ⟨w0, hw0, hw0ne⟩ : ∃ w ∈ W, w ≠ 0 := by
        by_contra hno
        push_neg at hno
        apply hne
        ext w
        constructor
        · intro hw
          exact hno w hw
        · intro hw
          rw [Submodule.mem_bot] at hw
          rw [hw]
          exact W.zero_mem
      have hcoord : ∃ j : ι, w0 j ≠ 0 := by
        by_contra hno
        push_neg at hno
        apply hw0ne
        funext j
        exact hno j
      rcases hcoord with ⟨j, hj⟩
      have hjZ : j ∉ Z := by
        intro hjZ
        exact hj (hWZ w0 hw0 j hjZ)
      let W' : Submodule K (ι → K) := W ⊓ LinearMap.ker (coordFun (K := K) j)
      have hdim' : Module.finrank K W' = d := by
        have h1 := finrank_inf_ker_coordFun (K := K) (W := W) (j := j) ⟨w0, hw0, hj⟩
        change Module.finrank K W' = d
        rw [show W' = (W ⊓ LinearMap.ker (coordFun (K := K) j) : Submodule K (ι → K)) from rfl, h1, hdim]
        exact Nat.succ_sub_one d
      have hW'Z' : ∀ w ∈ W', ∀ i ∈ insert j Z, w i = 0 := by
        intro w hw i hi
        rcases Finset.mem_insert.mp hi with hij | hiZ
        · have hwker : w ∈ LinearMap.ker (coordFun (K := K) j) :=
            (Submodule.mem_inf.mp hw).2
          have hwj : (coordFun (K := K) j) w = 0 := LinearMap.mem_ker.mp hwker
          rw [hij]
          exact hwj
        · exact hWZ w (Submodule.mem_inf.mp hw).1 i hiZ
      obtain ⟨F', hdisj', hcard', hinj'⟩ := ih W' (insert j Z) hdim' hW'Z'
      have hjF' : j ∉ F' := by
        intro hjF'
        exact Finset.disjoint_left.mp hdisj' hjF' (Finset.mem_insert_self j Z)
      have hF'Z : Disjoint F' Z := by
        apply Finset.disjoint_left.mpr
        intro x hxF' hxZ
        exact Finset.disjoint_left.mp hdisj' hxF' (Finset.mem_insert_of_mem hxZ)
      refine ⟨insert j F', ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro x hx hxZ
        rcases Finset.mem_insert.mp hx with rfl | hxF'
        · exact hjZ hxZ
        · exact Finset.disjoint_left.mp hF'Z hxF' hxZ
      · rw [Finset.card_insert_of_notMem hjF', hcard']
      · intro w hw hvan
        have hwW : w ∈ W := hw
        have hwj : w j = 0 := hvan j (Finset.mem_insert_self j F')
        have hwW' : w ∈ W' := ⟨hwW, by
          apply LinearMap.mem_ker.mpr
          change (coordFun (K := K) j) w = 0
          exact hwj⟩
        apply hinj' w hwW'
        intro i hiF'
        exact hvan i (Finset.mem_insert_of_mem hiF')

end CoordinateSelection

/-- Sparse point lemma in the coordinate subspace of `M₇(K)` vanishing on
a set `Z` of positions: every affine subspace of codimension `c` contains
a matrix with at most `c` nonzero entries. -/
theorem sparse_point_position {Z : Finset (Fin 7 × Fin 7)} {v : Mat7 K}
    {W : Submodule K (Mat7 K)} (hW : W ≤ coordZero7 (K := K) Z)
    (hv : v ∈ coordZero7 (K := K) Z) :
    ∃ w ∈ W, supportCard (v + w) ≤ 49 - Z.card - Module.finrank K W := by
  classical
  let e : Mat7 K ≃ₗ[K] (Fin 7 × Fin 7 → K) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of (fun i j => f (i, j))
      map_add' := by intro M N; funext p; rfl
      map_smul' := by intro c M; funext p; rfl
      left_inv := by intro M; ext i j; rfl
      right_inv := by intro f; funext p; rfl }
  let Wf : Submodule K (Fin 7 × Fin 7 → K) := W.map e.toLinearMap
  have hWfZ : ∀ x ∈ Wf, ∀ i ∈ Z, x i = 0 := by
    intro x hx i hi
    rcases hx with ⟨w, hwW, rfl⟩
    exact (mem_coordZero7.mp (hW hwW)) i hi
  have hdim : Module.finrank K Wf = Module.finrank K W := by
    exact LinearEquiv.finrank_map_eq e W
  obtain ⟨F, hFZ, hFcard, hinj⟩ :=
    exists_coord_finset (K := K) (W := Wf) (Z := Z) hWfZ
  let R : Wf →ₗ[K] (F → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := by intro x y; funext i; rfl
      map_smul' := by intro c x; funext i; rfl }
  have hRinj : Function.Injective R := by
    intro x y hxy
    apply Subtype.ext
    have hdiff : x.1 - y.1 ∈ Wf := Wf.sub_mem x.2 y.2
    have hvan : ∀ i ∈ F, (x.1 - y.1) i = 0 := by
      intro i hi
      have h := congrFun hxy ⟨i, hi⟩
      change x.1 i = y.1 i at h
      simp only [Pi.sub_apply, h, sub_self]
    have h0 := hinj (x.1 - y.1) hdiff hvan
    exact sub_eq_zero.mp h0
  have hfin : Module.finrank K Wf = Module.finrank K (F → K) := by
    rw [Module.finrank_fintype_fun_eq_card, ← hFcard]
    exact (Fintype.card_coe F).symm
  have hRsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hRinj
  let g : F → K := fun i => - (e v) i.1
  obtain ⟨x, hx⟩ := hRsurj g
  rcases Submodule.mem_map.mp x.2 with ⟨w, hwW, hwe⟩
  refine ⟨w, hwW, ?_⟩
  have hvw_zero_F : ∀ i ∈ F, (v + w) i.1 i.2 = 0 := by
    intro i hi
    have hcoord : (e w) i = g ⟨i, hi⟩ := by
      have hx' : x.1 i = g ⟨i, hi⟩ := congrFun hx ⟨i, hi⟩
      have hwe_i : (e w) i = x.1 i := congrFun hwe i
      rw [hwe_i, hx']
    have hneg : (e v) i = -(e w) i := by
      have hg : g ⟨i, hi⟩ = -(e v) i := rfl
      rw [← hcoord] at hg
      exact (neg_eq_iff_eq_neg).mp hg.symm
    have hexp : e (v + w) = e v + e w := map_add e v w
    change (e (v + w)) i = 0
    rw [hexp, Pi.add_apply, hneg, neg_add_cancel]
  have hvz : ∀ p ∈ Z, v p.1 p.2 = 0 := mem_coordZero7.mp hv
  have hwz : ∀ p ∈ Z, w p.1 p.2 = 0 := mem_coordZero7.mp (hW hwW)
  have hsub : entrySupport (v + w) ⊆ Finset.univ \ (F ∪ Z) := by
    apply entrySupport_subset_iff.mpr
    intro p hp
    have hpU : p ∈ F ∪ Z := by
      by_contra hnot
      exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hnot⟩)
    rcases Finset.mem_union.mp hpU with hpF | hpZ
    · have h0 := hvw_zero_F p hpF
      simpa [Matrix.add_apply] using h0
    · simp only [Matrix.add_apply, hvz p hpZ, hwz p hpZ, add_zero]
  have hcardle : (entrySupport (v + w)).card ≤ (Finset.univ \ (F ∪ Z)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod] at hcardle
  have h49 : Fintype.card (Fin 7) * Fintype.card (Fin 7) = 49 := by norm_num
  rw [h49] at hcardle
  have hFcardW : F.card = Module.finrank K W := by
    rw [hFcard, hdim]
  have hFZcard : (F ∪ Z).card = Module.finrank K W + Z.card := by
    rw [Finset.card_union_of_disjoint hFZ, hFcardW]
  rw [hFZcard] at hcardle
  have harith : 49 - (Module.finrank K W + Z.card) =
      49 - Z.card - Module.finrank K W := by
    rw [Nat.add_comm (Module.finrank K W) Z.card, Nat.sub_add_eq]
  exact hcardle.trans_eq harith

/-! ## Helper lemmas for coordinate membership in `V_𝒦` -/

/-- The `7 × 7` matrix unit `E_{ij}` lies in `V_𝒦` whenever `(i,j)` is a
border position (outside the top-left `3 × 3` block). -/
lemma single_mem_VK_border {𝒦 : Submodule K (Mat3 K)} {i j : Fin 7} {a : K}
    (h : ¬ (i.val < 3 ∧ j.val < 3)) :
    Matrix.single i j a ∈ VK 𝒦 := by
  apply single_mem_VK_left
  rw [topLeft_single_of_border i j h]
  exact Submodule.zero_mem _

/-- A top-left matrix unit whose position is not forbidden by `Z3` lies in
`VK (coordSub Z3)`. -/
lemma single_mem_VK_top {Z3 : Finset (Fin 3 × Fin 3)} {i j : Fin 3} {a : K}
    (h : (i, j) ∉ Z3) :
    Matrix.single (Fin.castLE (by norm_num : 3 ≤ 7) i)
      (Fin.castLE (by norm_num : 3 ≤ 7) j) a ∈ VK (coordSub (K := K) Z3) := by
  apply single_mem_VK_left
  have htop : topLeft (K := K)
      (Matrix.single (Fin.castLE (by norm_num : 3 ≤ 7) i)
        (Fin.castLE (by norm_num : 3 ≤ 7) j) a) = Matrix.single i j a := by
    have h0 := topLeft_single_of_lt (K := K)
      (Fin.castLE (by norm_num : 3 ≤ 7) i)
      (Fin.castLE (by norm_num : 3 ≤ 7) j)
      (by simpa using i.isLt) (by simpa using j.isLt) a
    have hsub : ((⟨(Fin.castLE (by norm_num : 3 ≤ 7) i).val,
        by simpa using i.isLt⟩ : Fin 3) = i) := by ext; rfl
    have hsub2 : ((⟨(Fin.castLE (by norm_num : 3 ≤ 7) j).val,
        by simpa using j.isLt⟩ : Fin 3) = j) := by ext; rfl
    rw [h0]
    ext u v
    simp only [Matrix.single_apply]
    rw [hsub, hsub2]
  rw [htop]
  exact single_mem_coordSub (K := K) h

/-- Deliberate zero of a forbidden top-left entry. -/
lemma topLeft_entry_zero_of_mem {Z3 : Finset (Fin 3 × Fin 3)} {M : Mat7 K}
    (hM : M ∈ VK (coordSub (K := K) Z3)) {p : Fin 3 × Fin 3} (hp : p ∈ Z3) :
    M (Fin.castLE (by norm_num : 3 ≤ 7) p.1)
      (Fin.castLE (by norm_num : 3 ≤ 7) p.2) = 0 := by
  have hTL : topLeft M ∈ coordSub (K := K) Z3 := hM
  have h0 := coordSub_entry_eq_zero (K := K) (Z := Z3) hTL hp
  simpa [topLeft_apply] using h0

/-! ## Lower bounds `lem:lower-A` to `lem:lower-C` -/

/-- Base point for the `K_A` flat. -/
noncomputable def vKAx : Mat7 K :=
  Matrix.single 0 3 (1 : K) + Matrix.single 1 1 1 + Matrix.single 3 0 1

/-- Linear map cutting out the `K_A` flat. -/
noncomputable def ΦKAx : Mat7 K →ₗ[K] (Fin 3 → K) := coordMap7 (K := K) pKA

noncomputable def pKAp : Fin 3 → Fin 7 × Fin 7 := ![(0, 3), (2, 1), (3, 0)]
noncomputable def ΦKAp : Mat7 K →ₗ[K] (Fin 3 → K) := coordMap7 (K := K) pKAp
noncomputable def vKAp : Mat7 K :=
  Matrix.single 0 3 (1 : K) + Matrix.single 2 1 1 + Matrix.single 3 0 1

noncomputable def pKB : Fin 4 → Fin 7 × Fin 7 := ![(0, 1), (1, 0), (1, 3), (2, 3)]
noncomputable def ΦKB : Mat7 K →ₗ[K] (Fin 4 → K) := coordMap7 (K := K) pKB
noncomputable def vKB : Mat7 K :=
  Matrix.single 0 1 (1 : K) + Matrix.single 1 0 1 + Matrix.single 2 3 1

noncomputable def pKC : Fin 3 → Fin 7 × Fin 7 := ![(0, 1), (2, 1), (2, 3)]
noncomputable def ΦKC : Mat7 K →ₗ[K] (Fin 3 → K) := coordMap7 (K := K) pKC
noncomputable def vKC : Mat7 K :=
  Matrix.single 0 1 (1 : K) + Matrix.single 1 0 1 + Matrix.single 2 3 1

lemma vKAx_mem : vKAx (K := K) ∈ VK (KA (K := K)) := by
  unfold vKAx
  have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KA (K := K)) (by norm_num)
  have h1 : Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKA) (i := 1) (j := 1) (by
      simp only [ZKA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KA (K := K)) (by norm_num)
  exact (VK (KA (K := K))).add_mem ((VK (KA (K := K))).add_mem h0 h1) h2

lemma ΦKAx_surj : ∀ f : Fin 3 → K, ∃ M ∈ VK (KA (K := K)), ΦKAx (K := K) M = f := by
  intro f
  let M : Mat7 K := f 0 • Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K)
    + f 1 • Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K)
    + f 2 • Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K)
  have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KA (K := K)) (by norm_num)
  have h1 : Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKA) (i := 1) (j := 1) (by
      simp only [ZKA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KA (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KA (K := K)) (by norm_num)
  have hM : M ∈ VK (KA (K := K)) :=
    (VK (KA (K := K))).add_mem
      ((VK (KA (K := K))).add_mem (Submodule.smul_mem _ (f 0) h0)
        (Submodule.smul_mem _ (f 1) h1)) (Submodule.smul_mem _ (f 2) h2)
  refine ⟨M, hM, ?_⟩
  ext t
  fin_cases t <;> simp [ΦKAx, coordMap7, pKA, M, Matrix.single_apply]

/-- `lem:lower-A` with the base point in `V_{K_A}`. -/
theorem lower_Ax :
    ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV (KA (K := K)) v W ∧ Module.finrank K W = 41 := by
  refine ⟨vKAx, Wfix (KA (K := K)) (ΦKAx (K := K)), ?_, ?_⟩
  · refine ⟨inf_le_left, vKAx_mem, ?_⟩
    intro w hw
    have hwVK : w ∈ VK (KA (K := K)) := (Submodule.mem_inf.mp hw).1
    have hwΦ : ΦKAx (K := K) w = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
    let M : Mat7 K := vKAx + w
    have hMVK : M ∈ VK (KA (K := K)) := (VK (KA (K := K))).add_mem vKAx_mem hwVK
    have h00 : M 0 0 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKA) hMVK
        (p := ((0 : Fin 3), (0 : Fin 3))) (by
          simp only [ZKA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h01 : M 0 1 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKA) hMVK
        (p := ((0 : Fin 3), (1 : Fin 3))) (by
          simp only [ZKA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h10 : M 1 0 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKA) hMVK
        (p := ((1 : Fin 3), (0 : Fin 3))) (by
          simp only [ZKA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have hw03 : w 0 3 = 0 := by
      have := congrFun hwΦ 0; simpa [ΦKAx, coordMap7, pKA] using this
    have hw11 : w 1 1 = 0 := by
      have := congrFun hwΦ 1; simpa [ΦKAx, coordMap7, pKA] using this
    have hw30 : w 3 0 = 0 := by
      have := congrFun hwΦ 2; simpa [ΦKAx, coordMap7, pKA] using this
    have h03 : M 0 3 = 1 := by simp [M, vKAx, hw03]
    have h11 : M 1 1 = 1 := by simp [M, vKAx, hw11]
    have h30 : M 3 0 = 1 := by simp [M, vKAx, hw30]
    have hdet : (M.submatrix ![0, 1, 3] ![0, 1, 3]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [h00, h01, h10, h03, h11, h30]
    exact rankAtLeast3_of_det_ne_zero M ![0, 1, 3] ![0, 1, 3] hdet
  · have h := finrank_Wfix (K := K) (c := 3) (𝒦 := KA) coordSub_finrank_KA
      (ΦKAx (K := K)) ΦKAx_surj
    simpa using h

lemma vKAp_mem : vKAp (K := K) ∈ VK (KAp (K := K)) := by
  unfold vKAp
  have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KAp (K := K)) (by norm_num)
  have h1 : Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKAp) (i := 2) (j := 1) (by
      simp only [ZKAp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KAp (K := K)) (by norm_num)
  exact (VK (KAp (K := K))).add_mem ((VK (KAp (K := K))).add_mem h0 h1) h2

lemma ΦKAp_surj : ∀ f : Fin 3 → K, ∃ M ∈ VK (KAp (K := K)), ΦKAp (K := K) M = f := by
  intro f
  let M : Mat7 K := f 0 • Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K)
    + f 1 • Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K)
    + f 2 • Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K)
  have h0 : Matrix.single (0 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KAp (K := K)) (by norm_num)
  have h1 : Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKAp) (i := 2) (j := 1) (by
      simp only [ZKAp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (3 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KAp (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KAp (K := K)) (by norm_num)
  have hM : M ∈ VK (KAp (K := K)) :=
    (VK (KAp (K := K))).add_mem
      ((VK (KAp (K := K))).add_mem (Submodule.smul_mem _ (f 0) h0)
        (Submodule.smul_mem _ (f 1) h1)) (Submodule.smul_mem _ (f 2) h2)
  refine ⟨M, hM, ?_⟩
  ext t
  fin_cases t <;> simp [ΦKAp, coordMap7, pKAp, M, Matrix.single_apply]

/-- `lem:lower-Ap` for `K_{A'}`. -/
theorem lower_Ap :
    ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV (KAp (K := K)) v W ∧ Module.finrank K W = 41 := by
  refine ⟨vKAp, Wfix (KAp (K := K)) (ΦKAp (K := K)), ?_, ?_⟩
  · refine ⟨inf_le_left, vKAp_mem, ?_⟩
    intro w hw
    have hwVK : w ∈ VK (KAp (K := K)) := (Submodule.mem_inf.mp hw).1
    have hwΦ : ΦKAp (K := K) w = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
    let M : Mat7 K := vKAp + w
    have hMVK : M ∈ VK (KAp (K := K)) := (VK (KAp (K := K))).add_mem vKAp_mem hwVK
    have h00 : M 0 0 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKAp) hMVK
        (p := ((0 : Fin 3), (0 : Fin 3))) (by
          simp only [ZKAp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h01 : M 0 1 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKAp) hMVK
        (p := ((0 : Fin 3), (1 : Fin 3))) (by
          simp only [ZKAp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h20 : M 2 0 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKAp) hMVK
        (p := ((2 : Fin 3), (0 : Fin 3))) (by
          simp only [ZKAp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have hw03 : w 0 3 = 0 := by
      have := congrFun hwΦ 0; simpa [ΦKAp, coordMap7, pKAp] using this
    have hw21 : w 2 1 = 0 := by
      have := congrFun hwΦ 1; simpa [ΦKAp, coordMap7, pKAp] using this
    have hw30 : w 3 0 = 0 := by
      have := congrFun hwΦ 2; simpa [ΦKAp, coordMap7, pKAp] using this
    have h03 : M 0 3 = 1 := by simp [M, vKAp, hw03]
    have h21 : M 2 1 = 1 := by simp [M, vKAp, hw21]
    have h30 : M 3 0 = 1 := by simp [M, vKAp, hw30]
    have hdet : (M.submatrix ![0, 2, 3] ![0, 1, 3]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [h00, h01, h20, h03, h21, h30]
    exact rankAtLeast3_of_det_ne_zero M ![0, 2, 3] ![0, 1, 3] hdet
  · have h := finrank_Wfix (K := K) (c := 3) (𝒦 := KAp) coordSub_finrank_KAp
      (ΦKAp (K := K)) ΦKAp_surj
    simpa using h

lemma vKB_mem : vKB (K := K) ∈ VK (KB (K := K)) := by
  unfold vKB
  have h0 : Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKB) (i := 0) (j := 1) (by
      simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h1 : Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKB) (i := 1) (j := 0) (by
      simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KB (K := K)) (by norm_num)
  exact (VK (KB (K := K))).add_mem ((VK (KB (K := K))).add_mem h0 h1) h2

lemma ΦKB_surj : ∀ f : Fin 4 → K, ∃ M ∈ VK (KB (K := K)), ΦKB (K := K) M = f := by
  intro f
  let M : Mat7 K := f 0 • Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K)
    + f 1 • Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K)
    + f 2 • Matrix.single (1 : Fin 7) (3 : Fin 7) (1 : K)
    + f 3 • Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K)
  have h0 : Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKB) (i := 0) (j := 1) (by
      simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h1 : Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_top (K := K) (Z3 := ZKB) (i := 1) (j := 0) (by
      simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      norm_num)
  have h2 : Matrix.single (1 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KB (K := K)) (by norm_num)
  have h3 : Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KB (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KB (K := K)) (by norm_num)
  have hM : M ∈ VK (KB (K := K)) := by
    refine (VK (KB (K := K))).add_mem ?_ (Submodule.smul_mem _ (f 3) h3)
    refine (VK (KB (K := K))).add_mem ?_ (Submodule.smul_mem _ (f 2) h2)
    exact (VK (KB (K := K))).add_mem (Submodule.smul_mem _ (f 0) h0)
      (Submodule.smul_mem _ (f 1) h1)
  refine ⟨M, hM, ?_⟩
  ext t
  fin_cases t <;> simp [ΦKB, coordMap7, pKB, M, Matrix.single_apply]

/-- `lem:lower-B`. -/
theorem lower_B :
    ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV (KB (K := K)) v W ∧ Module.finrank K W = 40 := by
  refine ⟨vKB, Wfix (KB (K := K)) (ΦKB (K := K)), ?_, ?_⟩
  · refine ⟨inf_le_left, vKB_mem, ?_⟩
    intro w hw
    have hwVK : w ∈ VK (KB (K := K)) := (Submodule.mem_inf.mp hw).1
    have hwΦ : ΦKB (K := K) w = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
    let M : Mat7 K := vKB + w
    have hMVK : M ∈ VK (KB (K := K)) := (VK (KB (K := K))).add_mem vKB_mem hwVK
    have h00 : M 0 0 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKB) hMVK
        (p := ((0 : Fin 3), (0 : Fin 3))) (by
          simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h11 : M 1 1 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKB) hMVK
        (p := ((1 : Fin 3), (1 : Fin 3))) (by
          simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have h21 : M 2 1 = 0 := by
      have h := topLeft_entry_zero_of_mem (K := K) (Z3 := ZKB) hMVK
        (p := ((2 : Fin 3), (1 : Fin 3))) (by
          simp only [ZKB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          norm_num)
      simpa using h
    have hw01 : w 0 1 = 0 := by
      have := congrFun hwΦ 0; simpa [ΦKB, coordMap7, pKB] using this
    have hw10 : w 1 0 = 0 := by
      have := congrFun hwΦ 1; simpa [ΦKB, coordMap7, pKB] using this
    have hw13 : w 1 3 = 0 := by
      have := congrFun hwΦ 2; simpa [ΦKB, coordMap7, pKB] using this
    have hw23 : w 2 3 = 0 := by
      have := congrFun hwΦ 3; simpa [ΦKB, coordMap7, pKB] using this
    have h01 : M 0 1 = 1 := by simp [M, vKB, hw01]
    have h10 : M 1 0 = 1 := by simp [M, vKB, hw10]
    have h13 : M 1 3 = 0 := by simp [M, vKB, hw13]
    have h23 : M 2 3 = 1 := by simp [M, vKB, hw23]
    have hdet : (M.submatrix ![0, 1, 2] ![0, 1, 3]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [h00, h11, h21, h01, h10, h13, h23]
    exact rankAtLeast3_of_det_ne_zero M ![0, 1, 2] ![0, 1, 3] hdet
  · have h := finrank_Wfix (K := K) (c := 4) (𝒦 := KB) coordSub_finrank_KB
      (ΦKB (K := K)) ΦKB_surj
    simpa using h

lemma KC_a_mem :
    Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) +
      Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K) ∈ VK (KC (K := K)) := by
  change topLeft (K := K)
    (Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) +
      Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K)) ∈ KC (K := K)
  rw [KC]
  apply LinearMap.mem_ker.mpr
  ext t
  fin_cases t <;>
    simp [ΦC, topLeft_apply, Matrix.add_apply, Matrix.single_apply]

lemma KC_single11_mem :
    Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KC (K := K)) := by
  change topLeft (K := K) (Matrix.single (1 : Fin 7) (1 : Fin 7) (1 : K)) ∈ KC
  rw [KC]
  apply LinearMap.mem_ker.mpr
  ext t
  fin_cases t <;> simp [ΦC, topLeft_apply, Matrix.single_apply]

lemma KC_single12_mem :
    Matrix.single (1 : Fin 7) (2 : Fin 7) (1 : K) ∈ VK (KC (K := K)) := by
  change topLeft (K := K) (Matrix.single (1 : Fin 7) (2 : Fin 7) (1 : K)) ∈ KC
  rw [KC]
  apply LinearMap.mem_ker.mpr
  ext t
  fin_cases t <;> simp [ΦC, topLeft_apply, Matrix.single_apply]

lemma KC_single21_mem :
    Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K) ∈ VK (KC (K := K)) := by
  change topLeft (K := K) (Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K)) ∈ KC
  rw [KC]
  apply LinearMap.mem_ker.mpr
  ext t
  fin_cases t <;> simp [ΦC, topLeft_apply, Matrix.single_apply]

lemma vKC_mem : vKC (K := K) ∈ VK (KC (K := K)) := by
  have h2 : Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KC (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KC (K := K)) (by norm_num)
  have h := (VK (KC (K := K))).add_mem (KC_a_mem (K := K)) h2
  simpa [vKC, add_assoc] using h

lemma ΦKC_surj : ∀ f : Fin 3 → K, ∃ M ∈ VK (KC (K := K)), ΦKC (K := K) M = f := by
  intro f
  let M : Mat7 K :=
      f 0 • (Matrix.single (0 : Fin 7) (1 : Fin 7) (1 : K) +
        Matrix.single (1 : Fin 7) (0 : Fin 7) (1 : K))
      + f 1 • Matrix.single (2 : Fin 7) (1 : Fin 7) (1 : K)
      + f 2 • Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K)
  have h0 := KC_a_mem (K := K)
  have h1 := KC_single21_mem (K := K)
  have h2 : Matrix.single (2 : Fin 7) (3 : Fin 7) (1 : K) ∈ VK (KC (K := K)) :=
    single_mem_VK_border (K := K) (𝒦 := KC (K := K)) (by norm_num)
  have hM : M ∈ VK (KC (K := K)) := by
    refine (VK (KC (K := K))).add_mem ?_ (Submodule.smul_mem _ (f 2) h2)
    exact (VK (KC (K := K))).add_mem (Submodule.smul_mem _ (f 0) h0)
      (Submodule.smul_mem _ (f 1) h1)
  refine ⟨M, hM, ?_⟩
  ext t
  fin_cases t <;>
    simp [ΦKC, coordMap7, pKC, M, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply]

/-- `lem:lower-C`. -/
theorem lower_C :
    ∃ (v : Mat7 K) (W : Submodule K (Mat7 K)),
      AvoidsV (KC (K := K)) v W ∧ Module.finrank K W = 41 := by
  refine ⟨vKC, Wfix (KC (K := K)) (ΦKC (K := K)), ?_, ?_⟩
  · refine ⟨inf_le_left, vKC_mem, ?_⟩
    intro w hw
    have hwVK : w ∈ VK (KC (K := K)) := (Submodule.mem_inf.mp hw).1
    have hwΦ : ΦKC (K := K) w = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
    let M : Mat7 K := vKC + w
    have hMVK : M ∈ VK (KC (K := K)) := (VK (KC (K := K))).add_mem vKC_mem hwVK
    have hTL : topLeft M ∈ KC (K := K) := hMVK
    have hp := KC_props (K := K) hTL
    have h00 : M 0 0 = 0 := by simpa using hp.1
    have h20 : M 2 0 = 0 := by
      have h := hp.2.2.1
      simpa using h
    have hw01 : w 0 1 = 0 := by
      have := congrFun hwΦ 0; simpa [ΦKC, coordMap7, pKC] using this
    have hw21 : w 2 1 = 0 := by
      have := congrFun hwΦ 1; simpa [ΦKC, coordMap7, pKC] using this
    have hw23 : w 2 3 = 0 := by
      have := congrFun hwΦ 2; simpa [ΦKC, coordMap7, pKC] using this
    have h01 : M 0 1 = 1 := by simp [M, vKC, hw01]
    have h10 : M 1 0 = 1 := by
      have hsym : M 1 0 = M 0 1 := by
        have h := hp.2.2.2.2
        simpa [topLeft_apply] using h.symm
      rw [hsym, h01]
    have h21 : M 2 1 = 0 := by simp [M, vKC, hw21]
    have h23 : M 2 3 = 1 := by simp [M, vKC, hw23]
    have hdet : (M.submatrix ![0, 1, 2] ![0, 1, 3]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [h00, h20, h01, h10, h21, h23]
    exact rankAtLeast3_of_det_ne_zero M ![0, 1, 2] ![0, 1, 3] hdet
  · have h := finrank_Wfix (K := K) (c := 3) (𝒦 := KC) finrank_KC
      (ΦKC (K := K)) ΦKC_surj
    simpa using h


/-! ## Upper bounds for Type A via the sparse point lemma -/

lemma VK_KA_eq_coordZero7 :
    VK (KA (K := K)) = coordZero7 (K := K) (ZKA.image emb3) :=
  VK_coordSub_eq_coordZero7 ZKA

lemma VK_KAp_eq_coordZero7 :
    VK (KAp (K := K)) = coordZero7 (K := K) (ZKAp.image emb3) :=
  VK_coordSub_eq_coordZero7 ZKAp

lemma card_ZKA_image : (ZKA.image emb3).card = 5 := by
  have h : ZKA.card = 5 := by
    unfold ZKA
    norm_num
  rw [card_image_emb3, h]

lemma card_ZKAp_image : (ZKAp.image emb3).card = 5 := by
  have h : ZKAp.card = 5 := by
    unfold ZKAp
    norm_num
  rw [card_image_emb3, h]

/-- `mA (K_A) ≤ 41` from the sparse point lemma. -/
theorem upper_KA : mA (KA (K := K)) ≤ 41 := by
  apply mA_le_of_forall
  intro v W hAW
  rcases hAW with ⟨hW, hv, hrank⟩
  have hW' : W ≤ coordZero7 (K := K) (ZKA.image emb3) := by
    rw [← VK_KA_eq_coordZero7]
    exact hW
  have hv' : v ∈ coordZero7 (K := K) (ZKA.image emb3) := by
    rw [← VK_KA_eq_coordZero7]
    exact hv
  obtain ⟨w, hwW, hsparse⟩ := sparse_point_position (K := K) hW' hv'
  by_contra hgt
  have h42 : 42 ≤ Module.finrank K W := by
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  rw [card_ZKA_image] at hsparse
  have hle2 : supportCard (v + w) ≤ 2 := by
    have h44 : 49 - 5 - Module.finrank K W ≤ 49 - 5 - 42 :=
      Nat.sub_le_sub_left h42 44
    have h2 : 49 - 5 - 42 = 2 := by norm_num
    exact le_trans hsparse (le_trans h44 (le_of_eq h2))
  have hr2 : (v + w).rank ≤ 2 := rank_le_two_of_supportCard_le_two hle2
  have h3 : 3 ≤ (v + w).rank := hrank w hwW
  have h32 : 3 ≤ 2 := le_trans h3 hr2
  exact (show ¬ (3 : ℕ) ≤ 2 by norm_num) h32

/-- `mA (K_{A'}) ≤ 41` from the sparse point lemma. -/
theorem upper_KAp : mA (KAp (K := K)) ≤ 41 := by
  apply mA_le_of_forall
  intro v W hAW
  rcases hAW with ⟨hW, hv, hrank⟩
  have hW' : W ≤ coordZero7 (K := K) (ZKAp.image emb3) := by
    rw [← VK_KAp_eq_coordZero7]
    exact hW
  have hv' : v ∈ coordZero7 (K := K) (ZKAp.image emb3) := by
    rw [← VK_KAp_eq_coordZero7]
    exact hv
  obtain ⟨w, hwW, hsparse⟩ := sparse_point_position (K := K) hW' hv'
  by_contra hgt
  have h42 : 42 ≤ Module.finrank K W :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  rw [card_ZKAp_image] at hsparse
  have hle2 : supportCard (v + w) ≤ 2 := by
    have h44 : 49 - 5 - Module.finrank K W ≤ 49 - 5 - 42 :=
      Nat.sub_le_sub_left h42 44
    have h2 : 49 - 5 - 42 = 2 := by norm_num
    exact le_trans hsparse (le_trans h44 (le_of_eq h2))
  have hr2 : (v + w).rank ≤ 2 := rank_le_two_of_supportCard_le_two hle2
  have h3 : 3 ≤ (v + w).rank := hrank w hwW
  have h32 : 3 ≤ 2 := le_trans h3 hr2
  exact (show ¬ (3 : ℕ) ≤ 2 by norm_num) h32

/-! ## Compatibility of the two definitions of the five normal forms -/

/-- The `ZpdDim7.KA` space of the model kernel computation is the same
submodule as the paper's `ZpdPaper.KA`. -/
lemma KA_eq_paper : (ZpdDim7.KA (K := K) : Submodule K (Mat3 K)) =
    ZpdPaper.KA (K := K) := by
  ext M
  constructor
  · intro hM
    show M ∈ ZpdPaper.coordSub (K := K) ZpdPaper.ZKA
    rw [ZpdPaper.coordSub]
    apply (ZpdPaper.mem_ker_entryProj).mpr
    intro p hp
    simp only [ZpdPaper.ZKA, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ZpdDim7.mem_KA.mp hM).1
    · exact (ZpdDim7.mem_KA.mp hM).2.1
    · exact (ZpdDim7.mem_KA.mp hM).2.2.1
    · exact (ZpdDim7.mem_KA.mp hM).2.2.2.1
    · exact (ZpdDim7.mem_KA.mp hM).2.2.2.2
  · intro hM
    have h := ZpdPaper.mem_ker_entryProj.mp hM
    rw [ZpdDim7.mem_KA]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h (0, 0) (by simp [ZpdPaper.ZKA])
    · exact h (0, 1) (by simp [ZpdPaper.ZKA])
    · exact h (0, 2) (by simp [ZpdPaper.ZKA])
    · exact h (1, 0) (by simp [ZpdPaper.ZKA])
    · exact h (2, 0) (by simp [ZpdPaper.ZKA])

/-- The `ZpdDim7.KAp` space is the paper's `ZpdPaper.KAp`. -/
lemma KAp_eq_paper : (ZpdDim7.KAp (K := K) : Submodule K (Mat3 K)) =
    ZpdPaper.KAp (K := K) := by
  ext M
  constructor
  · intro hM
    show M ∈ ZpdPaper.coordSub (K := K) ZpdPaper.ZKAp
    rw [ZpdPaper.coordSub]
    apply (ZpdPaper.mem_ker_entryProj).mpr
    intro p hp
    simp only [ZpdPaper.ZKAp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ZpdDim7.mem_KAp.mp hM).1
    · exact (ZpdDim7.mem_KAp.mp hM).2.1
    · exact (ZpdDim7.mem_KAp.mp hM).2.2.1
    · exact (ZpdDim7.mem_KAp.mp hM).2.2.2.1
    · exact (ZpdDim7.mem_KAp.mp hM).2.2.2.2
  · intro hM
    have h := ZpdPaper.mem_ker_entryProj.mp hM
    rw [ZpdDim7.mem_KAp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h (0, 0) (by simp [ZpdPaper.ZKAp])
    · exact h (0, 1) (by simp [ZpdPaper.ZKAp])
    · exact h (1, 0) (by simp [ZpdPaper.ZKAp])
    · exact h (1, 1) (by simp [ZpdPaper.ZKAp])
    · exact h (2, 0) (by simp [ZpdPaper.ZKAp])

/-- The `ZpdDim7.KB` space is the paper's `ZpdPaper.KB`. -/
lemma KB_eq_paper : (ZpdDim7.KB (K := K) : Submodule K (Mat3 K)) =
    ZpdPaper.KB (K := K) := by
  ext M
  constructor
  · intro hM
    show M ∈ ZpdPaper.coordSub (K := K) ZpdPaper.ZKB
    rw [ZpdPaper.coordSub]
    apply (ZpdPaper.mem_ker_entryProj).mpr
    intro p hp
    simp only [ZpdPaper.ZKB, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ZpdDim7.mem_KB.mp hM).1
    · exact (ZpdDim7.mem_KB.mp hM).2.1
    · exact (ZpdDim7.mem_KB.mp hM).2.2.1
    · exact (ZpdDim7.mem_KB.mp hM).2.2.2.1
    · exact (ZpdDim7.mem_KB.mp hM).2.2.2.2
  · intro hM
    have h := ZpdPaper.mem_ker_entryProj.mp hM
    rw [ZpdDim7.mem_KB]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h (0, 0) (by simp [ZpdPaper.ZKB])
    · exact h (1, 1) (by simp [ZpdPaper.ZKB])
    · exact h (1, 2) (by simp [ZpdPaper.ZKB])
    · exact h (2, 1) (by simp [ZpdPaper.ZKB])
    · exact h (2, 2) (by simp [ZpdPaper.ZKB])

/-- The `ZpdDim7.KC` space is the paper's `ZpdPaper.KC`. -/
lemma KC_eq_paper : (ZpdDim7.KC (K := K) : Submodule K (Mat3 K)) =
    ZpdPaper.KC (K := K) := by
  ext M
  constructor
  · intro hM
    change M ∈ LinearMap.ker (ZpdPaper.ΦC (K := K))
    apply LinearMap.mem_ker.mpr
    ext t
    fin_cases t <;> simp [ZpdPaper.ΦC]
    · exact (ZpdDim7.mem_KC.mp hM).1
    · exact (ZpdDim7.mem_KC.mp hM).2.1
    · exact (ZpdDim7.mem_KC.mp hM).2.2.1
    · exact (ZpdDim7.mem_KC.mp hM).2.2.2.1
    · exact sub_eq_zero.mpr (ZpdDim7.mem_KC.mp hM).2.2.2.2
  · intro hM
    have hp := ZpdPaper.KC_props (K := K) hM
    rw [ZpdDim7.mem_KC]
    exact hp

/-- The `ZpdDim7.KApp` space is the transpose of `KAp`, hence is the
paper's `ZpdPaper.KApp`. -/
lemma KApp_eq_paper : (ZpdDim7.KApp (K := K) : Submodule K (Mat3 K)) =
    ZpdPaper.KApp (K := K) := by
  ext M
  constructor
  · intro hM
    change M ∈ ZpdPaper.transposeSub (ZpdPaper.KAp (K := K))
    rw [ZpdPaper.mem_transposeSub]
    have h := ZpdDim7.mem_KApp.mp hM
    change Mᵀ ∈ ZpdPaper.KAp (K := K)
    rw [← KAp_eq_paper, ZpdDim7.mem_KAp]
    simp only [Matrix.transpose_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h.1
    · exact h.2.2.2.1
    · exact h.2.1
    · exact h.2.2.2.2
    · exact h.2.2.1
  · intro hM
    have hM' : Mᵀ ∈ ZpdPaper.KAp (K := K) :=
      ZpdPaper.mem_transposeSub.mp hM
    rw [← KAp_eq_paper, ZpdDim7.mem_KAp] at hM'
    rw [ZpdDim7.mem_KApp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hM'.1
      simpa [Matrix.transpose_apply] using this
    · have := hM'.2.2.1
      simpa [Matrix.transpose_apply] using this
    · have := hM'.2.2.2.2
      simpa [Matrix.transpose_apply] using this
    · have := hM'.2.1
      simpa [Matrix.transpose_apply] using this
    · have := hM'.2.2.2.1
      simpa [Matrix.transpose_apply] using this

/-! ## Transpose invariance for the corrected invariant `mA` -/

theorem mA_transpose (𝒦 : Submodule K (Mat3 K)) :
    mA (transposeSub 𝒦) = mA 𝒦 := by
  have key : ∀ (𝒦₁ 𝒦₂ : Submodule K (Mat3 K)),
      (∀ M : Mat7 K, M ∈ VK 𝒦₁ ↔ Mᵀ ∈ VK 𝒦₂) → mA 𝒦₁ ≤ mA 𝒦₂ := by
    intro 𝒦₁ 𝒦₂ hmem
    apply mA_le_of_forall
    intro v W hAW
    rcases hAW with ⟨hW, hv, hrank⟩
    let tr7 : Mat7 K ≃ₗ[K] Mat7 K := Matrix.transposeLinearEquiv (Fin 7) (Fin 7) K K
    let Wt : Submodule K (Mat7 K) := W.map tr7.toLinearMap
    have hWt : Wt ≤ VK 𝒦₂ := by
      intro M hM
      rcases hM with ⟨N, hN, rfl⟩
      have hNmem : N ∈ VK 𝒦₁ := hW hN
      have hNt : Nᵀ ∈ VK 𝒦₂ := (hmem N).mp hNmem
      simpa [tr7] using hNt
    have hvt : vᵀ ∈ VK 𝒦₂ := (hmem v).mp hv
    have hrankt : ∀ w ∈ Wt, RankAtLeast3 (vᵀ + w) := by
      intro w hw
      rcases hw with ⟨u, hu, rfl⟩
      have hvu : 3 ≤ (v + u).rank := hrank u hu
      have hsum : vᵀ + tr7 u = (v + u)ᵀ := by
        ext i j; simp [tr7, Matrix.transpose_apply, Matrix.add_apply]
      change RankAtLeast3 (vᵀ + tr7 u)
      rw [hsum]
      show 3 ≤ ((v + u)ᵀ).rank
      rw [Matrix.rank_transpose]
      exact hvu
    have hfr : Module.finrank K Wt = Module.finrank K W := by
      let e : W ≃ₗ[K] Wt :=
        { toFun := fun u => ⟨tr7 u, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun w => ⟨tr7 w.1, by
            rcases w.2 with ⟨u, hu, huw⟩
            have hw : w.1 = tr7 u := huw.symm
            rw [hw]
            have : tr7 (tr7 u) = u := by
              ext i j; simp [tr7, Matrix.transpose_apply]
            rw [this]
            exact hu⟩
          map_add' := by intro a b; ext; simp [tr7]
          map_smul' := by intro c a; ext; simp [tr7]
          left_inv := by intro u; ext; simp [tr7]
          right_inv := by intro w; ext; simp [tr7] }
      exact e.finrank_eq.symm
    rw [← hfr]
    exact le_mA ⟨hWt, hvt, hrankt⟩
  have h1 : mA (transposeSub 𝒦) ≤ mA 𝒦 := by
    apply key (transposeSub 𝒦) 𝒦
    intro M
    exact mem_VK_transposeSub_iff 𝒦 M
  have h2 : mA 𝒦 ≤ mA (transposeSub 𝒦) := by
    apply key 𝒦 (transposeSub 𝒦)
    intro M
    rw [mem_VK_transposeSub_iff]
    simp only [Matrix.transpose_transpose]
  exact le_antisymm h1 h2

/-- Theorem `thm:typeA`: the exact values for the three Type A normal forms. -/
theorem thm_typeA :
    mA (KA (K := K)) = 41 ∧ mA (KAp (K := K)) = 41 ∧ mA (KApp (K := K)) = 41 := by
  have hKA : mA (KA (K := K)) = 41 := by
    apply le_antisymm (upper_KA (K := K))
    rcases lower_Ax (K := K) with ⟨v, W, hAW, hdim⟩
    rw [← hdim]
    exact le_mA hAW
  have hKAp : mA (KAp (K := K)) = 41 := by
    apply le_antisymm (upper_KAp (K := K))
    rcases lower_Ap (K := K) with ⟨v, W, hAW, hdim⟩
    rw [← hdim]
    exact le_mA hAW
  have hKApp : mA (KApp (K := K)) = 41 := by
    unfold KApp
    rw [mA_transpose (KAp (K := K))]
    exact hKAp
  exact ⟨hKA, hKAp, hKApp⟩

end ZpdDim7Exact
