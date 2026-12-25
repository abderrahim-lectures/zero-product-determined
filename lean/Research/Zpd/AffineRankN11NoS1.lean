import Research.Zpd.AffineRankN11Corners

/-!
# The `s = 1` reduction for `zpd-affine-rank-n11.tex`

This module isolates the linear-algebra reduction from `cor:no-s0` to
`prop:no-s1`.  The finite computational ingredients of the paper's `s = 1`
proof are recorded as explicit `Prop` definitions:

* `S1CodimBound`: for every nonzero pair `(λ_b, λ_c) ∈ F₂¹²`, the subspace
  `M_λ = {A ∈ K_nf : λ_b^T A = 0, A λ_c = 0}` has dimension at most `26`;
* `S1BorderReduction`: if a linear functional on the border space vanishes on
  all rank-at-most-two completions of a rank-two matrix `A`, then its `d`
  coefficient is zero and its `b`/`c` components annihilate the column and
  row spaces of `A`;
* `S1RankTwoD1`: every rank-two matrix has a rank-at-most-two border
  completion with `d = 1`;
* `lem_s1_rank_one`: the already stated `s = 1` rank-one exclusion.

With these four statements, `cor:no-s0` implies `prop:no-s1`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## A generic affine-hyperplane separation lemma -/

/-- In a finite-dimensional `F₂`-vector space, if `T ≤ S` are affine
subspaces and `dim T < dim S`, there is an affine hyperplane `H` of `S`
disjoint from `T`. -/
lemma exists_affine_hyperplane_disjoint {V : Type*} [AddCommGroup V] [Module F2 V]
    [Module.Finite F2 V] (S T : AffineSubspace F2 V)
    (hSne : (↑S : Set V).Nonempty)
    (hTsub : T ≤ S)
    (hlt : Module.finrank F2 T.direction < Module.finrank F2 S.direction) :
    ∃ H : AffineSubspace F2 V,
      H ≤ S ∧ (H : Set V).Nonempty ∧
      Module.finrank F2 H.direction + 1 = Module.finrank F2 S.direction ∧
      ∀ p ∈ H, p ∉ T := by
  rcases hSne with ⟨x0, hx0⟩
  -- Directions: `T.direction < S.direction`.
  have hdirle : T.direction ≤ S.direction := AffineSubspace.direction_le hTsub
  have hdirne : T.direction ≠ S.direction := by
    intro heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hdirlt : T.direction < S.direction :=
    lt_of_le_of_ne hdirle hdirne
  -- Separate a vector of `S.direction` from `T.direction`.
  have hex : ∃ d : V, d ∈ S.direction ∧ d ∉ T.direction := by
    by_contra h
    apply hdirlt.2
    intro d hd
    by_contra hdT
    exact h ⟨d, hd, hdT⟩
  rcases hex with ⟨d0, hd0S, hd0T⟩
  let q := T.direction.mkQ
  have hqd0 : q d0 ≠ 0 := by
    intro hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact hd0T hzero
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F2 hqd0
  let ℓ : Module.Dual F2 V := f.comp q
  have hℓT : ∀ t ∈ T.direction, ℓ t = 0 := by
    intro t ht
    have h0 : q t = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ht
    simp [ℓ, h0]
  have hℓd : ℓ d0 = 1 := by simpa [ℓ, q] using hf
  -- Choose the point `x0` and the constant `c' = 1 + ℓ(t0 - x0)` when `T`
  -- is nonempty; if `T` is empty any constant works.
  by_cases hTne : (↑T : Set V).Nonempty
  · rcases hTne with ⟨t0, ht0⟩
    let c0 : F2 := ℓ (t0 -ᵥ x0)
    let c' : F2 := 1 + c0
    -- Find `e0 ∈ S.direction` with `ℓ e0 = c'`.
    have hexe : ∃ e0 ∈ S.direction, ℓ e0 = c' := by
      rcases f2_eq_zero_or_one c' with hc' | hc'
      · exact ⟨0, S.direction.zero_mem, by rw [map_zero, hc']⟩
      · exact ⟨d0, hd0S, by rw [hℓd, hc']⟩
    rcases hexe with ⟨e0, he0S, hℓe0⟩
    let H : AffineSubspace F2 V :=
      AffineSubspace.mk' (x0 + e0) (S.direction ⊓ LinearMap.ker ℓ)
    have hHsub : H ≤ S := by
      intro p hp
      change p ∈ AffineSubspace.mk' (x0 + e0)
        (S.direction ⊓ LinearMap.ker ℓ) at hp
      rw [AffineSubspace.mem_mk'] at hp
      have hpdir : p - (x0 + e0) ∈ S.direction ⊓ LinearMap.ker ℓ := hp
      have hpdirS : p - (x0 + e0) ∈ S.direction := hpdir.1
      -- p = x0 + ((e0) + (p - (x0 + e0))) with the bracket in S.direction.
      have hmemdir : e0 + (p - (x0 + e0)) ∈ S.direction :=
        S.direction.add_mem he0S hpdirS
      have hv := AffineSubspace.vadd_mem_of_mem_direction hmemdir hx0
      have heq : (e0 + (p - (x0 + e0))) +ᵥ x0 = p := by
        rw [vadd_eq_add]
        abel
      rwa [heq] at hv
    have hHne : (↑H : Set V).Nonempty :=
      ⟨x0 + e0, AffineSubspace.self_mem_mk' (x0 + e0) _⟩
    have hdirH : Module.finrank F2 H.direction + 1 =
        Module.finrank F2 S.direction := by
      rw [show H.direction = S.direction ⊓ LinearMap.ker ℓ by
        rw [AffineSubspace.direction_mk']]
      -- Dimension of the kernel of the restriction of `ℓ` to `S.direction`.
      let res : S.direction →ₗ[F2] F2 :=
        (ℓ.comp (S.direction).subtype)
      have hres_surj : Function.Surjective res := by
        intro x
        rcases f2_eq_zero_or_one x with hx | hx
        · exact ⟨0, by simp [res, hx]⟩
        · refine ⟨⟨d0, hd0S⟩, ?_⟩
          simp [res, hℓd, hx]
      have hquot := LinearMap.finrank_range_add_finrank_ker res
      have hrange : LinearMap.range res = ⊤ :=
        LinearMap.range_eq_top.mpr hres_surj
      rw [hrange, finrank_top] at hquot
      have hmap : (LinearMap.ker res).map (S.direction).subtype =
          (S.direction : Submodule F2 V) ⊓ (LinearMap.ker ℓ : Submodule F2 V) := by
        ext v
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x.2, ?_⟩
          change ℓ x.1 = 0
          have hx0 : res x = 0 := LinearMap.mem_ker.mp hx
          simpa [res] using hx0
        · intro hv
          refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
          apply LinearMap.mem_ker.mpr
          simpa [res] using hv.2
      have hsub : Module.finrank F2 (LinearMap.ker res) =
          Module.finrank F2 ↥((S.direction : Submodule F2 V) ⊓ (LinearMap.ker ℓ : Submodule F2 V)) := by
        rw [← hmap]
        exact (Submodule.finrank_map_subtype_eq (S.direction) (LinearMap.ker res)).symm
      rw [← hsub]
      have hfin1 : Module.finrank F2 F2 = 1 := by rw [Module.finrank_self]
      rw [hfin1] at hquot
      rw [add_comm]
      exact hquot
    refine ⟨H, hHsub, hHne, hdirH, ?_⟩
    intro p hpH hpT
    change p ∈ AffineSubspace.mk' (x0 + e0)
      (S.direction ⊓ LinearMap.ker ℓ) at hpH
    rw [AffineSubspace.mem_mk'] at hpH
    have hℓp : ℓ (p - (x0 + e0)) = 0 :=
      LinearMap.mem_ker.mp hpH.2
    -- Compute `ℓ (p - (x0 + e0)) = ℓ(p - x0) + ℓ(e0)` and `ℓ(p - x0) = c0`.
    have hpS : p ∈ S := hTsub hpT
    have hpx0 : p - x0 ∈ S.direction :=
      AffineSubspace.vsub_mem_direction hpS hx0
    have ht0x0 : t0 - x0 ∈ S.direction :=
      AffineSubspace.vsub_mem_direction (hTsub ht0) hx0
    have hpt0 : p - t0 ∈ T.direction :=
      AffineSubspace.vsub_mem_direction hpT ht0
    have hℓpt0 : ℓ (p - t0) = 0 := hℓT _ hpt0
    have hp_decomp : p - x0 = (p - t0) + (t0 - x0) := by abel
    have hℓpx0 : ℓ (p - x0) = c0 := by
      rw [hp_decomp, map_add, hℓpt0, zero_add]
      rfl
    have hpe : p - (x0 + e0) = (p - x0) - e0 := by abel
    have hzero : ℓ (p - (x0 + e0)) = 1 := by
      rw [hpe, map_sub, hℓpx0, hℓe0]
      simp only [c']
      -- In characteristic two, `c0 - (1 + c0) = 1`.
      calc c0 - (1 + c0) = c0 + (1 + c0) := CharTwo.sub_eq_add c0 (1 + c0)
        _ = (c0 + c0) + 1 := by abel
        _ = 1 := by rw [f2_add_self c0, zero_add]
    rw [hℓp] at hzero
    exact absurd hzero (by norm_num)
  · -- `T` is empty, so any hyperplane of `S` works.
    have hTempty : (↑T : Set V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hTne
    · let H : AffineSubspace F2 V :=
        AffineSubspace.mk' x0 (S.direction ⊓ LinearMap.ker ℓ)
      have hHsub : H ≤ S := by
        intro p hp
        change p ∈ AffineSubspace.mk' x0
          (S.direction ⊓ LinearMap.ker ℓ) at hp
        rw [AffineSubspace.mem_mk'] at hp
        have hpdirS : p - x0 ∈ S.direction := hp.1
        have hv := AffineSubspace.vadd_mem_of_mem_direction hpdirS hx0
        have heq : (p - x0) +ᵥ x0 = p := by rw [vadd_eq_add]; abel
        rwa [heq] at hv
      have hHne : (↑H : Set V).Nonempty :=
        ⟨x0, AffineSubspace.self_mem_mk' x0 _⟩
      have hdirH : Module.finrank F2 H.direction + 1 =
          Module.finrank F2 S.direction := by
        rw [show H.direction = S.direction ⊓ LinearMap.ker ℓ by
          rw [AffineSubspace.direction_mk']]
        let res : S.direction →ₗ[F2] F2 :=
          (ℓ.comp (S.direction).subtype)
        have hres_surj : Function.Surjective res := by
          intro x
          rcases f2_eq_zero_or_one x with hx | hx
          · exact ⟨0, by simp [res, hx]⟩
          · refine ⟨⟨d0, hd0S⟩, ?_⟩
            simp [res, hℓd, hx]
        have hquot := LinearMap.finrank_range_add_finrank_ker res
        have hrange : LinearMap.range res = ⊤ :=
          LinearMap.range_eq_top.mpr hres_surj
        rw [hrange, finrank_top] at hquot
        have hmap : (LinearMap.ker res).map (S.direction).subtype =
            (S.direction : Submodule F2 V) ⊓ (LinearMap.ker ℓ : Submodule F2 V) := by
          ext v
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x.2, ?_⟩
            change ℓ x.1 = 0
            have hx0 : res x = 0 := LinearMap.mem_ker.mp hx
            simpa [res] using hx0
          · intro hv
            refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
            apply LinearMap.mem_ker.mpr
            simpa [res] using hv.2
        have hsub : Module.finrank F2 (LinearMap.ker res) =
            Module.finrank F2 ↥((S.direction : Submodule F2 V) ⊓ (LinearMap.ker ℓ : Submodule F2 V)) := by
          rw [← hmap]
          exact (Submodule.finrank_map_subtype_eq (S.direction) (LinearMap.ker res)).symm
        rw [← hsub]
        have hfin1 : Module.finrank F2 F2 = 1 := by rw [Module.finrank_self]
        rw [hfin1] at hquot
        rw [add_comm]
        exact hquot
      refine ⟨H, hHsub, hHne, hdirH, ?_⟩
      intro p hpH hpT
      have : p ∈ (↑T : Set V) := hpT
      rw [hTempty] at this
      exact this

/-! ## Finite inputs for the `s = 1` reduction -/

/-- The linear space `M_λ = {A ∈ K_nf : λ_b(col A) = 0, λ_c(row A) = 0}`. -/
def MSet (lb lc : Module.Dual F2 (Fin 6 → F2)) : Submodule F2 (KNf F2) where
  carrier := {A : KNf F2 |
    (∀ j : Fin 6, lb (A.1.col j) = 0) ∧ (∀ i : Fin 6, lc (A.1.row i) = 0)}
  add_mem' := by
    intro A B hA hB
    constructor
    · intro j
      have hcol : (A + B).1.col j = A.1.col j + B.1.col j := by
        funext i
        simp [Matrix.col]
      rw [hcol, map_add, hA.1 j, hB.1 j, add_zero]
    · intro i
      have hrow : (A + B).1.row i = A.1.row i + B.1.row i := by
        funext j
        simp [Matrix.row]
      rw [hrow, map_add, hA.2 i, hB.2 i, add_zero]
  zero_mem' := by
    constructor <;> intro _ <;> simp
  smul_mem' := by
    intro a A hA
    constructor
    · intro j
      have hcol : (a • A).1.col j = a • A.1.col j := by
        funext i
        simp [Matrix.col]
      rw [hcol, map_smul, hA.1 j, smul_zero]
    · intro i
      have hrow : (a • A).1.row i = a • A.1.row i := by
        funext j
        simp [Matrix.row]
      rw [hrow, map_smul, hA.2 i, smul_zero]

@[simp]
lemma mem_MSet {lb lc : Module.Dual F2 (Fin 6 → F2)} {A : KNf F2} :
    A ∈ MSet lb lc ↔
      (∀ j : Fin 6, lb (A.1.col j) = 0) ∧ (∀ i : Fin 6, lc (A.1.row i) = 0) :=
  Iff.rfl

/-- Finite input: the dimension bound `dim M_λ ≤ 26` for every nonzero pair
`(λ_b, λ_c)`. -/
def S1CodimBound : Prop :=
  ∀ lb lc : Module.Dual F2 (Fin 6 → F2),
    (lb ≠ 0 ∨ lc ≠ 0) → Module.finrank F2 (MSet lb lc) ≤ 26

/-- Finite input: for the `s = 1` slice `S_K`, all its rank-two points lie in
one fixed space `M_λ` with `(λ_b, λ_c) ≠ (0, 0)` (the pair depending only on
the border map, not on the rank-two point). -/
def S1RankTwoAvoid : Prop :=
  ∀ (π : VNF F2 →ₗ[F2] (Fin 3 → F2)) (b : Fin 3 → F2)
    (q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2)),
    Function.Surjective π → b ≠ 0 → borderImageDim π = 1 →
    Function.Surjective q → q b ≠ 0 →
      ∃ lb lc : Module.Dual F2 (Fin 6 → F2),
        (lb ≠ 0 ∨ lc ≠ 0) ∧
        ∀ A : KNf F2, q (π (KNftoVNF F2 A)) = q b → A.1.rank = 2 →
          A ∈ MSet lb lc

lemma matrix_eq_zero_of_rank_zero {A : Mat6 F2} (h : A.rank = 0) : A = 0 := by
  have hspan : Module.finrank F2
      ↥(Submodule.span F2 (Set.range A.col)) = 0 := by
    rw [Matrix.finrank_span_range_col]
    exact h
  have hbot : Submodule.span F2 (Set.range A.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp hspan
  ext i j
  have hcol : A.col j = 0 := by
    have hmem : A.col j ∈ Submodule.span F2 (Set.range A.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [hbot] at hmem
    simpa using hmem
  have hval := congrFun hcol i
  simpa [Matrix.col] using hval

lemma nat_le_two_cases (n : ℕ) (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
  by_cases h0 : n = 0
  · exact Or.inl h0
  · by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    · right; right
      have hpos : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      have hlt : 1 < n := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
      have hge2 : 2 ≤ n := Nat.succ_le_of_lt hlt
      exact le_antisymm h hge2

/-- `cor:no-s0` together with the stated finite inputs implies `prop:no-s1`. -/
theorem prop_no_s1_of_inputs (h0 : cor_no_s0) (hro : lem_s1_rank_one)
    (hcod : S1CodimBound) (hrt : S1RankTwoAvoid) : prop_no_s1 := by
  intro π b hπsurj hb hdim hfib
  let W : Submodule F2 (Fin 3 → F2) :=
    LinearMap.range (π.comp (borderUtoVNF F2))
  have hWfin : Module.finrank F2 W = 1 := hdim
  have hquotW : Module.finrank F2 ((Fin 3 → F2) ⧸ W) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank W
    have h3 : Module.finrank F2 (Fin 3 → F2) = 3 := by
      rw [Module.finrank_fin_fun]
    rw [hWfin, h3] at h
    linarith
  let eQ : ((Fin 3 → F2) ⧸ W) ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq ((Fin 3 → F2) ⧸ W) (Fin 2 → F2)
      (by rw [hquotW, Module.finrank_fin_fun])
  let q : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2) :=
    eQ.toLinearMap.comp (Submodule.mkQ W)
  have hqsurj : Function.Surjective q := by
    intro y
    obtain ⟨r, hr⟩ := eQ.surjective y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W r
    exact ⟨x, by simpa [q] using hr⟩
  have hqker : LinearMap.ker q = W := by
    ext x
    constructor
    · intro hx
      have h0 : eQ (Submodule.mkQ W x) = 0 := by
        have hx0 : q x = 0 := LinearMap.mem_ker.mp hx
        simpa [q] using hx0
      have hqx : Submodule.mkQ W x = 0 := eQ.map_eq_zero_iff.mp h0
      exact (Submodule.Quotient.mk_eq_zero W).mp hqx
    · intro hx
      change q x = 0
      have hqx : Submodule.mkQ W x = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr hx
      simp [q, hqx]
  have hc : q b ≠ 0 := by
    intro hq0
    have hbW : b ∈ W := by
      have hmemker : b ∈ LinearMap.ker q := by
        rw [LinearMap.mem_ker]
        exact hq0
      rw [hqker] at hmemker
      exact hmemker
    rcases LinearMap.mem_range.mp hbW with ⟨B, hBval⟩
    have hM : π (borderUtoVNF F2 B) = b := hBval
    have h3 := hfib (borderUtoVNF F2 B) hM
    have h2 := border_rank_le_two B.2
    change 3 ≤ (B.1).rank at h3
    change (B.1).rank ≤ 2 at h2
    linarith
  let πK : KNf F2 →ₗ[F2] (Fin 3 → F2) := π.comp (KNftoVNF F2)
  let ψ : KNf F2 →ₗ[F2] (Fin 2 → F2) := q.comp πK
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx⟩ := hqsurj y
    obtain ⟨M, hM⟩ := hπsurj x
    have hMdecomp : M.1 ∈ (KNf F2).map (emb6to7Linear F2) ⊔ borderU F2 := by
      rw [← VNF_eq_sup_emb_borderU]
      exact M.2
    rcases Submodule.mem_sup.mp hMdecomp with ⟨Aemb, hAemb, B, hB, hAB⟩
    rcases Submodule.mem_map.mp hAemb with ⟨A, hAK, rfl⟩
    refine ⟨⟨A, hAK⟩, ?_⟩
    have hB0 : q (π (borderUtoVNF F2 ⟨B, hB⟩)) = 0 := by
      have hmemker : π (borderUtoVNF F2 ⟨B, hB⟩) ∈ LinearMap.ker q := by
        rw [hqker]
        exact ⟨⟨B, hB⟩, rfl⟩
      exact LinearMap.mem_ker.mp hmemker
    have hMsplit : M = KNftoVNF F2 ⟨A, hAK⟩ +
        borderUtoVNF F2 ⟨B, hB⟩ := by
      apply Subtype.ext
      change M.1 = emb6to7 A + B
      rw [← hAB]
      simp only [emb6to7Linear_apply]
    have hπM : π M = x := hM
    calc ψ ⟨A, hAK⟩ = q (π (KNftoVNF F2 ⟨A, hAK⟩)) := rfl
      _ = q (π (KNftoVNF F2 ⟨A, hAK⟩)) +
            q (π (borderUtoVNF F2 ⟨B, hB⟩)) := by
            rw [hB0, add_zero]
      _ = q (π M) := by rw [hMsplit, map_add, map_add]
      _ = q x := by rw [hπM]
      _ = y := hx
  obtain ⟨A0, hA0⟩ := hψsurj (q b)
  let DK : Submodule F2 (Mat6 F2) :=
    (LinearMap.ker ψ).map (KNf F2).subtype
  let SK : AffineSubspace F2 (Mat6 F2) :=
    AffineSubspace.mk' A0.1 DK
  have hSKmem : ∀ A : Mat6 F2,
      A ∈ SK ↔ ∃ hAK : A ∈ KNf F2, ψ ⟨A, hAK⟩ = q b := by
    intro A
    constructor
    · intro hA
      change A ∈ AffineSubspace.mk' A0.1 DK at hA
      rw [AffineSubspace.mem_mk'] at hA
      have hAdiff : A - A0.1 ∈ DK := hA
      rcases Submodule.mem_map.mp hAdiff with ⟨d, hdker, hdeq⟩
      have hdK : d.1 ∈ KNf F2 := d.2
      have hAeq : A = A0.1 + d.1 := by
        have hdeq' : d.1 = A - A0.1 := hdeq
        calc A = A0.1 + (A - A0.1) := by abel
          _ = A0.1 + d.1 := by rw [hdeq']
      have hAK : A ∈ KNf F2 := by
        rw [hAeq]
        exact (KNf F2).add_mem A0.2 hdK
      refine ⟨hAK, ?_⟩
      let AK : KNf F2 := ⟨A, hAK⟩
      have hAKeq : AK = A0 + d := by
        apply Subtype.ext
        change A = A0.1 + d.1
        exact hAeq
      have hd0 : ψ d = 0 := LinearMap.mem_ker.mp hdker
      change ψ AK = q b
      rw [hAKeq, map_add, hd0, add_zero]
      exact hA0
    · rintro ⟨hAK, hψA⟩
      change A ∈ AffineSubspace.mk' A0.1 DK
      rw [AffineSubspace.mem_mk']
      change A - A0.1 ∈ DK
      let AK : KNf F2 := ⟨A, hAK⟩
      have hdiffK : AK - A0 ∈ LinearMap.ker ψ := by
        rw [LinearMap.mem_ker]
        rw [map_sub, hψA, hA0, sub_self]
      refine Submodule.mem_map.mpr ⟨AK - A0, hdiffK, ?_⟩
      rfl
  have hSKne : (↑SK : Set (Mat6 F2)).Nonempty :=
    ⟨A0.1, AffineSubspace.self_mem_mk' A0.1 DK⟩
  have hSKdir : Module.finrank F2 SK.direction = 29 := by
    rw [show SK.direction = DK by rw [AffineSubspace.direction_mk']]
    change Module.finrank F2 ((LinearMap.ker ψ).map (KNf F2).subtype) = 29
    rw [Submodule.finrank_map_subtype_eq (KNf F2) (LinearMap.ker ψ)]
    have hquot : Module.finrank F2 (LinearMap.range ψ) = 2 := by
      rw [LinearMap.range_eq_top.mpr hψsurj, finrank_top, Module.finrank_fin_fun]
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hquot, finrank_KNf] at hrk
    linarith
  -- The fixed `M_λ` containing all rank-two points of `SK`.
  obtain ⟨lb, lc, hlcne, hMSet⟩ :=
    hrt π b q hπsurj hb hdim hqsurj hc
  let MS : Submodule F2 (KNf F2) := MSet lb lc
  let DJ : Submodule F2 (Mat6 F2) := MS.map (KNf F2).subtype
  let ASub : AffineSubspace F2 (Mat6 F2) :=
    AffineSubspace.mk' (0 : Mat6 F2) DJ
  let T : AffineSubspace F2 (Mat6 F2) := SK ⊓ ASub
  have hDJfin : Module.finrank F2 DJ ≤ 26 := by
    have hmap := Submodule.finrank_map_subtype_eq (KNf F2) MS
    change Module.finrank F2 (MS.map (KNf F2).subtype) ≤ 26
    rw [hmap]
    exact hcod lb lc hlcne
  have hTdir_le : Module.finrank F2 T.direction ≤ 26 := by
    have hdirle : T.direction ≤ ASub.direction :=
      (AffineSubspace.direction_inf SK ASub).trans inf_le_right
    have hASdir : ASub.direction = DJ := AffineSubspace.direction_mk' 0 DJ
    rw [hASdir] at hdirle
    have hle : Module.finrank F2 T.direction ≤ Module.finrank F2 DJ :=
      Submodule.finrank_mono hdirle
    exact le_trans hle hDJfin
  have hltT : Module.finrank F2 T.direction <
      Module.finrank F2 SK.direction := by
    rw [hSKdir]
    exact lt_of_le_of_lt hTdir_le (by norm_num)
  obtain ⟨H, hHleSK, hHne, hHdirH, hHdisj⟩ :=
    exists_affine_hyperplane_disjoint SK T hSKne inf_le_left hltT
  have hHsubKNf : (↑H : Set (Mat6 F2)) ⊆ ↑(KNf F2) := by
    intro A hA
    rcases (hSKmem A).mp (hHleSK hA) with ⟨hAK, _⟩
    exact hAK
  have hHdir : Module.finrank F2 H.direction = 28 := by
    have hh := hHdirH
    rw [hSKdir] at hh
    linarith
  have hHavoid : AvoidsRankLe2 H := by
    intro A hAH
    by_contra hnot
    have hr3 : A.rank < 3 := Nat.lt_of_not_le hnot
    have hrle2 : A.rank ≤ 2 := Nat.lt_succ_iff.mp hr3
    have hASK : A ∈ SK := hHleSK hAH
    rcases (hSKmem A).mp hASK with ⟨hAK, hψA⟩
    let AK : KNf F2 := ⟨A, hAK⟩
    rcases nat_le_two_cases A.rank hrle2 with h0r | h1r | h2r
    · -- rank zero
      have hAzero : A = 0 := matrix_eq_zero_of_rank_zero h0r
      have hψ0 : ψ AK = 0 := by
        have hAK0 : AK = 0 := by
          apply Subtype.ext
          exact hAzero
        rw [hAK0, map_zero]
      rw [hψA] at hψ0
      exact hc hψ0
    · -- rank one
      exact (hro π b q hπsurj hb hdim hqsurj hqker hc hfib AK hψA) h1r
    · -- rank two
      have hAKmem : AK ∈ MSet lb lc := hMSet AK hψA h2r
      have hAinDJ : A ∈ DJ := by
        refine Submodule.mem_map.mpr ⟨AK, hAKmem, ?_⟩
        rfl
      have hAinASub : A ∈ ASub := by
        change A ∈ AffineSubspace.mk' (0 : Mat6 F2) DJ
        rw [AffineSubspace.mem_mk']
        simpa using hAinDJ
      have hAT : A ∈ T :=
        (AffineSubspace.mem_inf_iff A SK ASub).mpr ⟨hASK, hAinASub⟩
      exact hHdisj A hAH hAT
  exact h0 H hHsubKNf hHne hHdir hHavoid

end

end N11
end ZpdAffineRank
