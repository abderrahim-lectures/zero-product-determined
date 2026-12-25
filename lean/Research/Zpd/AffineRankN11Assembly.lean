import Research.Zpd.AffineRankN11Corners

/-!
# Assembly of the upper bound for `zpd-affine-rank-n11.tex`

This module proves the logical assembly of the paper's main theorem:

* the extraction from an affine subspace of dimension at least `41` of a
  codimension-three fibre `π⁻¹(b)` (the first step of the proof of
  `thm:n11-main`);
* the four `s`-cases: `s = 3` is `lem:s3`, `s = 0` is `cor:no-s0`,
  `s = 1` is `prop:no-s1`, `s = 2` is `prop:no-s2`;
* the resulting theorem `thm:n11-main`: if the three upper-bound statements
  hold, then `m_{F₂}(N₁₁) = 40` (the lower bound `40` is the already proved
  `lem:lower`).

The computational statements `prop:no-cover`, `prop:no-s1` and `prop:no-s2`
are kept as hypotheses here so that their logical dependence is explicit.
No axiom or `sorry` is introduced.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-- Embedding of a length-six vector into length seven with last coordinate
zero. -/
def embVec6to7 (x : Fin 6 → F2) : Fin 7 → F2 :=
  fun i => if h : i.val < 6 then x ⟨i.val, h⟩ else 0

/-- Linear version of `embVec6to7`. -/
def embVec6to7Linear : (Fin 6 → F2) →ₗ[F2] (Fin 7 → F2) where
  toFun := embVec6to7
  map_add' := by
    intro x y
    funext i
    by_cases h : i.val < 6 <;> simp [embVec6to7, h]
  map_smul' := by
    intro a x
    funext i
    by_cases h : i.val < 6 <;> simp [embVec6to7, h]

lemma embVec6to7Linear_apply (x : Fin 6 → F2) :
    embVec6to7Linear x = embVec6to7 x := rfl

/-- Embedding a `6 × 6` matrix in `M₇` by a zero last row and column does not
increase the rank. -/
lemma rank_emb6to7_le (A : Mat6 F2) : (emb6to7 A).rank ≤ A.rank := by
  rw [← Matrix.finrank_span_range_col A,
    ← Matrix.finrank_span_range_col (emb6to7 A)]
  have hspan : Submodule.span F2 (Set.range (emb6to7 A).col) ≤
      Submodule.map embVec6to7Linear (Submodule.span F2 (Set.range A.col)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < 6
    · refine Submodule.mem_map.mpr
        ⟨A.col ⟨j.val, hj⟩, Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
      funext i
      by_cases hi : i.val < 6 <;>
        simp [Matrix.col, embVec6to7Linear, embVec6to7, emb6to7, hi, hj]
    · have hcol0 : (emb6to7 A).col j = 0 := by
        funext i
        simp [Matrix.col, emb6to7, hj]
      rw [hcol0]
      exact Submodule.zero_mem _
  calc Module.finrank F2 ↥(Submodule.span F2 (Set.range (emb6to7 A).col))
      ≤ Module.finrank F2 ↥(Submodule.map embVec6to7Linear
          (Submodule.span F2 (Set.range A.col))) := Submodule.finrank_mono hspan
    _ ≤ Module.finrank F2 ↥(Submodule.span F2 (Set.range A.col)) :=
        Submodule.finrank_map_le _ _

/-- Every finite-dimensional subspace `D` of `M₇(F₂)` has subspaces of all
dimensions `n ≤ finrank D`. -/
lemma exists_submodule_le_finrank_eq (D : Submodule F2 (Mat7 F2)) (n : ℕ)
    (hn : n ≤ Module.finrank F2 D) :
    ∃ D1 : Submodule F2 (Mat7 F2), D1 ≤ D ∧ Module.finrank F2 D1 = n := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := F2) (M := D) hn
  let g : Fin n → Mat7 F2 := fun i => (f i : Mat7 F2)
  have hg : LinearIndependent F2 g :=
    hf.map' (Submodule.subtype D) (Submodule.ker_subtype D)
  refine ⟨Submodule.span F2 (Set.range g), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card hg]
    exact Fintype.card_fin n

/-- A subspace of `Mat6` contained in `K_nf`, given as the image of a subspace
of `K_nf` under the subtype inclusion.  The finrank of such an image equals
the finrank of the original subspace. -/
lemma finrank_map_subtype_eq_apply (W : Submodule F2 (KNf F2)) :
    Module.finrank F2 (W.map (KNf F2).subtype) = Module.finrank F2 W :=
  Submodule.finrank_map_subtype_eq (KNf F2) W

/-- The key upper-bound extraction: if `cor:no-s0`, `prop:no-s1` and
`prop:no-s2` hold, no affine subspace of `V_{K_nf}` of dimension at least
`41` avoids matrices of rank at most two. -/
lemma finrank_le_forty_of_upper (h0 : cor_no_s0) (h1 : prop_no_s1)
    (h2 : prop_no_s2) :
    ∀ S : AffineSubspace F2 (Mat7 F2),
      (↑S : Set (Mat7 F2)) ⊆ ↑(VNF F2) →
      (↑S : Set (Mat7 F2)).Nonempty →
      AvoidsRankLe2 S →
      Module.finrank F2 S.direction ≤ 40 := by
  intro S hSV hSne havoid
  by_contra hgt
  have hge : 41 ≤ Module.finrank F2 S.direction := by
    have hlt : 40 < Module.finrank F2 S.direction := Nat.lt_of_not_le hgt
    exact Nat.succ_le_of_lt hlt
  obtain ⟨D1, hD1le, hD1fin⟩ :=
    exists_submodule_le_finrank_eq S.direction 41 hge
  rcases hSne with ⟨x0, hx0⟩
  let S' : AffineSubspace F2 (Mat7 F2) := AffineSubspace.mk' x0 D1
  have hS'sub : (↑S' : Set (Mat7 F2)) ⊆ ↑S := by
    intro p hp
    change p ∈ AffineSubspace.mk' x0 D1 at hp
    rw [AffineSubspace.mem_mk'] at hp
    have hpdir : p - x0 ∈ S.direction := hD1le hp
    have hv := AffineSubspace.vadd_mem_of_mem_direction hpdir hx0
    have heq : (p - x0) +ᵥ x0 = p := by
      rw [vadd_eq_add]
      abel
    rwa [heq] at hv
  have hS'avo : AvoidsRankLe2 S' := fun p hp => havoid p (hS'sub hp)
  have hS'V : (↑S' : Set (Mat7 F2)) ⊆ ↑(VNF F2) :=
    fun p hp => hSV (hS'sub hp)
  have hD1V : D1 ≤ VNF F2 := by
    intro v hv
    have hx0V : x0 ∈ VNF F2 := hSV hx0
    have hvS' : x0 + v ∈ S' := by
      have hmem : v ∈ S'.direction := by
        rw [AffineSubspace.direction_mk']
        exact hv
      have hvadd := AffineSubspace.vadd_mem_of_mem_direction hmem
        (AffineSubspace.self_mem_mk' x0 D1)
      have heq : v +ᵥ x0 = x0 + v := by
        rw [vadd_eq_add]
        exact add_comm v x0
      rwa [heq] at hvadd
    have hx0vV : x0 + v ∈ VNF F2 := hS'V hvS'
    have hsub := (VNF F2).sub_mem hx0vV hx0V
    convert hsub using 1
    abel
  -- Quotient `VNF / D1` and its surjection `π : VNF → F₂³`.
  let D1V : Submodule F2 (VNF F2) := D1.comap (VNF F2).subtype
  have hD1Vfin : Module.finrank F2 D1V = 41 := by
    have hEq := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hD1V)
    rw [hEq, hD1fin]
  have hVNF : Module.finrank F2 (VNF F2) = 44 := finrank_VNF
  have hquot : Module.finrank F2 (VNF F2 ⧸ D1V) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank D1V
    rw [hVNF, hD1Vfin] at h
    linarith
  let eQ : (VNF F2 ⧸ D1V) ≃ₗ[F2] (Fin 3 → F2) :=
    LinearEquiv.ofFinrankEq (VNF F2 ⧸ D1V) (Fin 3 → F2)
      (by rw [hquot, Module.finrank_fin_fun])
  let π : VNF F2 →ₗ[F2] (Fin 3 → F2) :=
    eQ.toLinearMap.comp (Submodule.mkQ D1V)
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨q, hq⟩ := eQ.surjective y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective D1V q
    exact ⟨v, by simpa [π] using hq⟩
  have hπker : LinearMap.ker π = D1V := by
    ext v
    constructor
    · intro hv
      have h0 : eQ (Submodule.mkQ D1V v) = 0 := by
        have hv0 : π v = 0 := LinearMap.mem_ker.mp hv
        simpa [π] using hv0
      have hq0 : Submodule.mkQ D1V v = 0 := eQ.map_eq_zero_iff.mp h0
      exact (Submodule.Quotient.mk_eq_zero D1V).mp hq0
    · intro hv
      change π v = 0
      have hq0 : Submodule.mkQ D1V v = 0 :=
        (Submodule.Quotient.mk_eq_zero D1V).mpr hv
      simp [π, hq0]
  let x0V : VNF F2 := ⟨x0, hSV hx0⟩
  let b : Fin 3 → F2 := π x0V
  have hb : b ≠ 0 := by
    intro hb0
    have hx0ker : x0V ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      exact hb0
    have hx0D : x0V ∈ D1V := by
      rw [← hπker]
      exact hx0ker
    have hx0dir : x0 ∈ D1 := hx0D
    have hneg : -x0 ∈ D1 := Submodule.neg_mem _ hx0dir
    have hneg' : -x0 ∈ S'.direction := by
      rw [AffineSubspace.direction_mk']
      exact hneg
    have hv := AffineSubspace.vadd_mem_of_mem_direction (v := -x0) hneg'
      (AffineSubspace.self_mem_mk' x0 D1)
    have heq : (-x0) +ᵥ x0 = (0 : Mat7 F2) := by
      rw [vadd_eq_add]
      exact neg_add_cancel x0
    have h0mem : (0 : Mat7 F2) ∈ S' := by
      rwa [heq] at hv
    have h3 := hS'avo (0 : Mat7 F2) h0mem
    rw [Matrix.rank_zero] at h3
    exact (by norm_num : ¬ (3 : ℕ) ≤ 0) h3
  have hfiberAvoids : FiberAvoids π b := by
    intro M hM
    have hMdiff : M - x0V ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      simp only [map_sub, hM, b]
      exact sub_self (π x0V)
    have hMmem : M - x0V ∈ D1V := by
      rw [← hπker]
      exact hMdiff
    have hdir : M.1 - x0 ∈ D1 := hMmem
    have hdir' : M.1 - x0 ∈ S'.direction := by
      rw [AffineSubspace.direction_mk']
      exact hdir
    have hv := AffineSubspace.vadd_mem_of_mem_direction hdir'
      (AffineSubspace.self_mem_mk' x0 D1)
    have heq : (M.1 - x0) +ᵥ x0 = M.1 := by
      rw [vadd_eq_add]
      abel
    have hmemS' : M.1 ∈ S' := by rwa [heq] at hv
    exact hS'avo M.1 hmemS'
  let s := borderImageDim π
  have hsle : s ≤ 3 := by
    unfold s borderImageDim
    calc Module.finrank F2 (LinearMap.range (π.comp (borderUtoVNF F2)))
        ≤ Module.finrank F2 (⊤ : Submodule F2 (Fin 3 → F2)) :=
          Submodule.finrank_mono le_top
      _ = 3 := by rw [finrank_top, Module.finrank_fin_fun]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
    interval_cases s <;> simp
  rcases hs_cases with hs0 | hs1 | hs2 | hs3
  · -- `s = 0`: reduction to `cor:no-s0`.
    exfalso
    -- `hs0 : s = 0`
    let πK : KNf F2 →ₗ[F2] (Fin 3 → F2) := π.comp (KNftoVNF F2)
    have hrange0 : LinearMap.range (π.comp (borderUtoVNF F2)) = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact hs0
    have hπK_surj : Function.Surjective πK := by
      intro y
      obtain ⟨M, hM⟩ := hπsurj y
      have hMdecomp : M.1 ∈ (KNf F2).map (emb6to7Linear F2) ⊔ borderU F2 := by
        rw [← VNF_eq_sup_emb_borderU]
        exact M.2
      rcases Submodule.mem_sup.mp hMdecomp with ⟨Aemb, hAemb, B, hB, hAB⟩
      rcases Submodule.mem_map.mp hAemb with ⟨A, hAK, rfl⟩
      refine ⟨⟨A, hAK⟩, ?_⟩
      have hB0 : π (borderUtoVNF F2 ⟨B, hB⟩) = 0 := by
        have hBrange : π (borderUtoVNF F2 ⟨B, hB⟩) ∈
            LinearMap.range (π.comp (borderUtoVNF F2)) := ⟨⟨B, hB⟩, rfl⟩
        rw [hrange0] at hBrange
        simpa using hBrange
      have hMsplit : M = KNftoVNF F2 ⟨A, hAK⟩ + borderUtoVNF F2 ⟨B, hB⟩ := by
        apply Subtype.ext
        change M.1 = emb6to7 A + B
        rw [← hAB]
        simp only [emb6to7Linear_apply]
      have hπM : π M = y := hM
      calc πK ⟨A, hAK⟩ = π (KNftoVNF F2 ⟨A, hAK⟩) := rfl
        _ = π (KNftoVNF F2 ⟨A, hAK⟩) +
              π (borderUtoVNF F2 ⟨B, hB⟩) := by
              rw [hB0, add_zero]
        _ = π M := by rw [hMsplit, map_add]
        _ = y := hπM
    let A0 : KNf F2 := ⟨topLeftLinear F2 x0, mem_VNF x0 |>.mp (hSV hx0)⟩
    have hx0decomp : x0 = emb6to7 (topLeftLinear F2 x0) +
        (x0 - emb6to7 (topLeftLinear F2 x0)) := by abel
    have hB : x0 - emb6to7 (topLeftLinear F2 x0) ∈ borderU F2 := by
      rw [mem_borderU, map_sub, topLeft_emb, sub_self]
    have hB0 : π (borderUtoVNF F2 ⟨_, hB⟩) = 0 := by
      have hmem : π (borderUtoVNF F2 ⟨_, hB⟩) ∈
          LinearMap.range (π.comp (borderUtoVNF F2)) := ⟨⟨_, hB⟩, rfl⟩
      rw [hrange0] at hmem
      simpa using hmem
    have hx0eq : x0V = KNftoVNF F2 A0 + borderUtoVNF F2 ⟨_, hB⟩ := by
      apply Subtype.ext
      change x0 = emb6to7 (topLeftLinear F2 x0) +
        (x0 - emb6to7 (topLeftLinear F2 x0))
      exact hx0decomp
    have hπKA0 : πK A0 = b := by
      calc πK A0 = π (KNftoVNF F2 A0) := rfl
        _ = π (KNftoVNF F2 A0) + π (borderUtoVNF F2 ⟨_, hB⟩) := by
              rw [hB0, add_zero]
        _ = π x0V := by rw [hx0eq, map_add]
        _ = b := rfl
    let DK : Submodule F2 (Mat6 F2) :=
      (LinearMap.ker πK).map (KNf F2).subtype
    let S_K : AffineSubspace F2 (Mat6 F2) :=
      AffineSubspace.mk' A0.1 DK
    have hDKfin : Module.finrank F2 DK = 28 := by
      have hmap := Submodule.finrank_map_subtype_eq (KNf F2) (LinearMap.ker πK)
      rw [hmap]
      have hker := finrank_ker_of_surjective (K := F2) πK hπK_surj
      rw [hker, finrank_KNf]
    have hSKsub : (↑S_K : Set (Mat6 F2)) ⊆ ↑(KNf F2) := by
      intro A hA
      change A ∈ AffineSubspace.mk' A0.1 DK at hA
      rw [AffineSubspace.mem_mk'] at hA
      have hA' : A - A0.1 ∈ DK := hA
      rcases Submodule.mem_map.mp hA' with ⟨d, hdker, hdeq⟩
      have hdK : d.1 ∈ KNf F2 := d.2
      have hAeq : A = A0.1 + d.1 := by
        have hdeq' : d.1 = A - A0.1 := hdeq
        calc A = A0.1 + (A - A0.1) := by abel
          _ = A0.1 + d.1 := by rw [hdeq']
      rw [hAeq]
      exact (KNf F2).add_mem A0.2 hdK
    have hSKne : (↑S_K : Set (Mat6 F2)).Nonempty :=
      ⟨A0.1, AffineSubspace.self_mem_mk' A0.1 DK⟩
    have hSKdir : Module.finrank F2 S_K.direction = 28 := by
      rw [AffineSubspace.direction_mk']
      exact hDKfin
    have hSKavoid : AvoidsRankLe2 S_K := by
      intro A hA
      -- `A` lies in `K_nf` and `πK A = b`, so its embedding lies in the fibre.
      change A ∈ AffineSubspace.mk' A0.1 DK at hA
      rw [AffineSubspace.mem_mk'] at hA
      have hA' : A - A0.1 ∈ DK := hA
      rcases Submodule.mem_map.mp hA' with ⟨d, hdker, hdeq⟩
      have hdK : d.1 ∈ KNf F2 := d.2
      have hAeq : A = A0.1 + d.1 := by
        have hdeq' : d.1 = A - A0.1 := hdeq
        calc A = A0.1 + (A - A0.1) := by abel
          _ = A0.1 + d.1 := by rw [hdeq']
      have hAK : A ∈ KNf F2 := by
        rw [hAeq]
        exact (KNf F2).add_mem A0.2 hdK
      let AK : KNf F2 := ⟨A, hAK⟩
      have hAKeq : AK = A0 + d := by
        apply Subtype.ext
        change A = A0.1 + d.1
        exact hAeq
      have hπKA : πK AK = b := by
        calc πK AK = πK (A0 + d) := by rw [hAKeq]
          _ = πK A0 + πK d := map_add πK A0 d
          _ = b := by
                rw [hπKA0, LinearMap.mem_ker.mp hdker, add_zero]
      have hfib := hfiberAvoids (KNftoVNF F2 AK) hπKA
      have hrank_le : (KNftoVNF F2 AK).1.rank ≤ A.rank := by
        change (emb6to7 A).rank ≤ A.rank
        exact rank_emb6to7_le A
      exact le_trans hfib hrank_le
    exact h0 S_K hSKsub hSKne hSKdir hSKavoid
  · -- `s = 1`: contradiction with `prop:no-s1`.
    exact h1 π b hπsurj hb hs1 hfiberAvoids
  · -- `s = 2`: contradiction with `prop:no-s2`.
    exact h2 π b hπsurj hb hs2 hfiberAvoids
  · -- `s = 3`: `lem:s3`.
    obtain ⟨M, hM, hrank⟩ := lem_s3 π b hs3
    have h3 := hfiberAvoids M hM
    linarith

/-- If the three upper-bound statements `cor:no-s0`, `prop:no-s1` and
`prop:no-s2` hold, then `m_{F₂}(N₁₁) = 40` (`thm:n11-main`).  The lower
bound is the already proved `lem:lower`. -/
theorem thm_n11_main_of_upper (h0 : cor_no_s0) (h1 : prop_no_s1)
    (h2 : prop_no_s2) : thm_n11_main := by
  let Aset : Set ℕ := {d : ℕ | ∃ S : AffineSubspace F2 (Mat7 F2),
    (↑S : Set (Mat7 F2)) ⊆ ↑(VNF F2) ∧
    (↑S : Set (Mat7 F2)).Nonempty ∧ AvoidsRankLe2 S ∧
    Module.finrank F2 S.direction = d}
  have hmem40 : 40 ∈ Aset := by
    refine ⟨lowerFlat (K := F2), ?_, ?_, ?_, ?_⟩
    · exact (lem_lower (K := F2)).1
    · refine ⟨lowerLift (K := F2) lowerTarget, ?_⟩
      change lowerLift (K := F2) lowerTarget ∈ lowerFlat F2
      rw [mem_lowerFlat]
      exact ⟨lowerLift_mem_VNF (K := F2) lowerTarget,
        lowerL7_lowerLift (K := F2) lowerTarget⟩
    · exact (lem_lower (K := F2)).2.2.1
    · exact (lem_lower (K := F2)).2.1
  have hne : Aset.Nonempty := ⟨40, hmem40⟩
  have hbdd : BddAbove Aset := by
    refine ⟨44, ?_⟩
    intro d hd
    rcases hd with ⟨S, hSV, hSne, havo, hdir⟩
    rw [← hdir]
    have hdirle : S.direction ≤ VNF F2 :=
      direction_le_of_subset hSV hSne
    calc Module.finrank F2 S.direction
        ≤ Module.finrank F2 (VNF F2) := Submodule.finrank_mono hdirle
      _ = 44 := finrank_VNF
  have hle : mF2N11 ≤ 40 := by
    rw [mF2N11, mValue]
    change sSup Aset ≤ 40
    apply csSup_le hne
    intro d hd
    rcases hd with ⟨S, hSV, hSne, havo, hdir⟩
    rw [← hdir]
    exact finrank_le_forty_of_upper h0 h1 h2 S hSV hSne havo
  have hge : 40 ≤ mF2N11 := by
    rw [mF2N11, mValue]
    change 40 ≤ sSup Aset
    exact le_csSup hbdd hmem40
  have h40 : mF2N11 = 40 := le_antisymm hle hge
  exact h40

end

end N11
end ZpdAffineRank
