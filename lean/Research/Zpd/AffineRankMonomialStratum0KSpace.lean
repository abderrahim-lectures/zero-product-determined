import Research.Zpd.AffineRankMonomialFibre
import Research.Zpd.AffineRankMonomialVOne

/-!
# The stratum `s = 0` in `K_S` coordinates

When the border image of a codimension-three affine flat `S ⊆ Vmon F₂`
vanishes (`borderRank = 0`), `S` is a product `T × borderU` for a
codimension-three affine subspace `T ⊆ K_S`, and `S` avoids rank at most two
iff `T` does.  This module proves the resulting reduction from the
`K_S`-level exclusion `KSpaceExclusion0` to `StratumExclusion 0`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- The top-left projection of a subspace `D ≤ Vmon F₂` into `K_S`. -/
noncomputable def topLeftOnSubmodule (D : Submodule F2 (Mat7 F2))
    (hDle : D ≤ Vmon F2) : D →ₗ[F2] KSpace F2 :=
  ((topLeftLin F2).comp D.subtype).codRestrict (KSpace F2)
    (fun x => (mem_Vmon_iff x.1).mp (hDle x.2))

@[simp] lemma topLeftOnSubmodule_apply (D : Submodule F2 (Mat7 F2))
    (hDle : D ≤ Vmon F2) (x : D) :
    (topLeftOnSubmodule D hDle x).1 = topLeftLin F2 x.1 := rfl

lemma mem_ker_topLeftOnSubmodule (D : Submodule F2 (Mat7 F2))
    (hDle : D ≤ Vmon F2) (x : D) :
    x ∈ LinearMap.ker (topLeftOnSubmodule D hDle) ↔ x.1 ∈ borderU F2 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change topLeftLin F2 x.1 = (0 : Mat5 F2) at hval
    exact hval
  · intro hx
    apply Subtype.ext
    change topLeftLin F2 x.1 = 0
    exact hx

lemma finrank_ker_topLeftOnSubmodule (D : Submodule F2 (Mat7 F2))
    (hDle : D ≤ Vmon F2) :
    Module.finrank F2 ↥(LinearMap.ker (topLeftOnSubmodule D hDle)) =
      Module.finrank F2 ↥(borderU F2 ⊓ D) := by
  have hker : LinearMap.ker (topLeftOnSubmodule D hDle) =
      Submodule.comap D.subtype (borderU F2) := by
    ext x
    rw [mem_ker_topLeftOnSubmodule, Submodule.mem_comap]
    rfl
  have hcomap : Submodule.comap D.subtype (borderU F2) =
      Submodule.comap D.subtype (borderU F2 ⊓ D) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
    constructor
    · intro hx
      exact ⟨hx, x.2⟩
    · intro hx
      exact hx.1
  rw [hker, hcomap]
  exact (Submodule.comapSubtypeEquivOfLe
    (p := borderU F2 ⊓ D) (q := D) inf_le_right).finrank_eq

/-- The `K_S`-level stratum-`0` exclusion: every affine subspace of `K_S` of
direction dimension `17` (codimension three in the `20`-dimensional `K_S`)
contains a matrix of rank at most two. -/
def KSpaceExclusion0 : Prop :=
  ∀ T : AffineSubspace F2 (KSpace F2),
    (↑T : Set (KSpace F2)).Nonempty →
    Module.finrank F2 T.direction = 17 →
    ∃ C ∈ T, C.1.rank ≤ 2

/-- An avoiding codimension-three affine flat `S ⊆ Vmon F₂` with
`borderRank = 0` projects to an avoiding codimension-three affine subspace
`T ⊆ K_S`. -/
lemma kspace_avoiding_of_codim3_border_zero
    {S : AffineSubspace F2 (Mat7 F2)}
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)))
    (hne : (↑S : Set (Mat7 F2)).Nonempty)
    (hdim : Module.finrank F2 S.direction = 41)
    (hbr : borderRank S.direction = 0)
    (hav : AvoidsRankLe2 S) :
    ∃ T : AffineSubspace F2 (KSpace F2),
      (↑T : Set (KSpace F2)).Nonempty ∧
      Module.finrank F2 T.direction = 17 ∧
      ∀ C ∈ T, 3 ≤ C.1.rank := by
  let D : Submodule F2 (Mat7 F2) := S.direction
  have hDle : D ≤ Vmon F2 := direction_le_of_subset_linear hSV
  have hDdim : Module.finrank F2 ↥D = 41 := hdim
  -- `borderRank = 0` means `borderU ≤ D`.
  have hbr' : 24 - Module.finrank F2 ↥(borderU F2 ⊓ D) = 0 := by
    simpa only [borderRank, finrank_borderU_f2, D] using hbr
  have hk_le : Module.finrank F2 ↥(borderU F2 ⊓ D) ≤ 24 := by
    rw [← finrank_borderU_f2]
    exact Submodule.finrank_mono inf_le_left
  have hk_ge : 24 ≤ Module.finrank F2 ↥(borderU F2 ⊓ D) :=
    (Nat.sub_eq_zero_iff_le).mp hbr'
  have hk_eq : Module.finrank F2 ↥(borderU F2 ⊓ D) = 24 :=
    le_antisymm hk_le hk_ge
  have hinter : borderU F2 ⊓ D = borderU F2 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hk_eq, finrank_borderU_f2])
  have hUleD : borderU F2 ≤ D := by
    rw [← hinter]
    exact inf_le_right
  -- The restriction of top-left projection to `D`.
  let f : D →ₗ[F2] KSpace F2 := topLeftOnSubmodule D hDle
  have hker_f : Module.finrank F2 ↥(LinearMap.ker f) = 24 := by
    rw [show f = topLeftOnSubmodule D hDle from rfl, finrank_ker_topLeftOnSubmodule]
    exact hk_eq
  have hrange_dim : Module.finrank F2 ↥(LinearMap.range f) = 17 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (K := F2) f
    rw [hker_f, hDdim] at hsum
    have h' : Module.finrank F2 ↥(LinearMap.range f) + 24 = 17 + 24 := by
      rw [hsum]
    exact Nat.add_right_cancel h'
  obtain ⟨p, hpS⟩ := hne
  let pK : KSpace F2 :=
    ⟨topLeftLin F2 p, (mem_Vmon_iff p).mp (hSV hpS)⟩
  let T : AffineSubspace F2 (KSpace F2) :=
    AffineSubspace.mk' pK (LinearMap.range f)
  have hTne : (↑T : Set (KSpace F2)).Nonempty := by
    exact ⟨pK, AffineSubspace.self_mem_mk' pK (LinearMap.range f)⟩
  have hTdir : Module.finrank F2 T.direction = 17 := by
    rw [show T = AffineSubspace.mk' pK (LinearMap.range f) from rfl,
      AffineSubspace.direction_mk']
    exact hrange_dim
  refine ⟨T, hTne, hTdir, ?_⟩
  intro C hCT
  rw [show T = AffineSubspace.mk' pK (LinearMap.range f) from rfl,
    AffineSubspace.mem_mk'] at hCT
  rw [vsub_eq_sub] at hCT
  rw [LinearMap.range_eq_map, Submodule.mem_map] at hCT
  rcases hCT with ⟨d, -, hd⟩
  -- `topLeft d = C - topLeft p`.
  have hdval : topLeftLin F2 d.1 = C.1 - pK.1 := by
    have hval := congrArg Subtype.val hd
    change topLeftLin F2 d.1 = (C - pK).1 at hval
    rw [Submodule.coe_sub] at hval
    exact hval
  -- `emb5 C - p - d` lies in the border, hence in `D`.
  have hborder : emb5 F2 C.1 - p - d.1 ∈ borderU F2 := by
    change topLeftLin F2 (emb5 F2 C.1 - p - d.1) = 0
    rw [map_sub, map_sub, topLeft_emb5]
    change C.1 - topLeftLin F2 p - topLeftLin F2 d.1 = 0
    rw [hdval]
    change C.1 - pK.1 - (C.1 - pK.1) = 0
    exact sub_self _
  have hborderD : emb5 F2 C.1 - p - d.1 ∈ D := hUleD hborder
  have hdD : d.1 ∈ D := d.2
  have hdiffD : emb5 F2 C.1 - p ∈ D := by
    have hadd := D.add_mem hborderD hdD
    have heq : (emb5 F2 C.1 - p - d.1) + d.1 = emb5 F2 C.1 - p := by abel
    rwa [heq] at hadd
  have hM0S : emb5 F2 C.1 ∈ S := by
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdiffD hpS
    have hval : (emb5 F2 C.1 - p) +ᵥ p = emb5 F2 C.1 := by
      rw [vadd_eq_add]
      abel
    rwa [hval] at hmem
  have h3 : 3 ≤ (emb5 F2 C.1).rank := hav (emb5 F2 C.1) hM0S
  rwa [rank_emb5_eq C.1] at h3

/-- The `K_S`-level stratum-`0` exclusion implies `StratumExclusion 0`. -/
theorem stratumExclusion_zero_of_kspaceExclusion0
    (h : KSpaceExclusion0) : StratumExclusion 0 := by
  intro S hSV hne hdim hbr hav
  obtain ⟨T, hTne, hTdim, hTav⟩ :=
    kspace_avoiding_of_codim3_border_zero hSV hne hdim hbr hav
  obtain ⟨C, hCT, hCrank⟩ := h T hTne hTdim
  have h3 : 3 ≤ C.1.rank := hTav C hCT
  have hlt : C.1.rank < 3 := Nat.lt_succ_of_le hCrank
  exact Nat.not_lt_of_le h3 hlt

/-- The top-left embedding `K_S → Mat7 F₂`. -/
noncomputable def embKSMat : KSpace F2 →ₗ[F2] Mat7 F2 :=
  (emb5Linear F2).comp (KSpace F2).subtype

lemma embKSMat_injective : Function.Injective embKSMat := by
  intro A B h
  apply Subtype.ext
  exact emb5Linear_injective h

lemma rank_topLeft_le (M : Mat7 F2) :
    (topLeftLin F2 M).rank ≤ M.rank := by
  change (M.submatrix fin5to7 fin5to7).rank ≤ M.rank
  exact Matrix.rank_submatrix_le_of_finite_height M fin5to7 fin5to7

/-- Conversely, an avoiding codimension-three affine subspace `T ⊆ K_S`
produces an avoiding codimension-three affine flat in `Vmon F₂` with
`borderRank = 0`. -/
lemma codim3_border_zero_of_kspace_avoiding
    {T : AffineSubspace F2 (KSpace F2)}
    (hne : (↑T : Set (KSpace F2)).Nonempty)
    (hdim : Module.finrank F2 T.direction = 17)
    (hav : ∀ C ∈ T, 3 ≤ C.1.rank) :
    ∃ S : AffineSubspace F2 (Mat7 F2),
      (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) ∧
      (↑S : Set (Mat7 F2)).Nonempty ∧
      Module.finrank F2 S.direction = 41 ∧
      borderRank S.direction = 0 ∧
      AvoidsRankLe2 S := by
  obtain ⟨C0, hC0⟩ := hne
  let DT : Submodule F2 (KSpace F2) := T.direction
  let Dimg : Submodule F2 (Mat7 F2) := DT.map embKSMat
  have hDimg_dim : Module.finrank F2 ↥Dimg = 17 := by
    have hdim' : Module.finrank F2 DT = 17 := hdim
    have e := Submodule.equivMapOfInjective embKSMat embKSMat_injective DT
    exact e.finrank_eq.symm.trans hdim'
  have hDimg_le_Vmon : Dimg ≤ Vmon F2 := by
    intro x hx
    change x ∈ DT.map embKSMat at hx
    rw [Submodule.mem_map] at hx
    rcases hx with ⟨C, -, rfl⟩
    change emb5 F2 C.1 ∈ Vmon F2
    exact (emb5_mem_Vmon_iff C.1).mpr C.2
  have hDimg_inf_border : Dimg ⊓ borderU F2 = ⊥ := by
    have hDimg_le_emb : Dimg ≤ embKSpace F2 := by
      intro x hx
      change x ∈ DT.map embKSMat at hx
      rw [Submodule.mem_map] at hx
      rcases hx with ⟨C, -, rfl⟩
      exact ⟨C.1, C.2, rfl⟩
    have hle : Dimg ⊓ borderU F2 ≤ embKSpace F2 ⊓ borderU F2 :=
      inf_le_inf_right _ hDimg_le_emb
    have hbot : embKSpace F2 ⊓ borderU F2 = ⊥ := embKSpace_inf_borderU (K := F2)
    rw [hbot] at hle
    exact le_antisymm hle bot_le
  let D : Submodule F2 (Mat7 F2) := Dimg ⊔ borderU F2
  have hD_dim : Module.finrank F2 ↥D = 41 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Dimg (borderU F2)
    rw [hDimg_inf_border, finrank_bot, hDimg_dim, finrank_borderU_f2] at hsum
    have h' : Module.finrank F2 ↥D = 17 + 24 := by
      rw [show D = Dimg ⊔ borderU F2 from rfl]
      rw [← add_zero (Module.finrank F2 ↥(Dimg ⊔ borderU F2)), hsum]
    rw [h']
  have hD_le_Vmon : D ≤ Vmon F2 :=
    sup_le hDimg_le_Vmon (borderU_le_Vmon (K := F2))
  let p0 : Mat7 F2 := emb5 F2 C0.1
  have hp0V : p0 ∈ Vmon F2 := (emb5_mem_Vmon_iff C0.1).mpr C0.2
  let S : AffineSubspace F2 (Mat7 F2) := AffineSubspace.mk' p0 D
  have hSdir : S.direction = D := by
    rw [show S = AffineSubspace.mk' p0 D from rfl, AffineSubspace.direction_mk']
  have hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) := by
    intro x hx
    have hx' : x ∈ AffineSubspace.mk' p0 D := hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hx'
    have hxadd : x = (x - p0) + p0 := by abel
    rw [hxadd]
    exact (Vmon F2).add_mem (hD_le_Vmon hx') hp0V
  have hneS : (↑S : Set (Mat7 F2)).Nonempty :=
    ⟨p0, AffineSubspace.self_mem_mk' p0 D⟩
  have hdimS : Module.finrank F2 S.direction = 41 := by
    rw [hSdir]
    exact hD_dim
  have hbrS : borderRank S.direction = 0 := by
    rw [hSdir, borderRank, inf_eq_left.mpr (le_sup_right : borderU F2 ≤ D)]
    have hUdim : Module.finrank F2 ↥(borderU F2) = 24 := finrank_borderU_f2
    rw [hUdim]
  have havS : AvoidsRankLe2 S := by
    intro M hMS
    have hsub : M - p0 ∈ D := by
      have hMS' : M ∈ AffineSubspace.mk' p0 D := hMS
      rw [AffineSubspace.mem_mk', vsub_eq_sub] at hMS'
      exact hMS'
    have hMV : M ∈ Vmon F2 := hSV hMS
    let CM : KSpace F2 := ⟨topLeftLin F2 M, (mem_Vmon_iff M).mp hMV⟩
    have hCMT : CM ∈ T := by
      have hTmk : AffineSubspace.mk' C0 DT = T := AffineSubspace.mk'_eq hC0
      have hmemmk : CM ∈ AffineSubspace.mk' C0 DT := by
        change CM -ᵥ C0 ∈ DT
        rw [vsub_eq_sub]
        rcases Submodule.mem_sup.mp hsub with ⟨a, haDimg, b, hbU, hab⟩
        change a ∈ DT.map embKSMat at haDimg
        rcases Submodule.mem_map.mp haDimg with ⟨Ca, hCaDT, rfl⟩
        have htop : Ca.1 = CM.1 - C0.1 := by
          have h := congrArg (topLeftLin F2) hab
          change topLeftLin F2 (embKSMat Ca + b) = topLeftLin F2 (M - p0) at h
          rw [map_add, map_sub] at h
          have hb0 : topLeftLin F2 b = 0 := borderU_zero_topLeft hbU
          have hca : topLeftLin F2 (embKSMat Ca) = Ca.1 := by
            change topLeftLin F2 (emb5 F2 Ca.1) = Ca.1
            exact topLeft_emb5 Ca.1
          have hp0tf : topLeftLin F2 p0 = C0.1 := by
            change topLeftLin F2 (emb5 F2 C0.1) = C0.1
            exact topLeft_emb5 C0.1
          rw [hca, hb0, add_zero, hp0tf] at h
          exact h
        have heq : CM - C0 = Ca := by
          apply Subtype.ext
          change CM.1 - C0.1 = Ca.1
          exact htop.symm
        rw [heq]
        exact hCaDT
      rwa [hTmk] at hmemmk
    have h3 : 3 ≤ CM.1.rank := hav CM hCMT
    exact le_trans h3 (rank_topLeft_le M)
  exact ⟨S, hSV, hneS, hdimS, hbrS, havS⟩

/-- The stratum-`0` exclusion is equivalent to its `K_S`-level form. -/
theorem kspaceExclusion0_of_stratumExclusion_zero
    (h : StratumExclusion 0) : KSpaceExclusion0 := by
  intro T hne hdim
  by_contra hno
  have hav : ∀ C ∈ T, 3 ≤ C.1.rank := by
    intro C hC
    have hnot : ¬ C.1.rank ≤ 2 := fun hle => hno ⟨C, hC, hle⟩
    by_contra hlt
    have hle : C.1.rank ≤ 2 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    exact hnot hle
  obtain ⟨S, hSV, hneS, hdimS, hbrS, havS⟩ :=
    codim3_border_zero_of_kspace_avoiding hne hdim hav
  exact h S hSV hneS hdimS hbrS havS

/-- Equivalence of the canonical stratum-`0` exclusion and the `K_S`-level one. -/
theorem stratumExclusion_zero_iff_kspaceExclusion0 :
    StratumExclusion 0 ↔ KSpaceExclusion0 :=
  ⟨kspaceExclusion0_of_stratumExclusion_zero,
    stratumExclusion_zero_of_kspaceExclusion0⟩

end Monomial
end ZpdAffineRank
