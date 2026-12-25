import Research.Zpd.AffineRankMonomialStratum

/-!
# Fibre presentation of the codimension-three strata

This module relates the canonical stratum index `borderRank` of `Stratum.lean`
to the paper's quotient-map presentation `T = π⁻¹(b)` with
`π : Vmon F₂ →ₗ F₂ (Fin 3 → F₂)` surjective.  It also derives the fibre form of
the corrected no-border-hit statement from `NoBorderHitF2`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- Inclusion of the border space `borderU F₂` into `Vmon F₂`. -/
def borderIncl : borderU F2 →ₗ[F2] Vmon F2 :=
  Submodule.inclusion borderU_le_Vmon

@[simp] lemma borderIncl_apply (x : borderU F2) :
    (borderIncl x).1 = x.1 := rfl

/-- Restriction of a quotient map `π : Vmon F₂ → F₂³` to the border space. -/
def borderRestrict (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    borderU F2 →ₗ[F2] (Fin 3 → F2) :=
  π.comp borderIncl

@[simp] lemma borderRestrict_apply (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (x : borderU F2) :
    borderRestrict π x = π (borderIncl x) := rfl

/-- The paper's stratum index `s = dim π(borderU)` for a quotient map `π`. -/
noncomputable def fibreIndex (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) : ℕ :=
  Module.finrank F2 (LinearMap.range (borderRestrict π))

lemma fibreIndex_le_three (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    fibreIndex π ≤ 3 := by
  rw [fibreIndex]
  calc Module.finrank F2 ↥(LinearMap.range (borderRestrict π))
      ≤ Module.finrank F2 ↥(⊤ : Submodule F2 (Fin 3 → F2)) :=
        Submodule.finrank_mono le_top
    _ = 3 := by rw [finrank_top, Module.finrank_fin_fun (R := F2) (n := 3)]

lemma finrank_ker_borderRestrict_add (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) + fibreIndex π = 24 := by
  have h := LinearMap.finrank_range_add_finrank_ker (borderRestrict π)
  rw [finrank_borderU_f2] at h
  rw [fibreIndex, Nat.add_comm]
  exact h

lemma finrank_ker_borderRestrict_ge21 (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) :
    21 ≤ Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) := by
  have hsum := finrank_ker_borderRestrict_add π
  have hle3 := fibreIndex_le_three π
  have h24le : 24 ≤
      Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) + 3 := by
    calc 24 = Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) +
          fibreIndex π := hsum.symm
      _ ≤ Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) + 3 :=
        Nat.add_le_add_left hle3 _
  by_contra hk
  have hk20 : Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) ≤ 20 :=
    Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)
  have hle23 : Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) + 3 ≤
      20 + 3 := Nat.add_le_add_right hk20 3
  exact (Nat.not_succ_le_self 23) (by
    have hle : 24 ≤ 23 := le_trans h24le hle23
    simpa only [Nat.succ_eq_add_one] using hle)

/-- Direction of an affine fibre in matrix coordinates. -/
lemma affineFibre_direction_eq_map {r : ℕ} {V : Submodule F2 (Mat7 F2)}
    (φ : V →ₗ[F2] (Fin r → F2)) (p : V) :
    (affineFibre V φ p).direction = (LinearMap.ker φ).map V.subtype := by
  rw [affineFibre, AffineSubspace.direction_mk']

/-- A surjective quotient map `π : Vmon F₂ → F₂³` gives affine fibres of
direction dimension `41`. -/
lemma finrank_fibre_direction_of_surjective
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2))
    (hπ : Function.Surjective π) (p : Vmon F2) :
    Module.finrank F2 (affineFibre (Vmon F2) π p).direction = 41 := by
  rw [finrank_affineFibre_direction]
  have h := LinearMap.finrank_range_add_finrank_ker π
  have hrange : π.range = ⊤ := LinearMap.range_eq_top.mpr hπ
  rw [hrange, finrank_top] at h
  rw [Module.finrank_fin_fun (R := F2) (n := 3), finrank_Vmon_f2] at h
  have h' : 3 + Module.finrank F2 ↥(LinearMap.ker π) = 3 + 41 := by
    rw [h]
  exact Nat.add_left_cancel h'

/-- Fibre form of the corrected no-border-hit statement: if the fibre over
`π p` contains a border point `u0`, then it contains a matrix of rank at most
two. -/
theorem fibre_no_border_hit (hno : NoBorderHitF2)
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2)
    (u0 : borderU F2)
    (hb : π (borderIncl u0) = π p) :
    ∃ M ∈ affineFibre (Vmon F2) π p, M.rank ≤ 2 := by
  let TU : AffineSubspace F2 (Mat7 F2) :=
    affineFibre (borderU F2) (borderRestrict π) u0
  have hsub : (↑TU : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)) := by
    intro x hx
    rcases (mem_affineFibre_iff.mp hx) with ⟨hxV, _⟩
    exact hxV
  have hne : (↑TU : Set (Mat7 F2)).Nonempty := by
    refine ⟨u0.1, ?_⟩
    apply mem_affineFibre_iff.mpr
    exact ⟨u0.2, rfl⟩
  have hdir : 21 ≤ Module.finrank F2 TU.direction := by
    rw [finrank_affineFibre_direction]
    exact finrank_ker_borderRestrict_ge21 π
  obtain ⟨M, hMTU, hMrank⟩ := hno TU hsub hne hdir
  rcases (mem_affineFibre_iff.mp hMTU) with ⟨hMU, hφM⟩
  refine ⟨M, ?_, hMrank⟩
  apply mem_affineFibre_iff.mpr
  refine ⟨borderU_le_Vmon hMU, ?_⟩
  have h1 : borderRestrict π ⟨M, hMU⟩ = π ⟨M, borderU_le_Vmon hMU⟩ := rfl
  have h2 : borderRestrict π u0 = π p := hb
  rw [← h1, hφM, h2]

/-- An avoiding affine fibre contains no border point in its preimage. -/
theorem not_avoiding_fibre_of_border_hit (hno : NoBorderHitF2)
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2)
    (u0 : borderU F2)
    (hb : π (borderIncl u0) = π p) :
    ¬ AvoidsRankLe2 (affineFibre (Vmon F2) π p) := by
  intro hav
  obtain ⟨M, hMT, hMrank⟩ := fibre_no_border_hit hno π p u0 hb
  have h3 : 3 ≤ M.rank := hav M hMT
  have hlt : M.rank < 3 := Nat.lt_succ_of_le hMrank
  exact Nat.not_lt_of_le h3 hlt

/-- The kernel of the restricted border map `borderRestrict π` has the same
dimension as the intersection `borderU ⊓ D` when `ker π` is cut out by `D`. -/
lemma finrank_ker_borderRestrict_eq_inf
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) {D : Submodule F2 (Mat7 F2)}
    (hker : LinearMap.ker π = D.comap (Vmon F2).subtype) :
    Module.finrank F2 ↥(LinearMap.ker (borderRestrict π)) =
      Module.finrank F2 ↥(borderU F2 ⊓ D) := by
  have hk : LinearMap.ker (borderRestrict π) =
      Submodule.comap (borderU F2).subtype D := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change π (borderIncl x) = 0 ↔ x.1 ∈ D
    rw [← LinearMap.mem_ker, hker, Submodule.mem_comap]
    rfl
  have hcomap : Submodule.comap (borderU F2).subtype D =
      Submodule.comap (borderU F2).subtype (borderU F2 ⊓ D) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_inf]
    constructor
    · intro hx
      exact ⟨x.2, hx⟩
    · intro hx
      exact hx.2
  rw [hk, hcomap]
  exact (Submodule.comapSubtypeEquivOfLe
    (p := borderU F2 ⊓ D) (q := borderU F2) inf_le_left).finrank_eq

/-- For a quotient map `π` whose kernel corresponds to `D ≤ Vmon F₂`, the
fibre index agrees with `borderRank D`. -/
lemma fibreIndex_eq_borderRank_of_ker
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) {D : Submodule F2 (Mat7 F2)}
    (hker : LinearMap.ker π = D.comap (Vmon F2).subtype) :
    fibreIndex π = borderRank D := by
  have hk := finrank_ker_borderRestrict_eq_inf π hker
  have hsum := finrank_ker_borderRestrict_add π
  rw [hk] at hsum
  have hk24 : Module.finrank F2 ↥(borderU F2 ⊓ D) ≤ 24 := by
    rw [← finrank_borderU_f2]
    exact Submodule.finrank_mono inf_le_left
  rw [borderRank, finrank_borderU_f2, eq_comm]
  rw [Nat.sub_eq_iff_eq_add hk24]
  rw [Nat.add_comm]
  exact hsum.symm

/-- Every avoiding codimension-three affine flat over `F₂` is a fibre of a
surjective map `π : Vmon F₂ → F₂³`. -/
lemma exists_fibre_presentation (S : AffineSubspace F2 (Mat7 F2))
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)))
    (hne : (↑S : Set (Mat7 F2)).Nonempty)
    (hdim : Module.finrank F2 S.direction = 41)
    (hav : AvoidsRankLe2 S) :
    ∃ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2),
      Function.Surjective π ∧
      affineFibre (Vmon F2) π p = S ∧
      LinearMap.ker π = S.direction.comap (Vmon F2).subtype ∧
      π p ≠ 0 ∧
      fibreIndex π = borderRank S.direction := by
  obtain ⟨p, hpS⟩ := hne
  have hDle : S.direction ≤ Vmon F2 := direction_le_of_subset_linear hSV
  let pV : Vmon F2 := ⟨p, hSV hpS⟩
  let Dv : Submodule F2 (Vmon F2) := S.direction.comap (Vmon F2).subtype
  have hDv_finrank : Module.finrank F2 ↥Dv = 41 := by
    have e := Submodule.comapSubtypeEquivOfLe
      (p := S.direction) (q := Vmon F2) hDle
    exact e.finrank_eq.trans hdim
  let Q := Vmon F2 ⧸ Dv
  have hQ_finrank : Module.finrank F2 Q = 3 := by
    have h := Submodule.finrank_quotient_add_finrank Dv
    rw [hDv_finrank, finrank_Vmon_f2] at h
    have h' : Module.finrank F2 Q + 41 = 3 + 41 := by
      rw [h]
    exact Nat.add_right_cancel h'
  let e : Q ≃ₗ[F2] (Fin 3 → F2) :=
    LinearEquiv.ofFinrankEq Q (Fin 3 → F2)
      (by rw [hQ_finrank, Module.finrank_fin_fun (R := F2) (n := 3)])
  let π : Vmon F2 →ₗ[F2] (Fin 3 → F2) := e.toLinearMap.comp Dv.mkQ
  have hsurj : Function.Surjective π := by
    have h1 : Function.Surjective (Dv.mkQ : Vmon F2 → Q) :=
      LinearMap.range_eq_top.mp (Submodule.range_mkQ Dv)
    have h2 : Function.Surjective (e.toLinearMap : Q → (Fin 3 → F2)) :=
      e.surjective
    exact h2.comp h1
  have hkerπ : LinearMap.ker π = Dv := by
    change (e.toLinearMap.comp Dv.mkQ).ker = Dv
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr e.injective]
    exact Submodule.ker_mkQ Dv
  have hfibre : affineFibre (Vmon F2) π pV = S := by
    ext x
    rw [mem_affineFibre_iff]
    constructor
    · rintro ⟨hxV, hπx⟩
      have hzero : π (⟨x, hxV⟩ - pV) = 0 := by
        rw [map_sub, hπx, sub_self]
      have hmemDv : (⟨x, hxV⟩ - pV) ∈ Dv := by
        rw [← hkerπ, LinearMap.mem_ker]
        exact hzero
      have hxD : x - p ∈ S.direction := by
        have hval : (⟨x, hxV⟩ - pV).1 = x - p := rfl
        have hmem : (⟨x, hxV⟩ - pV).1 ∈ S.direction :=
          (Submodule.mem_comap.mp hmemDv)
        rwa [hval] at hmem
      have hxsub : x -ᵥ p ∈ S.direction := by
        rwa [vsub_eq_sub]
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpS x).mp hxsub
    · intro hxS
      have hxV : x ∈ Vmon F2 := hSV hxS
      have hxD : x - p ∈ S.direction := by
        have hxsub : x -ᵥ p ∈ S.direction :=
          (AffineSubspace.vsub_right_mem_direction_iff_mem hpS x).mpr hxS
        rwa [vsub_eq_sub] at hxsub
      refine ⟨hxV, ?_⟩
      have hdiff : (⟨x, hxV⟩ - pV) ∈ Dv := by
        rw [Submodule.mem_comap]
        exact hxD
      have hmemker : (⟨x, hxV⟩ - pV) ∈ LinearMap.ker π := by
        rw [hkerπ]
        exact hdiff
      have hzero' : π (⟨x, hxV⟩ - pV) = 0 := hmemker
      have hsub : π ⟨x, hxV⟩ - π pV = 0 := by
        simpa only [map_sub] using hzero'
      exact sub_eq_zero.mp hsub
  have hπpne : π pV ≠ 0 := by
    intro hzero
    have hpDv : pV ∈ Dv := by
      rw [← hkerπ, LinearMap.mem_ker]
      exact hzero
    have hpD : p ∈ S.direction := by
      have hval : pV.1 = p := rfl
      have hmem : pV.1 ∈ S.direction := Submodule.mem_comap.mp hpDv
      rwa [hval] at hmem
    have h0S : (0 : Mat7 F2) ∈ S := by
      have hneg : (-p) ∈ S.direction := Submodule.neg_mem _ hpD
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hneg hpS
      have hzero_add : (-p) +ᵥ p = (0 : Mat7 F2) := by
        rw [vadd_eq_add]
        abel
      rwa [hzero_add] at hmem
    have h3 : 3 ≤ (0 : Mat7 F2).rank := hav 0 h0S
    rw [Matrix.rank_zero] at h3
    exact Nat.not_succ_le_zero 2 h3
  have hidx : fibreIndex π = borderRank S.direction :=
    fibreIndex_eq_borderRank_of_ker π hkerπ
  exact ⟨π, pV, hsurj, hfibre, hkerπ, hπpne, hidx⟩

/-- Fibre form of the stratum exclusions, as stated in the paper with a
quotient map `π : Vmon F₂ → F₂³`. -/
def FibreStratumExclusion (s : ℕ) : Prop :=
  ∀ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)), Function.Surjective π →
    ∀ p : Vmon F2, π p ≠ 0 →
      fibreIndex π = s →
      ¬ AvoidsRankLe2 (affineFibre (Vmon F2) π p)

/-- The canonical stratum exclusions `StratumExclusion s` and their fibre
form `FibreStratumExclusion s` are equivalent. -/
theorem stratumExclusion_iff_fibre (s : ℕ) :
    StratumExclusion s ↔ FibreStratumExclusion s := by
  constructor
  · intro h π hπ p hpne hidx hav
    let S : AffineSubspace F2 (Mat7 F2) := affineFibre (Vmon F2) π p
    have hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) := by
      intro x hx
      rcases (mem_affineFibre_iff.mp hx) with ⟨hxV, _⟩
      exact hxV
    have hne : (↑S : Set (Mat7 F2)).Nonempty := by
      refine ⟨p.1, ?_⟩
      apply mem_affineFibre_iff.mpr
      exact ⟨p.2, rfl⟩
    have hdim : Module.finrank F2 S.direction = 41 :=
      finrank_fibre_direction_of_surjective π hπ p
    have hD : S.direction = (LinearMap.ker π).map (Vmon F2).subtype :=
      affineFibre_direction_eq_map π p
    have hkerD : LinearMap.ker π = S.direction.comap (Vmon F2).subtype := by
      rw [hD, Submodule.comap_map_eq, Submodule.ker_subtype, sup_bot_eq]
    have hbr : borderRank S.direction = s := by
      have hidx' : fibreIndex π = borderRank S.direction :=
        fibreIndex_eq_borderRank_of_ker π hkerD
      exact hidx'.symm.trans hidx
    exact h S hSV hne hdim hbr hav
  · intro hf S hSV hne hdim hbr hav
    obtain ⟨π, p, hπ, hfibre, hker, hpne, hidx⟩ :=
      exists_fibre_presentation S hSV hne hdim hav
    have hidx' : fibreIndex π = s := hidx.trans hbr
    have hav' : AvoidsRankLe2 (affineFibre (Vmon F2) π p) := by
      rw [hfibre]
      exact hav
    exact hf π hπ p hpne hidx' hav'

/-- An avoiding affine fibre has no point in its preimage coming from the
border. -/
theorem fibre_avoiding_no_border_hit (hno : NoBorderHitF2)
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2)
    (hav : AvoidsRankLe2 (affineFibre (Vmon F2) π p)) :
    ¬ ∃ u0 : borderU F2, π (borderIncl u0) = π p := by
  rintro ⟨u0, hb⟩
  exact not_avoiding_fibre_of_border_hit hno π p u0 hb hav

/-- Paper Lemma `lem:no-border-hit` in repaired fibre form, derived from
`NoBorderHitF2`. -/
theorem no_border_hit_fibre (hno : NoBorderHitF2)
    (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2)
    (h : ∃ u0 : borderU F2, π (borderIncl u0) = π p) :
    ∃ M ∈ affineFibre (Vmon F2) π p, M.rank ≤ 2 := by
  rcases h with ⟨u0, hb⟩
  exact fibre_no_border_hit hno π p u0 hb

/-- The fibre formulation of the existence of an avoiding `41`-flat:
a surjective quotient map `π : Vmon F₂ → F₂³` and a nonzero value `π p`
whose fibre avoids rank at most two. -/
def FibreHasAvoidingDim41 : Prop :=
  ∃ (π : Vmon F2 →ₗ[F2] (Fin 3 → F2)) (p : Vmon F2),
    Function.Surjective π ∧ π p ≠ 0 ∧
      AvoidsRankLe2 (affineFibre (Vmon F2) π p)

/-- `HasAvoidingDim41F2` is equivalent to its quotient-fibre presentation. -/
theorem hasAvoidingDim41F2_iff_fibre :
    HasAvoidingDim41F2 ↔ FibreHasAvoidingDim41 := by
  constructor
  · rintro ⟨S, hSV, hne, hdim, hav⟩
    obtain ⟨π, p, hπ, hfibre, -, hpne, -⟩ :=
      exists_fibre_presentation S hSV hne hdim hav
    refine ⟨π, p, hπ, hpne, ?_⟩
    rw [hfibre]
    exact hav
  · rintro ⟨π, p, hπ, -, hav⟩
    refine ⟨affineFibre (Vmon F2) π p, ?_, ?_, ?_, hav⟩
    · intro x hx
      exact (mem_affineFibre_iff.mp hx).choose
    · exact ⟨p.1, mem_affineFibre_iff.mpr ⟨p.2, rfl⟩⟩
    · exact finrank_fibre_direction_of_surjective π hπ p

end Monomial
end ZpdAffineRank
