import Research.Zpd.AffineRankMonomialNoBorder6
import Research.Zpd.AffineRankMonomialBorder
import Research.Zpd.AffineRankMonomialF2

/-!
# Proof of the `no-border-hit` lemma over `F₂`

This module completes the proof of the true `no-border-hit` statement for the
monomial algebra over `F₂`: every nonempty affine subspace of `borderU F₂` whose
direction has dimension at least `21` contains a matrix of rank at most two.

The proof combines:
* `fibre_hits_coord` from `NBH5`, which says every codimension-three affine
  fibre of a surjection `Ucoord → F₂³` meets `U_B`, `C_B`, or some `S_{l,u}`;
* the rank-at-most-two lemmas for those three families of matrices;
* linear algebra reducing an arbitrary affine subspace of `borderU` of
  direction dimension at least `21` to such a fibre.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-! ## Rank-at-most-two matrices in the three hitting families -/

/-- A border matrix whose top-right block is zero lies in `U_B`, hence has
rank at most two. -/
lemma toMat_mem_UB_of_A_zero {x : Ucoord} (hA : x.1 = 0) :
    toMat x ∈ UB F2nb := by
  intro i hi j
  unfold toMat
  rw [dif_pos hi]
  by_cases hj : j.val < 5
  · simp only [dif_pos hj]
  · simp only [dif_neg hj, hA, Matrix.zero_apply]

lemma rank_toMat_le_two_of_A_zero {x : Ucoord} (hA : x.1 = 0) :
    (toMat x).rank ≤ 2 :=
  UB_rank_le_two (toMat_mem_UB_of_A_zero hA)

/-- The transpose of a border matrix with zero bottom-left block lies in `U_B`. -/
lemma toMat_transpose_mem_UB_of_B_zero {x : Ucoord} (hB : x.2.1 = 0) :
    (toMat x)ᵀ ∈ UB F2nb := by
  intro i hi j
  change toMat x j i = 0
  unfold toMat
  by_cases hj : j.val < 5
  · simp only [dif_pos hj, dif_pos hi]
  · simp only [dif_neg hj, dif_pos hi, hB, Matrix.zero_apply]

lemma rank_toMat_le_two_of_B_zero {x : Ucoord} (hB : x.2.1 = 0) :
    (toMat x).rank ≤ 2 := by
  have h := UB_rank_le_two (toMat_transpose_mem_UB_of_B_zero hB)
  rwa [Matrix.rank_transpose] at h

/-- First factor of a matrix in the nine-dimensional space `S_{l,u}`. -/
def sluP (u : V5nb) (l : V2nb) : Matrix (Fin 7) (Fin 2) F2nb :=
  fun i k =>
    if h : i.val < 5 then
      if k.val = 0 then u (low5 i h) else 0
    else
      if k.val = 1 then l (high2 i (Nat.le_of_not_gt h)) else 0

/-- Second factor of a matrix in the nine-dimensional space `S_{l,u}`. -/
def sluQ (α : V2nb) (c : V5nb) (β : V2nb) : Matrix (Fin 2) (Fin 7) F2nb :=
  fun k j =>
    if k.val = 0 then
      if hj : 5 ≤ j.val then α (high2 j hj) else 0
    else
      if hj : j.val < 5 then c (low5 j hj)
      else β (high2 j (Nat.le_of_not_gt hj))

lemma sluP_zero_lt {u : V5nb} {l : V2nb} {i : Fin 7} (h : i.val < 5) :
    sluP u l i 0 = u (low5 i h) := by
  unfold sluP
  simp only [dif_pos h, Fin.val_zero, if_true]

lemma sluP_zero_ge {u : V5nb} {l : V2nb} {i : Fin 7} (h : ¬ i.val < 5) :
    sluP u l i 0 = 0 := by
  unfold sluP
  simp only [dif_neg h, Fin.val_zero, Nat.zero_ne_one, if_false]

lemma sluP_one_lt {u : V5nb} {l : V2nb} {i : Fin 7} (h : i.val < 5) :
    sluP u l i 1 = 0 := by
  unfold sluP
  simp only [dif_pos h, Fin.val_one, Nat.one_ne_zero, if_false]

lemma sluP_one_ge {u : V5nb} {l : V2nb} {i : Fin 7} (h : ¬ i.val < 5) :
    sluP u l i 1 = l (high2 i (Nat.le_of_not_gt h)) := by
  unfold sluP
  simp only [dif_neg h, Fin.val_one, if_true]

lemma sluQ_zero_ge {α : V2nb} {c : V5nb} {β : V2nb} {j : Fin 7}
    (h : 5 ≤ j.val) :
    sluQ α c β 0 j = α (high2 j h) := by
  unfold sluQ
  simp only [Fin.val_zero, if_true, dif_pos h]

lemma sluQ_zero_lt {α : V2nb} {c : V5nb} {β : V2nb} {j : Fin 7}
    (h : ¬ 5 ≤ j.val) :
    sluQ α c β 0 j = 0 := by
  unfold sluQ
  simp only [Fin.val_zero, if_true, dif_neg h]

lemma sluQ_one_lt {α : V2nb} {c : V5nb} {β : V2nb} {j : Fin 7}
    (h : j.val < 5) :
    sluQ α c β 1 j = c (low5 j h) := by
  unfold sluQ
  simp only [Fin.val_one, Nat.one_ne_zero, if_false, dif_pos h]

lemma sluQ_one_ge {α : V2nb} {c : V5nb} {β : V2nb} {j : Fin 7}
    (h : ¬ j.val < 5) :
    sluQ α c β 1 j = β (high2 j (Nat.le_of_not_gt h)) := by
  unfold sluQ
  simp only [Fin.val_one, Nat.one_ne_zero, if_false, dif_neg h]

lemma toMat_SLU_eq_mul (l : V2nb) (u : V5nb) (α : V2nb) (c : V5nb)
    (β : V2nb) :
    toMat (outer u α, outer l c, outer l β) = sluP u l * sluQ α c β := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  unfold toMat
  by_cases hi : i.val < 5
  · rw [dif_pos hi, sluP_zero_lt hi, sluP_one_lt hi, zero_mul, add_zero]
    by_cases hj : j.val < 5
    · rw [dif_pos hj, sluQ_zero_lt (Nat.not_le_of_gt hj), mul_zero]
    · rw [dif_neg hj, sluQ_zero_ge (Nat.le_of_not_gt hj)]
      rfl
  · have hi5 : 5 ≤ i.val := Nat.le_of_not_gt hi
    rw [dif_neg hi, sluP_zero_ge hi, sluP_one_ge hi, zero_mul, zero_add]
    by_cases hj : j.val < 5
    · rw [dif_pos hj, sluQ_one_lt hj]
      rfl
    · rw [dif_neg hj, sluQ_one_ge hj]
      rfl

lemma rank_toMat_SLU_le_two (l : V2nb) (u : V5nb) (α : V2nb) (c : V5nb)
    (β : V2nb) :
    (toMat (outer u α, outer l c, outer l β)).rank ≤ 2 := by
  let P : Matrix (Fin 7) (Fin 2) F2nb := sluP u l
  let Q : Matrix (Fin 2) (Fin 7) F2nb := sluQ α c β
  have hmul : toMat (outer u α, outer l c, outer l β) = P * Q :=
    toMat_SLU_eq_mul l u α c β
  rw [hmul]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ 2 := by
      have h := Matrix.rank_le_card_width P
      rwa [Fintype.card_fin] at h

/-! ## Coordinate linear algebra -/

/-- `toMat` as a linear map into `Mat7 F₂`. -/
def toMat7Lin : Ucoord →ₗ[F2nb] Mat7 F2nb :=
  (Submodule.subtype (borderU F2nb)).comp toMatLin

@[simp] lemma toMat7Lin_apply (x : Ucoord) : toMat7Lin x = toMat x := rfl

lemma toMat7Lin_injective : Function.Injective toMat7Lin := by
  intro x y h
  apply borderCoordEquiv.injective
  apply Subtype.ext
  exact h

lemma range_toMat7Lin : LinearMap.range toMat7Lin = borderU F2nb := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact toMat_mem_borderU x
  · intro M hM
    refine ⟨borderCoordEquiv.symm ⟨M, hM⟩, ?_⟩
    have h := LinearEquiv.apply_symm_apply borderCoordEquiv (⟨M, hM⟩ : borderU F2nb)
    exact congrArg Subtype.val h

/-- Pulling back a submodule of `Mat7 F₂` along `toMat`. -/
def coordComap (D : Submodule F2nb (Mat7 F2nb)) : Submodule F2nb Ucoord :=
  D.comap toMat7Lin

lemma mem_coordComap_iff {D : Submodule F2nb (Mat7 F2nb)} {x : Ucoord} :
    x ∈ coordComap D ↔ toMat x ∈ D := Iff.rfl

lemma finrank_coordComap_of_le_borderU {D : Submodule F2nb (Mat7 F2nb)}
    (hD : D ≤ borderU F2nb) :
    Module.finrank F2nb (coordComap D) = Module.finrank F2nb D := by
  let Dsub : Submodule F2nb (borderU F2nb) :=
    D.comap (Submodule.subtype (borderU F2nb))
  have hcoord : coordComap D = Dsub.map borderCoordEquiv.symm.toLinearMap := by
    unfold coordComap
    change D.comap ((Submodule.subtype (borderU F2nb)).comp
      borderCoordEquiv.toLinearMap) = Dsub.map borderCoordEquiv.symm.toLinearMap
    rw [Submodule.comap_comp, Submodule.comap_equiv_eq_map_symm]
  calc Module.finrank F2nb (coordComap D)
      = Module.finrank F2nb (Dsub.map borderCoordEquiv.symm.toLinearMap) := by
        rw [hcoord]
    _ = Module.finrank F2nb Dsub := LinearEquiv.finrank_map_eq borderCoordEquiv.symm Dsub
    _ = Module.finrank F2nb D := (Submodule.comapSubtypeEquivOfLe hD).finrank_eq

lemma finrank_Ucoord : Module.finrank F2nb Ucoord = 24 := by
  rw [borderCoordEquiv.finrank_eq, finrank_borderU]

/-- Construction of a surjection `Ucoord → F₂³` with prescribed kernel of
dimension `21`. -/
lemma exists_quotient_three (K : Submodule F2nb Ucoord)
    (hK : Module.finrank F2nb K = 21) :
    ∃ π : Ucoord →ₗ[F2nb] (Fin 3 → F2nb),
      Function.Surjective π ∧ LinearMap.ker π = K := by
  classical
  have hqadd := Submodule.finrank_quotient_add_finrank (R := F2nb) (M := Ucoord) K
  rw [hK, finrank_Ucoord] at hqadd
  have hq : Module.finrank F2nb (Ucoord ⧸ K) = 3 := by
    have hrew : (24 : ℕ) = 3 + 21 := by norm_num
    rw [hrew] at hqadd
    exact Nat.add_right_cancel hqadd
  let eqv : (Ucoord ⧸ K) ≃ₗ[F2nb] (Fin 3 → F2nb) :=
    LinearEquiv.ofFinrankEq (Ucoord ⧸ K) (Fin 3 → F2nb) (by
      rw [hq, Module.finrank_fin_fun])
  let π : Ucoord →ₗ[F2nb] (Fin 3 → F2nb) := eqv.toLinearMap.comp K.mkQ
  refine ⟨π, ?_, ?_⟩
  · exact eqv.surjective.comp (Submodule.mkQ_surjective K)
  · rw [show π = eqv.toLinearMap.comp K.mkQ from rfl]
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr eqv.injective,
      Submodule.comap_bot, Submodule.ker_mkQ]

lemma toMat_fibre_hit_rank_le_two
    (π : Ucoord →ₗ[F2nb] (Fin 3 → F2nb)) (hπ : Function.Surjective π)
    (b : Fin 3 → F2nb) (hb : b ≠ 0) :
    ∃ x : Ucoord, π x = b ∧ (toMat x).rank ≤ 2 := by
  obtain ⟨x, hxπ, hxcase⟩ := fibre_hits_coord π hπ b hb
  refine ⟨x, hxπ, ?_⟩
  rcases hxcase with hA | hB | ⟨l, u, _hl, _hu, hxSLU⟩
  · exact rank_toMat_le_two_of_A_zero hA
  · exact rank_toMat_le_two_of_B_zero hB
  · rcases (mem_SLU l u x).mp hxSLU with ⟨α, c, β, rfl⟩
    exact rank_toMat_SLU_le_two l u α c β

lemma direction_le_borderU {T : AffineSubspace F2nb (Mat7 F2nb)}
    (hTsub : (↑T : Set (Mat7 F2nb)) ⊆
      (↑(borderU F2nb) : Set (Mat7 F2nb)))
    (hne : (↑T : Set (Mat7 F2nb)).Nonempty) :
    T.direction ≤ borderU F2nb := by
  obtain ⟨p, hp⟩ := hne
  intro v hv
  have hvp : v +ᵥ p ∈ T := AffineSubspace.vadd_mem_of_mem_direction hv hp
  have hvpU : v +ᵥ p ∈ borderU F2nb := hTsub hvp
  have hpU : p ∈ borderU F2nb := hTsub hp
  have hsub : (v +ᵥ p) - p ∈ borderU F2nb :=
    (borderU F2nb).sub_mem hvpU hpU
  have heq : (v +ᵥ p) - p = v := by
    rw [vadd_eq_add, add_sub_cancel_right]
  rwa [heq] at hsub

/-- The true `no-border-hit` statement over `F₂`: a nonempty affine subspace of
`borderU` with direction dimension at least `21` meets rank at most two. -/
theorem no_border_hit_f2
    (T : AffineSubspace F2nb (Mat7 F2nb))
    (hTsub : (↑T : Set (Mat7 F2nb)) ⊆
      (↑(borderU F2nb) : Set (Mat7 F2nb)))
    (hne : (↑T : Set (Mat7 F2nb)).Nonempty)
    (hdim : 21 ≤ Module.finrank F2nb T.direction) :
    ∃ M ∈ T, M.rank ≤ 2 := by
  classical
  have hTne : (↑T : Set (Mat7 F2nb)).Nonempty := hne
  obtain ⟨p, hp⟩ := hne
  have hDle : T.direction ≤ borderU F2nb := direction_le_borderU hTsub hTne
  let Dcoord : Submodule F2nb Ucoord := coordComap T.direction
  have hDcoord_dim : Module.finrank F2nb Dcoord =
      Module.finrank F2nb T.direction :=
    finrank_coordComap_of_le_borderU hDle
  have hDcoord_ge : 21 ≤ Module.finrank F2nb Dcoord := by
    rw [hDcoord_dim]
    exact hdim
  obtain ⟨K, hKle, hKdim⟩ :=
    exists_submodule_finrank_eq_of_le (K := F2nb) (M := Ucoord) Dcoord
      (r := 21) hDcoord_ge
  obtain ⟨π, hπsurj, hπker⟩ := exists_quotient_three K hKdim
  let pb : borderU F2nb := ⟨p, hTsub hp⟩
  let p0 : Ucoord := borderCoordEquiv.symm pb
  have hp0_toMat : toMat p0 = p := by
    have h := LinearEquiv.apply_symm_apply borderCoordEquiv pb
    exact congrArg Subtype.val h
  have hmem_of_diff : ∀ x : Ucoord, x - p0 ∈ Dcoord → toMat x ∈ T := by
    intro x hx
    have hdiff : toMat (x - p0) ∈ T.direction :=
      (mem_coordComap_iff (D := T.direction)).mp hx
    have hlin : toMat (x - p0) = toMat x - p := by
      have h := toMat7Lin.map_sub x p0
      change toMat (x - p0) = toMat x - toMat p0 at h
      rw [hp0_toMat] at h
      exact h
    have hv : toMat x -ᵥ p ∈ T.direction := by
      rw [vsub_eq_sub]
      rw [← hlin]
      exact hdiff
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp (toMat x)).mp hv
  by_cases hb0 : π p0 = 0
  · have hp0K : p0 ∈ K := by
      have hmem : p0 ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hb0
      rwa [hπker] at hmem
    have hp0D : p0 ∈ Dcoord := hKle hp0K
    have hpdir : p ∈ T.direction := by
      have h := (mem_coordComap_iff (D := T.direction)).mp hp0D
      rwa [hp0_toMat] at h
    refine ⟨0, ?_, ?_⟩
    · have hmem : (-p) +ᵥ p ∈ T :=
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hpdir) hp
      have hzero : (-p) +ᵥ p = (0 : Mat7 F2nb) := by
        rw [vadd_eq_add, neg_add_cancel]
      rwa [hzero] at hmem
    · change (0 : Mat7 F2nb).rank ≤ 2
      rw [Matrix.rank_zero]
      exact Nat.zero_le 2
  · obtain ⟨x, hπx, hxrank⟩ :=
      toMat_fibre_hit_rank_le_two π hπsurj (π p0) hb0
    have hdiffker : x - p0 ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπx, sub_self]
    have hdiffD : x - p0 ∈ Dcoord := by
      rw [hπker] at hdiffker
      exact hKle hdiffker
    exact ⟨toMat x, hmem_of_diff x hdiffD, hxrank⟩

/-- Paper-facing version over `F2`. -/
theorem no_border_hit_F2
    (T : AffineSubspace F2 (Mat7 F2))
    (hTsub : (↑T : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)))
    (hne : (↑T : Set (Mat7 F2)).Nonempty)
    (hdim : 21 ≤ Module.finrank F2 T.direction) :
    ∃ M ∈ T, M.rank ≤ 2 :=
  no_border_hit_f2 T hTsub hne hdim

/-- Paper-facing version using the `RankLe2` predicate. -/
theorem no_border_hit_F2_rankLe2
    (T : AffineSubspace F2 (Mat7 F2))
    (hTsub : (↑T : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)))
    (hne : (↑T : Set (Mat7 F2)).Nonempty)
    (hdim : 21 ≤ Module.finrank F2 T.direction) :
    ∃ M ∈ T, RankLe2 M :=
  no_border_hit_F2 T hTsub hne hdim

/-- In particular, such an affine subspace does not avoid rank at most two. -/
theorem not_avoidsRankLe2_of_borderU_f2
    (T : AffineSubspace F2 (Mat7 F2))
    (hTsub : (↑T : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)))
    (hne : (↑T : Set (Mat7 F2)).Nonempty)
    (hdim : 21 ≤ Module.finrank F2 T.direction) :
    ¬ AvoidsRankLe2 T := by
  intro hav
  obtain ⟨M, hMT, hrank⟩ := no_border_hit_F2 T hTsub hne hdim
  have h3 : 3 ≤ M.rank := hav M hMT
  have hlt : M.rank < 3 := Nat.lt_succ_of_le hrank
  exact Nat.not_le_of_gt hlt h3

end Monomial
end ZpdAffineRank
