import Research.Zpd.AffineRankMonomialBase
import Research.Zpd.AffineRankMonomialLower
import Research.Zpd.AffineRankMonomialBorder
import Research.Zpd.AffineRankMonomialF2

/-!
# The characteristic-two codimension-three strata and the reduction to `s ≤ 2`

This module formalizes the geometric reduction behind Section 4 of
`papers/zpd-affine-rank-monomial.tex` (Theorem `thm:f2-upper`).

For an affine subspace `S ⊆ Vmon F₂` of direction `D` and dimension `41`
(codimension `3` in the `44`-dimensional kernel `Vmon`), the paper's stratum
index `s = dim π(borderU)` is independent of the choice of the quotient map
`π : Vmon → F₂^3` with kernel `D`: it equals
`dim borderU - dim (borderU ⊓ D)`.  We define it directly as `borderRank D`.

Assuming the corrected border-hit statement `NoBorderHitF2` (every nonempty
affine subspace of `borderU F₂` of direction dimension at least `21` contains a
matrix of rank at most two), we prove that an avoiding codimension-three affine
flat has `borderRank ≤ 2`, and hence that the three stratum exclusions
`StratumExclusion 0`, `StratumExclusion 1`, `StratumExclusion 2` imply the
absence of a `41`-dimensional avoiding affine flat, i.e. `m_{F₂}(A) ≤ 40`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-! ## Stratum index and affine-flat predicates -/

/-- The paper's stratum index `s = dim π(borderU)` of an affine subspace with
direction `D ≤ Mat7 F₂`, expressed without choosing `π`. -/
noncomputable def borderRank (D : Submodule F2 (Mat7 F2)) : ℕ :=
  Module.finrank F2 (borderU F2) - Module.finrank F2 ↥(borderU F2 ⊓ D)

/-- An avoiding affine subspace of `Vmon F₂` of codimension `3` (dimension `41`). -/
def IsAvoidingCodim3 (S : AffineSubspace F2 (Mat7 F2)) : Prop :=
  (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) ∧
    (↑S : Set (Mat7 F2)).Nonempty ∧
    Module.finrank F2 S.direction = 41 ∧
    AvoidsRankLe2 S

/-- There exists an avoiding affine flat of dimension `41` in `Vmon F₂`. -/
def HasAvoidingDim41F2 : Prop :=
  ∃ S : AffineSubspace F2 (Mat7 F2), IsAvoidingCodim3 S

/-- `StratumExclusion s`: every codimension-three affine subspace of `Vmon F₂`
in the stratum `borderRank = s` contains a matrix of rank at most two. -/
def StratumExclusion (s : ℕ) : Prop :=
  ∀ S : AffineSubspace F2 (Mat7 F2),
    (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)) →
    (↑S : Set (Mat7 F2)).Nonempty →
    Module.finrank F2 S.direction = 41 →
    borderRank S.direction = s →
    ¬ AvoidsRankLe2 S

/-- The corrected border-hit statement over `F₂`: every nonempty affine
subspace of `borderU F₂` whose direction has dimension at least `21` contains a
matrix of rank at most two. -/
def NoBorderHitF2 : Prop :=
  ∀ T : AffineSubspace F2 (Mat7 F2),
    (↑T : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)) →
    (↑T : Set (Mat7 F2)).Nonempty →
    21 ≤ Module.finrank F2 T.direction →
    ∃ M ∈ T, M.rank ≤ 2

/-! ## Elementary dimension lemmas -/

lemma finrank_borderU_f2 : Module.finrank F2 (borderU F2) = 24 :=
  finrank_borderU (K := F2)

lemma finrank_Vmon_f2 : Module.finrank F2 (Vmon F2) = 44 :=
  finrank_Vmon (K := F2)

/-- If an affine subspace `S` lies in the linear subspace `V`, its direction is
contained in `V`. -/
lemma direction_le_of_subset_linear {V : Submodule F2 (Mat7 F2)}
    {S : AffineSubspace F2 (Mat7 F2)}
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2))) :
    S.direction ≤ V := by
  have hle : S ≤ V.toAffineSubspace := hSV
  have hdir := AffineSubspace.direction_le hle
  rwa [Submodule.toAffineSubspace_direction] at hdir

/-- A basic codimension-three intersection bound: for a subspace `D ≤ Vmon F₂`
of dimension `41`, the intersection `borderU ⊓ D` has dimension at least `21`. -/
lemma finrank_inf_border_ge21 {D : Submodule F2 (Mat7 F2)}
    (hDV : D ≤ Vmon F2) (hD : Module.finrank F2 D = 41) :
    21 ≤ Module.finrank F2 ↥(borderU F2 ⊓ D) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (borderU F2) D
  rw [finrank_borderU_f2, hD] at hsum
  have hsup_le : borderU F2 ⊔ D ≤ Vmon F2 :=
    sup_le (borderU_le_Vmon (K := F2)) hDV
  have hsup_dim : Module.finrank F2 ↥(borderU F2 ⊔ D) ≤ 44 := by
    rw [← finrank_Vmon_f2]
    exact Submodule.finrank_mono hsup_le
  -- `dim(U ⊔ D) + dim(U ⊓ D) = 24 + 41 = 65` and `dim(U ⊔ D) ≤ 44`.
  have h65 : Module.finrank F2 ↥(borderU F2 ⊔ D) +
      Module.finrank F2 ↥(borderU F2 ⊓ D) = 65 := by
    rw [hsum]
  have hge : 21 ≤ Module.finrank F2 ↥(borderU F2 ⊓ D) := by
    by_contra hlt
    have hle20 : Module.finrank F2 ↥(borderU F2 ⊓ D) ≤ 20 := by
      apply Nat.le_of_not_lt hlt
    have : Module.finrank F2 ↥(borderU F2 ⊔ D) + 20 ≤ 44 + 20 :=
      Nat.add_le_add_right hsup_dim 20
    have : Module.finrank F2 ↥(borderU F2 ⊔ D) +
        Module.finrank F2 ↥(borderU F2 ⊓ D) ≤ 44 + 20 :=
      le_trans (Nat.add_le_add_left hle20 _) this
    rw [h65] at this
    exact Nat.not_succ_le_self (64) (by simpa only [Nat.succ_eq_add_one] using this)
  exact hge

/-! ## Meeting the border forces a rank-at-most-two point -/

/-- The direction of `S ⊓ borderU` when `S` meets `borderU`. -/
lemma border_inf_direction_of_meet {S : AffineSubspace F2 (Mat7 F2)}
    (hmeet : ∃ M ∈ S, M ∈ borderU F2) :
    (S ⊓ (borderU F2).toAffineSubspace).direction =
      borderU F2 ⊓ S.direction := by
  rcases hmeet with ⟨M, hMS, hMU⟩
  rw [AffineSubspace.direction_inf_of_mem hMS (Submodule.mem_toAffineSubspace.mpr hMU),
    Submodule.toAffineSubspace_direction, inf_comm]

/-- If `S ⊆ Vmon F₂` has direction dimension `41` and meets `borderU F₂`, then
`NoBorderHitF2` forces `S` to contain a matrix of rank at most two. -/
lemma not_avoiding_of_meets_border (hno : NoBorderHitF2)
    {S : AffineSubspace F2 (Mat7 F2)}
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)))
    (hdim : Module.finrank F2 S.direction = 41)
    (hmeet : ∃ M ∈ S, M ∈ borderU F2) :
    ¬ AvoidsRankLe2 S := by
  intro hav
  have hDle : S.direction ≤ Vmon F2 := direction_le_of_subset_linear hSV
  have h21 : 21 ≤ Module.finrank F2 ↥(borderU F2 ⊓ S.direction) :=
    finrank_inf_border_ge21 hDle hdim
  let T : AffineSubspace F2 (Mat7 F2) := S ⊓ (borderU F2).toAffineSubspace
  have hTsub : (↑T : Set (Mat7 F2)) ⊆ (↑(borderU F2) : Set (Mat7 F2)) := by
    intro x hx
    have hx' := (AffineSubspace.mem_inf_iff x S (borderU F2).toAffineSubspace).mp hx
    exact Submodule.mem_toAffineSubspace.mp hx'.2
  have hTne : (↑T : Set (Mat7 F2)).Nonempty := by
    rcases hmeet with ⟨M, hMS, hMU⟩
    exact ⟨M, (AffineSubspace.mem_inf_iff M S (borderU F2).toAffineSubspace).mpr
      ⟨hMS, Submodule.mem_toAffineSubspace.mpr hMU⟩⟩
  have hTdir : T.direction = borderU F2 ⊓ S.direction :=
    border_inf_direction_of_meet hmeet
  have hTdim : 21 ≤ Module.finrank F2 T.direction := by
    rw [hTdir]
    exact h21
  obtain ⟨M, hMT, hMrank⟩ := hno T hTsub hTne hTdim
  have hMS : M ∈ S :=
    ((AffineSubspace.mem_inf_iff M S (borderU F2).toAffineSubspace).mp hMT).1
  have h3 : 3 ≤ M.rank := hav M hMS
  have hlt : M.rank < 3 := Nat.lt_succ_of_le hMrank
  exact Nat.not_lt_of_le h3 hlt

/-- Under `NoBorderHitF2`, an avoiding codimension-three affine flat has
intersection dimension `dim(borderU ⊓ D) ≥ 22`, i.e. stratum index `s ≤ 2`. -/
lemma finrank_inf_border_ge22_of_avoiding (hno : NoBorderHitF2)
    {S : AffineSubspace F2 (Mat7 F2)}
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)))
    (hne : (↑S : Set (Mat7 F2)).Nonempty)
    (hdim : Module.finrank F2 S.direction = 41)
    (hav : AvoidsRankLe2 S) :
    22 ≤ Module.finrank F2 ↥(borderU F2 ⊓ S.direction) := by
  have hDle : S.direction ≤ Vmon F2 := direction_le_of_subset_linear hSV
  have h21 : 21 ≤ Module.finrank F2 ↥(borderU F2 ⊓ S.direction) :=
    finrank_inf_border_ge21 hDle hdim
  have hle24 : Module.finrank F2 ↥(borderU F2 ⊓ S.direction) ≤ 24 := by
    rw [← finrank_borderU_f2]
    exact Submodule.finrank_mono inf_le_left
  have hnotmeet : ¬ ∃ M ∈ S, M ∈ borderU F2 := by
    intro hmeet
    exact not_avoiding_of_meets_border hno hSV hdim hmeet hav
  by_contra hnot22
  have hle21 : Module.finrank F2 ↥(borderU F2 ⊓ S.direction) ≤ 21 :=
    Nat.le_of_lt_succ (Nat.lt_of_not_ge hnot22)
  have heq21 : Module.finrank F2 ↥(borderU F2 ⊓ S.direction) = 21 :=
    Nat.le_antisymm hle21 h21
  -- Then `dim(U ⊔ D) = 44 = dim Vmon`, so `U ⊔ D = Vmon`.
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (borderU F2) S.direction
  rw [finrank_borderU_f2, hdim, heq21] at hsum
  have hsup44 : Module.finrank F2 ↥(borderU F2 ⊔ S.direction) = 44 := by
    have h65 : Module.finrank F2 ↥(borderU F2 ⊔ S.direction) + 21 = 44 + 21 := by
      rw [hsum]
    exact Nat.add_right_cancel h65
  have hsup_le : borderU F2 ⊔ S.direction ≤ Vmon F2 :=
    sup_le (borderU_le_Vmon (K := F2)) hDle
  have hsup_eq : borderU F2 ⊔ S.direction = Vmon F2 :=
    Submodule.eq_of_le_of_finrank_eq hsup_le (by rw [hsup44, finrank_Vmon_f2])
  rcases hne with ⟨p, hpS⟩
  have hpV : p ∈ Vmon F2 := hSV hpS
  rw [← hsup_eq] at hpV
  rcases Submodule.mem_sup.mp hpV with ⟨u, huU, d, hdD, hud⟩
  have hup : (-d) +ᵥ p = u := by
    rw [vadd_eq_add, ← hud]
    abel
  have hmemS : (-d) +ᵥ p ∈ S :=
    AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hdD) hpS
  rw [hup] at hmemS
  exact hnotmeet ⟨u, hmemS, huU⟩

/-- Under `NoBorderHitF2`, an avoiding codimension-three affine flat has
stratum index at most `2`. -/
lemma borderRank_le_two_of_avoiding (hno : NoBorderHitF2)
    {S : AffineSubspace F2 (Mat7 F2)}
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑(Vmon F2) : Set (Mat7 F2)))
    (hne : (↑S : Set (Mat7 F2)).Nonempty)
    (hdim : Module.finrank F2 S.direction = 41)
    (hav : AvoidsRankLe2 S) :
    borderRank S.direction ≤ 2 := by
  have h22 := finrank_inf_border_ge22_of_avoiding hno hSV hne hdim hav
  have hle24 : Module.finrank F2 ↥(borderU F2 ⊓ S.direction) ≤ 24 := by
    rw [← finrank_borderU_f2]
    exact Submodule.finrank_mono inf_le_left
  rw [borderRank, finrank_borderU_f2]
  rw [Nat.sub_le_iff_le_add]
  have h24 : 24 ≤ 2 + Module.finrank F2 ↥(borderU F2 ⊓ S.direction) := by
    have h := Nat.add_le_add_right h22 2
    have h' : 24 ≤ Module.finrank F2 ↥(borderU F2 ⊓ S.direction) + 2 := by
      calc 24 = 22 + 2 := by norm_num
        _ ≤ Module.finrank F2 ↥(borderU F2 ⊓ S.direction) + 2 := h
    rwa [Nat.add_comm] at h'
  exact h24

/-! ## The `thm:f2-upper` assembly -/

/-- If the corrected border-hit statement and the three stratum exclusions
hold over `F₂`, then there is no avoiding affine flat of dimension `41`. -/
theorem no_avoiding_codim3_of_strata (hno : NoBorderHitF2)
    (h0 : StratumExclusion 0) (h1 : StratumExclusion 1) (h2 : StratumExclusion 2) :
    ¬ HasAvoidingDim41F2 := by
  rintro ⟨S, hSV, hne, hdim, hav⟩
  have hle2 : borderRank S.direction ≤ 2 :=
    borderRank_le_two_of_avoiding hno hSV hne hdim hav
  have hcases : borderRank S.direction = 0 ∨ borderRank S.direction = 1 ∨
      borderRank S.direction = 2 := by
    have htri : ∀ n : ℕ, n ≤ 2 → n = 0 ∨ n = 1 ∨ n = 2 := by
      intro n hn
      match n with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | k + 3 =>
          exfalso
          have h3 : 3 ≤ k + 3 := by
            calc 3 = 0 + 3 := by norm_num
              _ ≤ k + 3 := Nat.add_le_add_right (Nat.zero_le k) 3
          exact (Nat.not_succ_le_self 2) (le_trans h3 hn)
    exact htri (borderRank S.direction) hle2
  rcases hcases with hb | hb | hb
  · exact h0 S hSV hne hdim hb hav
  · exact h1 S hSV hne hdim hb hav
  · exact h2 S hSV hne hdim hb hav

/-- Every avoiding affine subspace of dimension at least `41` contains an
avoiding affine flat of dimension exactly `41`. -/
lemma exists_affine_dim41_of_dim_ge (V : Submodule F2 (Mat7 F2))
    (S : AffineSubspace F2 (Mat7 F2))
    (hSV : (↑S : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2)))
    (hne : (↑S : Set (Mat7 F2)).Nonempty)
    (hav : AvoidsRankLe2 S)
    (hdim : 41 ≤ Module.finrank F2 S.direction) :
    ∃ S' : AffineSubspace F2 (Mat7 F2),
      (↑S' : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2)) ∧
        (↑S' : Set (Mat7 F2)).Nonempty ∧
        Module.finrank F2 S'.direction = 41 ∧ AvoidsRankLe2 S' := by
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨D', hD'le, hD'dim⟩ :=
    exists_submodule_finrank_eq_of_le (K := F2) S.direction (r := 41) hdim
  let S' : AffineSubspace F2 (Mat7 F2) := AffineSubspace.mk' p D'
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ AffineSubspace.mk' p D' := hx
    rw [AffineSubspace.mem_mk'] at hx'
    have hxD' : x -ᵥ p ∈ D' := hx'
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hSV hxS
  · refine ⟨p, ?_⟩
    change p ∈ AffineSubspace.mk' p D'
    exact AffineSubspace.self_mem_mk' p D'
  · rw [AffineSubspace.direction_mk']
    exact hD'dim
  · intro x hx
    have hx' : x ∈ AffineSubspace.mk' p D' := hx
    rw [AffineSubspace.mem_mk'] at hx'
    have hxD' : x -ᵥ p ∈ D' := hx'
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hav x hxS

/-- A `44`-dimensional space with no avoiding affine flat of dimension `41`
has `mValue ≤ 40`. -/
lemma mValue_le_of_no_dim41 (V : Submodule F2 (Mat7 F2))
    (hV : Module.finrank F2 V = 44)
    (hno : ∀ S : AffineSubspace F2 (Mat7 F2),
      (↑S : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2)) →
      (↑S : Set (Mat7 F2)).Nonempty →
      Module.finrank F2 S.direction = 41 → ¬ AvoidsRankLe2 S) :
    mValue V ≤ 40 := by
  classical
  unfold mValue
  have hbound : ∀ d ∈ {d : ℕ | ∃ S : AffineSubspace F2 (Mat7 F2),
      (↑S : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2)) ∧
      (↑S : Set (Mat7 F2)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank F2 S.direction = d}, d ≤ 40 := by
    intro d hd
    by_contra hle
    have h41 : 41 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
    rcases hd with ⟨S, hSV, hne, hav, hdim⟩
    have hdim41 : 41 ≤ Module.finrank F2 S.direction := by
      rw [hdim]
      exact h41
    obtain ⟨S', hS'V, hS'ne, hS'dim, hav'⟩ :=
      exists_affine_dim41_of_dim_ge V S hSV hne hav hdim41
    exact hno S' hS'V hS'ne hS'dim hav'
  have hbdd : ∃ n : ℕ, ∀ a ∈ {d : ℕ | ∃ S : AffineSubspace F2 (Mat7 F2),
      (↑S : Set (Mat7 F2)) ⊆ (↑V : Set (Mat7 F2)) ∧
      (↑S : Set (Mat7 F2)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank F2 S.direction = d}, a ≤ n := ⟨40, hbound⟩
  rw [Nat.sSup_def hbdd]
  exact Nat.find_le hbound

/-- Conditional form of paper Theorem `thm:f2-upper`: assuming the corrected
border-hit statement `NoBorderHitF2` and the three stratum exclusions
`proposition monomial-s0/s1/s2`, one has `m_{F₂}(A) ≤ 40`. -/
theorem mMonomial_f2_le40_of_strata (hno : NoBorderHitF2)
    (h0 : StratumExclusion 0) (h1 : StratumExclusion 1) (h2 : StratumExclusion 2) :
    mMonomial F2 ≤ 40 := by
  unfold mMonomial
  apply mValue_le_of_no_dim41 (Vmon F2) finrank_Vmon_f2
  intro S hSV hne hdim hav
  exact no_avoiding_codim3_of_strata hno h0 h1 h2 ⟨S, hSV, hne, hdim, hav⟩

end Monomial
end ZpdAffineRank
