import Research.Zpd.AffineRankA4Slice
import Research.Zpd.AffineRankA4NoS1
import Research.Zpd.AffineRankA4NoS2

/-!
# Reductions towards Theorem `thm:main-a4` of `zpd-affine-rank-a4.tex`

This module formalizes the paper's final reductions:

* each affine codimension-three avoiding subspace of a 44-dimensional kernel
  space is realized as a fibre `π⁻¹(b)` of a surjective map `π : V → K³`;
* the slice reduction, `prop:no-s2`, `thm:no-s1` and `thm:a4-s0` exclude all
  three values `s = 2, 1, 0`, yielding `NoCodim3Avoiding` and hence the upper
  bound `mValue ≤ 40`;
* consequently `thm:main-a4` (for `A_4` and the range for `A_3`) and its
  `𝔽₂` analogue follow from the indicated missing ingredients.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-! ## Codimension-three affine subspaces and the upper bound -/

/-- No affine codimension-three avoiding affine subspace in a linear matrix
space. -/
def NoCodim3Avoiding (V : Submodule K (Mat77 K)) : Prop :=
  ∀ S : AffineSubspace K (Mat77 K),
    AffContained S V → AffCodim V S = 3 → ¬ AffAvoidsRankLe2 S

/-- Every avoiding affine subspace of dimension at least 41 in a
44-dimensional space contains an avoiding affine codimension-three subspace. -/
lemma exists_affine_codim_three_subspace_of_dim_ge
    (V : Submodule K (Mat77 K)) (hV : Module.finrank K V = 44)
    (S : AffineSubspace K (Mat77 K)) (hSV : AffContained S V)
    (hne : (↑S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty)
    (havoid : AffAvoidsRankLe2 S)
    (hdim : 41 ≤ Module.finrank K S.direction) :
    ∃ S' : AffineSubspace K (Mat77 K),
      AffContained S' V ∧ AffCodim V S' = 3 ∧ AffAvoidsRankLe2 S' := by
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨D', hD'le, hD'dim⟩ : ∃ D' : Submodule K (Mat77 K),
      D' ≤ S.direction ∧ Module.finrank K D' = 41 :=
    exists_submodule_finrank_eq_of_le (K := K) S.direction (r := 41) hdim
  let S' : AffineSubspace K (Mat77 K) := AffineSubspace.mk' p D'
  refine ⟨S', ?_, ?_, ?_⟩
  · intro x hx
    have hxD' : x -ᵥ p ∈ D' := by
      simpa [S'] using hx
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact hSV x hxS
  · unfold AffCodim
    rw [AffineSubspace.direction_mk']
    rw [hV, hD'dim]
  · intro x hx
    have hxD' : x -ᵥ p ∈ D' := by
      simpa [S'] using hx
    have hxD : x -ᵥ p ∈ S.direction := hD'le hxD'
    have hxS : x ∈ S := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpS x]
      exact hxD
    exact havoid x hxS

/-- `NoCodim3Avoiding` gives `mValue ≤ 40` in a 44-dimensional space. -/
lemma mValue_le_of_no_codim3 (V : Submodule K (Mat77 K))
    (hV : Module.finrank K V = 44) (hno : NoCodim3Avoiding (K := K) V) :
    ZpdAffineRank.mValue V ≤ 40 := by
  classical
  unfold ZpdAffineRank.mValue
  have hbound : ∀ d ∈ {d : ℕ |
      ∃ S : AffineSubspace K (Mat77 K),
        (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆
          (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧
        (S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty ∧
        ZpdAffineRank.AvoidsRankLe2 S ∧
        Module.finrank K S.direction = d}, d ≤ 40 := by
    intro d hd
    by_contra hle
    have h41 : 41 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
    obtain ⟨S, hSV, hne, havoid, hdim⟩ := hd
    have hSV' : AffContained S V := fun x hx => hSV hx
    have hdim' : 41 ≤ Module.finrank K S.direction := by
      rw [hdim]
      exact h41
    obtain ⟨S', hS'V, hcodim, havoid'⟩ :=
      exists_affine_codim_three_subspace_of_dim_ge V hV S hSV' hne havoid hdim'
    exact hno S' hS'V hcodim havoid'
  have hbdd : ∃ n, ∀ a ∈ {d : ℕ |
      ∃ S : AffineSubspace K (Mat77 K),
        (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆
          (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧
        (S : Set (Matrix (Fin 7) (Fin 7) K)).Nonempty ∧
        ZpdAffineRank.AvoidsRankLe2 S ∧
        Module.finrank K S.direction = d}, a ≤ n := ⟨40, hbound⟩
  rw [Nat.sSup_def hbdd]
  exact Nat.find_le hbound

/-! ## Realizing an affine subspace as a fibre of a surjection onto `K³` -/

/-- An affine subspace `S ⊆ V` of codimension three in a 44-dimensional
space `V` is the fibre `π⁻¹(b)` of a surjective linear map `π : V → K³`. -/
lemma exists_affine_subspace_fibre
    (V : Submodule K (Mat77 K)) (hVdim : Module.finrank K V = 44)
    (S : AffineSubspace K (Mat77 K))
    (hSV : AffContained S V) (hcodim : AffCodim V S = 3)
    (hne : (↑S : Set (Mat77 K)).Nonempty) :
    ∃ (π : V →ₗ[K] (Fin 3 → K)) (b : Fin 3 → K),
      Function.Surjective π ∧
      ∀ A : Mat77 K, (∃ hA : A ∈ V, π ⟨A, hA⟩ = b) ↔ A ∈ S := by
  classical
  obtain ⟨p, hpS⟩ := hne
  have hpV : p ∈ V := hSV p hpS
  -- `S.direction` as a submodule of `V`.
  let Dv : Submodule K V := Submodule.comap V.subtype S.direction
  have hDleV : S.direction ≤ V := by
    intro d hd
    have hmem : d +ᵥ p ∈ S := AffineSubspace.vadd_mem_of_mem_direction hd hpS
    have hsumV : d + p ∈ V := hSV _ hmem
    have hsub : d + p - p = d := by abel
    rw [← hsub]
    exact Submodule.sub_mem V hsumV hpV
  have hDv_eq : Module.finrank K Dv = Module.finrank K S.direction := by
    let e : Dv ≃ₗ[K] S.direction := {
      toFun := fun x => ⟨((x : V) : Mat77 K), x.2⟩
      invFun := fun y => ⟨⟨((y : S.direction) : Mat77 K), hDleV y.2⟩, y.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
    exact e.finrank_eq
  have hDv_le : Module.finrank K Dv ≤ Module.finrank K V := Submodule.finrank_le Dv
  have hquot_dim : Module.finrank K (V ⧸ Dv) = 3 := by
    have hrn := Submodule.finrank_quotient_add_finrank (R := K)
      (M := V) (N := Dv)
    rw [hDv_eq, hVdim] at hrn
    have hcod : Module.finrank K S.direction ≤ 44 := by
      rw [← hVdim]
      exact Submodule.finrank_mono hDleV
    have hVeq : (44 : ℕ) = 3 + Module.finrank K S.direction := by
      -- `AffCodim V S = finrank V - finrank S.direction = 3`.
      have hc : (44 : ℕ) - Module.finrank K S.direction = 3 := by
        unfold AffCodim at hcodim
        rw [hVdim] at hcodim
        exact hcodim
      exact Nat.eq_add_of_sub_eq hcod hc
    -- From `finrank (V⧸Dv) + finrank Dv = 44 = 3 + finrank Dv`.
    have hsum : Module.finrank K (V ⧸ Dv) + Module.finrank K S.direction =
        3 + Module.finrank K S.direction := by
      rw [hrn, hVeq]
    exact Nat.add_right_cancel hsum
  let eQ : (V ⧸ Dv) ≃ₗ[K] (Fin 3 → K) :=
    LinearEquiv.ofFinrankEq (R := K) (M := V ⧸ Dv) (M' := Fin 3 → K) (by
      rw [hquot_dim, Module.finrank_fin_fun])
  let π : V →ₗ[K] (Fin 3 → K) := eQ.toLinearMap.comp Dv.mkQ
  let b : Fin 3 → K := π ⟨p, hpV⟩
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨q, hq⟩ := eQ.surjective y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Dv q
    refine ⟨x, ?_⟩
    change eQ (Dv.mkQ x) = y
    rw [hx, hq]
  refine ⟨π, b, hπsurj, ?_⟩
  intro A
  constructor
  · rintro ⟨hAV, hπA⟩
    -- `π A = π p` gives `A - p ∈ Dv ⊆ S.direction`.
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      apply eQ.injective
      exact hπA
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [map_sub, hmk_eq, sub_self]
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ Dv := by
      have hmemker : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ LinearMap.ker Dv.mkQ :=
        LinearMap.mem_ker.mpr hker0
      rwa [Submodule.ker_mkQ] at hmemker
    have hdiffS : A - p ∈ S.direction := hdiffDv
    have hmem : (A - p) +ᵥ p ∈ S :=
      AffineSubspace.vadd_mem_of_mem_direction hdiffS hpS
    have hAeq : (A - p) + p = A := by abel
    rw [vadd_eq_add, hAeq] at hmem
    exact hmem
  · intro hAS
    have hAV : A ∈ V := hSV A hAS
    refine ⟨hAV, ?_⟩
    -- `A - p ∈ S.direction`, hence in `Dv`, so `π A = π p = b`.
    have hdiffS : A -ᵥ p ∈ S.direction := AffineSubspace.vsub_mem_direction hAS hpS
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ Dv := by
      change A - p ∈ S.direction
      rwa [vsub_eq_sub] at hdiffS
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hdiffDv
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      have hsub : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) =
          Dv.mkQ ⟨A, hAV⟩ - Dv.mkQ ⟨p, hpV⟩ := by rw [map_sub]
      rw [hsub] at hker0
      exact sub_eq_zero.mp hker0
    change eQ (Dv.mkQ ⟨A, hAV⟩) = b
    rw [hmk_eq]
    rfl


/-! ## Transporting a codimension-three rank-avoidance statement to the embedded block -/

/-- If every affine codimension-three subspace of a `7 × q` block `paperK` meets
rank at most two, then the same holds for its embedding `blockK` in `M_7(K)`. -/
lemma s0_embedded_of
    {q : ℕ} (hq : q ≤ 7)
    {paperK : Submodule K (Matrix (Fin 7) (Fin q) K)}
    {blockK : Submodule K (Mat77 K)}
    (hs0 : ∀ T : AffineSubspace K (Matrix (Fin 7) (Fin q) K),
      AffContained T paperK → AffCodim paperK T = 3 →
      ∃ A ∈ T, Matrix.rank A ≤ 2)
    (hemb : ∀ N ∈ paperK,
      Zpd.A4Paper.firstColsEmbed (K := K) q hq N ∈ blockK)
    (htrim : ∀ M ∈ blockK,
      Zpd.A4Paper.firstColsTrim (K := K) q hq M ∈ paperK)
    (hemb_trim : ∀ M ∈ blockK,
      Zpd.A4Paper.firstColsEmbed (K := K) q hq
        (Zpd.A4Paper.firstColsTrim (K := K) q hq M) = M)
    (hblock_eq_paper : Module.finrank K blockK = Module.finrank K paperK)
    (hblock_dim : 3 < Module.finrank K blockK) :
    ∀ T : AffineSubspace K (Mat77 K),
      AffContained T blockK → AffCodim blockK T = 3 →
      ∃ A ∈ T, Matrix.rank A ≤ 2 := by
  classical
  intro T hTcont hcodim
  have hTne : (↑T : Set (Mat77 K)).Nonempty := by
    by_contra hne
    have hbot : T = ⊥ := by
      by_contra hnebot
      exact hne ((AffineSubspace.nonempty_iff_ne_bot T).mpr hnebot)
    unfold AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero] at hcodim
    rw [hcodim] at hblock_dim
    norm_num at hblock_dim
  obtain ⟨pT, hpT⟩ := hTne
  let trimLM := Zpd.A4Paper.firstColsTrim (K := K) q hq
  let T' : AffineSubspace K (Matrix (Fin 7) (Fin q) K) :=
    AffineSubspace.mk' (trimLM pT) (T.direction.map trimLM)
  have hT'mem : ∀ A' : Matrix (Fin 7) (Fin q) K,
      A' ∈ T' ↔ Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ T := by
    intro A'
    constructor
    · intro hA'
      rw [AffineSubspace.mem_mk'] at hA'
      have hdiff : A' - trimLM pT ∈ T.direction.map trimLM := by
        rwa [vsub_eq_sub] at hA'
      obtain ⟨D, hD, hDtrim⟩ := Submodule.mem_map.mp hdiff
      let pSum : Mat77 K := pT + D
      have hpSumT : pSum ∈ T := by
        have hv := AffineSubspace.vadd_mem_of_mem_direction hD hpT
        have hveq : D +ᵥ pT = pSum := by
          change D + pT = pT + D
          exact add_comm D pT
        rwa [hveq] at hv
      have hpSumBlock : pSum ∈ blockK := hTcont pSum hpSumT
      have htrim_sum : trimLM pSum = A' := by
        change trimLM (pT + D) = A'
        rw [map_add, hDtrim]
        abel
      have hemb_eq : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' = pSum := by
        rw [← htrim_sum]
        exact hemb_trim pSum hpSumBlock
      rw [hemb_eq]
      exact hpSumT
    · intro hA
      have hdiff_dir : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT ∈ T.direction :=
        AffineSubspace.vsub_mem_direction hA hpT
      have htrim_diff : trimLM (Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT) =
          A' - trimLM pT := by
        rw [map_sub, firstColsTrim_firstColsEmbed q hq A']
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      exact Submodule.mem_map.mpr ⟨Zpd.A4Paper.firstColsEmbed (K := K) q hq A' - pT,
        hdiff_dir, htrim_diff⟩
  have hT'cont : AffContained T' paperK := by
    intro A' hA'
    have hAT : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ T := (hT'mem A').mp hA'
    have hblock : Zpd.A4Paper.firstColsEmbed (K := K) q hq A' ∈ blockK := hTcont _ hAT
    have htrimA' : trimLM (Zpd.A4Paper.firstColsEmbed (K := K) q hq A') = A' :=
      firstColsTrim_firstColsEmbed q hq A'
    rw [← htrimA']
    exact htrim _ hblock
  have hdirfin : Module.finrank K T'.direction = Module.finrank K T.direction := by
    let trimRestr : T.direction →ₗ[K] Matrix (Fin 7) (Fin q) K :=
      trimLM.comp T.direction.subtype
    have hker : LinearMap.ker trimRestr = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro D hDker
      have htrim0 : trimLM (D : Mat77 K) = 0 := LinearMap.mem_ker.mp hDker
      have hDblock : (D : Mat77 K) ∈ blockK := by
        have hmemT : (D : Mat77 K) +ᵥ pT ∈ T :=
          AffineSubspace.vadd_mem_of_mem_direction D.2 hpT
        have hsum_block : (D : Mat77 K) + pT ∈ blockK := hTcont _ hmemT
        have hpTblock : pT ∈ blockK := hTcont pT hpT
        have hsub : (D : Mat77 K) + pT - pT = (D : Mat77 K) := by abel
        rw [← hsub]
        exact Submodule.sub_mem blockK hsum_block hpTblock
      have hemb_eq := hemb_trim (D : Mat77 K) hDblock
      rw [htrim0, map_zero] at hemb_eq
      apply Subtype.ext
      exact hemb_eq.symm
    have hrange : LinearMap.range trimRestr = T.direction.map trimLM := by
      ext A'
      constructor
      · rintro ⟨D, rfl⟩
        exact ⟨(D : Mat77 K), D.2, rfl⟩
      · rintro ⟨D, hD, rfl⟩
        exact ⟨⟨D, hD⟩, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker trimRestr
    rw [hker, finrank_bot, add_zero, hrange] at hrn
    rw [AffineSubspace.direction_mk']
    exact hrn
  have hT'codim : AffCodim paperK T' = 3 := by
    unfold AffCodim at hcodim ⊢
    rw [hblock_eq_paper] at hcodim
    rw [hdirfin]
    exact hcodim
  obtain ⟨A', hA'T', hArank⟩ := hs0 T' hT'cont hT'codim
  refine ⟨Zpd.A4Paper.firstColsEmbed (K := K) q hq A', (hT'mem A').mp hA'T', ?_⟩
  rw [Zpd.A4Paper.rank_firstColsEmbed]
  exact hArank

/-! ## `NoCodim3Avoiding` from the slice eliminations -/

/-- Generic codimension-three elimination for a 44-dimensional kernel space
`V = K_i ⊔ borderSpaceK q`.  The slice reduction, `prop:no-s2`, `thm:no-s1`
and the codimension-three statement for `K_i` exclude `s = 2, 1, 0`. -/
lemma noCodim3Avoiding_of
    {q m : ℕ} (hqm : q + m = 7) (hm3 : 3 ≤ m)
    {V Ki : Submodule K (Mat77 K)}
    (hU : Zpd.A4Paper.borderSpaceK (K := K) q ≤ V) (hKi : Ki ≤ V)
    (hsup : V = Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q)
    (hslice : SliceReductionStatement V (Zpd.A4Paper.borderSpaceK (K := K) q)
      Ki hU hKi)
    (hno_s2 : NoAvoidingCodimThreeS V (Zpd.A4Paper.borderSpaceK (K := K) q) hU 2)
    (hno_s1 : NoAvoidingCodimThreeS V (Zpd.A4Paper.borderSpaceK (K := K) q) hU 1)
    (hs0embed : ∀ T : AffineSubspace K (Mat77 K), AffContained T Ki →
      AffCodim Ki T = 3 → ∃ A ∈ T, Matrix.rank A ≤ 2)
    (hVdim : Module.finrank K V = 44) :
    NoCodim3Avoiding (K := K) V := by
  classical
  intro S hSV hcodim havoid
  have hSne : (↑S : Set (Mat77 K)).Nonempty := by
    by_contra hne
    have hbot : S = ⊥ := by
      by_contra hnebot
      exact hne ((AffineSubspace.nonempty_iff_ne_bot S).mpr hnebot)
    unfold AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero, hVdim] at hcodim
    norm_num at hcodim
  obtain ⟨π, b, hπsurj, hfib⟩ :=
    exists_affine_subspace_fibre V hVdim S hSV hcodim hSne
  have havoidFibre : AvoidsSetRankLe2 (FiberSet V 3 π b) := by
    intro A hA
    obtain ⟨hAV, hπA⟩ := hA
    exact havoid A ((hfib A).mp ⟨hAV, hπA⟩)
  obtain ⟨hs_le_two, hbW, T, hTmem, hTcont, hcodimT, h0notT⟩ :=
    hslice π b hπsurj havoidFibre
  let s : ℕ := Module.finrank K (LinearMap.range (π.comp (subIncl hU)))
  have hs_le_two' : s ≤ 2 := hs_le_two
  have hcodimT' : AffCodim Ki T = 3 - s := hcodimT
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by
    interval_cases s <;> simp
  rcases hs_cases with h0 | h1 | h2
  · -- The remaining case `s = 0` produces a codimension-three slice in `K_i`.
    have hWbot : LinearMap.range (π.comp (subIncl hU)) = ⊥ := by
      apply (Submodule.finrank_eq_zero).mp
      exact h0
    have hcodimT0 : AffCodim Ki T = 3 := by
      rw [hcodimT', h0]
    have hTavoid : ∀ A ∈ T, 3 ≤ Matrix.rank A := by
      intro A hAT
      obtain ⟨hAKi, hsubW⟩ := (hTmem A).mp hAT
      have hsub0 : b - π ⟨A, hKi hAKi⟩ ∈ (⊥ : Submodule K (Fin 3 → K)) := by
        rw [← hWbot]
        exact hsubW
      rw [Submodule.mem_bot] at hsub0
      have hπA : π ⟨A, hKi hAKi⟩ = b := (sub_eq_zero.mp hsub0).symm
      exact havoidFibre A ⟨hKi hAKi, hπA⟩
    obtain ⟨A, hAT, hArank⟩ := hs0embed T hTcont hcodimT0
    exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans (hTavoid A hAT) hArank)
  · exact hno_s1 ⟨π, b, hπsurj, havoidFibre, h1⟩
  · exact hno_s2 ⟨π, b, hπsurj, havoidFibre, h2⟩

/-! ## Codimension-three statements for the two concrete spaces -/

/-- The missing `K_3` codimension-three statement over `𝔽₂`. -/
def A3F2S0 : Prop :=
  ∀ T : AffineSubspace (ZMod 2) (Mat74 (ZMod 2)),
    AffContained T (paperK3 (K := ZMod 2)) →
    AffCodim (paperK3 (K := ZMod 2)) T = 3 →
    ∃ A ∈ T, A.rank ≤ 2

/-- `NoCodim3Avoiding V_{K_4}` from `thm:no-s1` and `thm:a4-s0`. -/
theorem noCodim3Avoiding_VK4_of
    (hno_s1 : Statement_thm_no_s1 (K := K))
    (hs0 : Statement_thm_a4_s0 (K := K)) :
    NoCodim3Avoiding (K := K) (paperVK4 (K := K)) := by
  have hslice := paper_lem_slice_reduction (K := K)
  have hblock_eq_paper4 : Module.finrank K (block4 (K := K)) =
      Module.finrank K (paperK4 (K := K)) := by
    rw [block4, paperK4]
    change Module.finrank K (Zpd.A4Lower.K4Block K) =
      Module.finrank K (ZpdAffineRankA4.K4 (K := K))
    rw [Zpd.A4Lower.finrank_K4Block K, ZpdAffineRankA4.finrank_K4]
  have hblock_dim4 : 3 < Module.finrank K (block4 (K := K)) := by
    rw [block4]
    change 3 < Module.finrank K (Zpd.A4Lower.K4Block K)
    rw [Zpd.A4Lower.finrank_K4Block K]
    norm_num
  have hs0embed := s0_embedded_of (K := K) (q := 3) (by norm_num)
    (paperK := paperK4 (K := K)) (blockK := block4 (K := K))
    hs0
    (fun N hN => Zpd.A4Paper.embed3_mem_block4 (K := K) hN)
    (fun M hM => Zpd.A4Paper.trim3_mem_K4 (K := K) hM)
    (fun M hM => Zpd.A4Paper.firstColsEmbed_trim3 (K := K) hM)
    hblock_eq_paper4 hblock_dim4
  have hno_s2 : NoAvoidingCodimThreeS (paperVK4 (K := K))
      (Zpd.A4Paper.borderSpaceK (K := K) 3) border4_le_VK4 2 :=
    Zpd.A4Paper.paper_prop_no_s2 (K := K) |>.2
  have hU4 : Zpd.A4Paper.borderSpaceK (K := K) 3 ≤ paperVK4 (K := K) :=
    border4_le_VK4
  have hsup4 : paperVK4 (K := K) =
      block4 (K := K) ⊔ Zpd.A4Paper.borderSpaceK (K := K) 3 :=
    VK4_eq_block4_sup_border4
  have hslice4 : SliceReductionStatement (paperVK4 (K := K))
      (Zpd.A4Paper.borderSpaceK (K := K) 3) (block4 (K := K)) hU4 block4_le_VK4 :=
    hslice.2
  exact noCodim3Avoiding_of (K := K) (q := 3) (m := 4)
    (by norm_num) (by norm_num) hU4 block4_le_VK4 hsup4 hslice4
    hno_s2 hno_s1.2 hs0embed finrank_paperVK4

/-- `NoCodim3Avoiding V_{K_3}` over `𝔽₂` from `thm:no-s1` and the missing
`K_3` codimension-three statement over `𝔽₂`. -/
theorem noCodim3Avoiding_VK3_F2_of
    (hno_s1 : Statement_thm_no_s1 (K := ZMod 2))
    (hs0 : A3F2S0) :
    NoCodim3Avoiding (K := ZMod 2) (paperVK3 (K := ZMod 2)) := by
  have hslice := paper_lem_slice_reduction (K := ZMod 2)
  have hblock_eq_paper3 : Module.finrank (ZMod 2) (block3 (K := ZMod 2)) =
      Module.finrank (ZMod 2) (paperK3 (K := ZMod 2)) := by
    rw [block3, paperK3]
    change Module.finrank (ZMod 2) (Zpd.A4Lower.K3Block (ZMod 2)) =
      Module.finrank (ZMod 2) (ZpdAffineA3.kerK3 (K := ZMod 2))
    rw [Zpd.A4Lower.finrank_K3Block (ZMod 2), ZpdAffineA3.finrank_kerK3]
  have hblock_dim3 : 3 < Module.finrank (ZMod 2) (block3 (K := ZMod 2)) := by
    rw [block3]
    change 3 < Module.finrank (ZMod 2) (Zpd.A4Lower.K3Block (ZMod 2))
    rw [Zpd.A4Lower.finrank_K3Block (ZMod 2)]
    norm_num
  have hs0embed := s0_embedded_of (K := ZMod 2) (q := 4) (by norm_num)
    (paperK := paperK3 (K := ZMod 2)) (blockK := block3 (K := ZMod 2))
    hs0
    (fun N hN => Zpd.A4Paper.embed4_mem_block3 (K := ZMod 2) hN)
    (fun M hM => Zpd.A4Paper.trim4_mem_K3 (K := ZMod 2) hM)
    (fun M hM => Zpd.A4Paper.firstColsEmbed_trim4 (K := ZMod 2) hM)
    hblock_eq_paper3 hblock_dim3
  have hno_s2 : NoAvoidingCodimThreeS (paperVK3 (K := ZMod 2))
      (Zpd.A4Paper.borderSpaceK (K := ZMod 2) 4) border3_le_VK3 2 :=
    Zpd.A4Paper.paper_prop_no_s2 (K := ZMod 2) |>.1
  have hU3 : Zpd.A4Paper.borderSpaceK (K := ZMod 2) 4 ≤ paperVK3 (K := ZMod 2) :=
    border3_le_VK3
  have hsup3 : paperVK3 (K := ZMod 2) =
      block3 (K := ZMod 2) ⊔ Zpd.A4Paper.borderSpaceK (K := ZMod 2) 4 :=
    VK3_eq_block3_sup_border3
  have hslice3 : SliceReductionStatement (paperVK3 (K := ZMod 2))
      (Zpd.A4Paper.borderSpaceK (K := ZMod 2) 4) (block3 (K := ZMod 2))
      hU3 block3_le_VK3 :=
    hslice.1
  exact noCodim3Avoiding_of (K := ZMod 2) (q := 4) (m := 3)
    (by norm_num) (by norm_num) hU3 block3_le_VK3 hsup3 hslice3
    hno_s2 hno_s1.1 hs0embed (finrank_paperVK3 (K := ZMod 2))


/-! ## Conditional statements of the main theorem -/

/-- `thm:main-a4` for `K := 𝔽₂` conditional on `thm:no-s1` and the missing
`K_3` codimension-three statement over `𝔽₂`. -/
theorem paper_thm_main_a3_F2_of
    (hno_s1 : Statement_thm_no_s1 (K := ZMod 2))
    (hs0 : A3F2S0) :
    Statement_thm_main_a3_F2 := by
  have hno3 := noCodim3Avoiding_VK3_F2_of hno_s1 hs0
  have hup : ZpdAffineRank.mValue (paperVK3 (K := ZMod 2)) ≤ 40 :=
    mValue_le_of_no_codim3 (paperVK3 (K := ZMod 2))
      (finrank_paperVK3 (K := ZMod 2)) hno3
  have hlow : 40 ≤ paperMA3 (K := ZMod 2) := paper_m_ge_40_K3 (K := ZMod 2)
  have hlow' : 40 ≤ ZpdAffineRank.mValue (paperVK3 (K := ZMod 2)) := by
    rw [paperMA3_eq_mValue_kerA3] at hlow
    have hVK : ZpdAffineA3.kerA3 (K := ZMod 2) = paperVK3 (K := ZMod 2) := by
      rw [← VK3_A4Lower_eq_kerA3]
      rfl
    rwa [hVK] at hlow
  have hEq : ZpdAffineRank.mValue (paperVK3 (K := ZMod 2)) = 40 :=
    le_antisymm hup hlow'
  unfold Statement_thm_main_a3_F2
  rw [paperMA3_eq_mValue_kerA3]
  have hVK : ZpdAffineA3.kerA3 (K := ZMod 2) = paperVK3 (K := ZMod 2) := by
    rw [← VK3_A4Lower_eq_kerA3]
    rfl
  rw [hVK]
  exact hEq

/-- `thm:main-a4` over an arbitrary field conditional on `thm:no-s1`,
`thm:a4-s0` and `cor:upper-41`. -/
theorem paper_thm_main_a4_of
    (hno_s1 : Statement_thm_no_s1 (K := K))
    (hs0 : Statement_thm_a4_s0 (K := K))
    (hcor : Statement_cor_upper_41 (K := K)) :
    Statement_thm_main_a4 (K := K) := by
  have hno4 := noCodim3Avoiding_VK4_of hno_s1 hs0
  have hup4 : ZpdAffineRank.mValue (paperVK4 (K := K)) ≤ 40 :=
    mValue_le_of_no_codim3 (paperVK4 (K := K))
      (finrank_paperVK4 (K := K)) hno4
  have hlow4 : 40 ≤ paperMA4 (K := K) := paper_m_ge_40_K4 (K := K)
  have hlow4' : 40 ≤ ZpdAffineRank.mValue (paperVK4 (K := K)) := by
    rwa [paperMA4_eq_mValue_VK4] at hlow4
  have hEq4 : ZpdAffineRank.mValue (paperVK4 (K := K)) = 40 :=
    le_antisymm hup4 hlow4'
  have hEq : paperMA4 (K := K) = 40 := by
    rw [paperMA4_eq_mValue_VK4]
    exact hEq4
  exact ⟨hEq, paper_m_ge_40_K3 (K := K), hcor.1⟩

/-- `thm:main-a4` over an arbitrary field conditional on `thm:no-s1`,
`thm:a4-s0` and `lem:upper-41`. -/
theorem paper_thm_main_a4_of_lem_upper_41
    (hno_s1 : Statement_thm_no_s1 (K := K))
    (hs0 : Statement_thm_a4_s0 (K := K))
    (hup41 : Statement_lem_upper_41 (K := K)) :
    Statement_thm_main_a4 (K := K) :=
  paper_thm_main_a4_of hno_s1 hs0 (paper_cor_upper_41_of_lem_upper_41 hup41)

end ZpdPaperAudit


