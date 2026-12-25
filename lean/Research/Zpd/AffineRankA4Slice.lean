import Research.Zpd.AffineRankA4NoS2
import Research.Zpd.AffineRankA4Bound

/-!
# Lemma `lem:slice-reduction` for `zpd-affine-rank-a4.tex`

This module formalizes Lemma `lem:slice-reduction`: a codimension-three
affine subspace `S = π⁻¹(b)` of a kernel space `V_{K_i} = K_i ⊕ U`
avoiding matrices of rank at most two has `b ∉ π(U)` and
`s = dim π(U) ≤ 2`, and its reduction `T = {A ∈ K_i : b - π(A) ∈ W}`
is an affine subspace of `K_i` of codimension `3 - s` not containing zero.

The proof uses Theorem `thm:affine-rank-bound` (`AffineRankA4Bound.lean`)
and the border-space identification `borderSpaceK q ≃ M_{7×(7-q)}(K)`
from `AffineRankA4NoS2.lean`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

/-! ## Rank preservation under border extension -/

/-- Extending a `7 × m` matrix by `q` zero columns on the left
(`q + m = 7`) preserves its rank: the extended matrix is `M` times the
column-selection matrix, and conversely `M` is a column submatrix of the
extension. -/
lemma borderExtend_rank (q m : ℕ) (hqm : q + m = 7)
    (M : Matrix (Fin 7) (Fin m) K) :
    Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm M) =
      Matrix.rank M := by
  -- The column-selection matrix placing the columns of `M` after `q` zeros.
  let B : Matrix (Fin m) (Fin 7) K :=
    Matrix.of fun k j => if (j : ℕ) = q + (k : ℕ) then (1 : K) else 0
  have hmul : Zpd.A4Paper.borderExtend (K := K) q m hqm M = M * B := by
    ext i j
    rw [Zpd.A4Paper.borderExtend_apply]
    simp only [Matrix.mul_apply, B, Matrix.of_apply]
    by_cases hj : q ≤ (j : ℕ)
    · rw [dite_eq_left hj]
      have hlt : (j : ℕ) - q < m := by
        rw [Nat.sub_lt_iff_lt_add hj]
        calc (j : ℕ) < 7 := j.isLt
          _ = q + m := hqm.symm
          _ = m + q := Nat.add_comm q m
      let k0 : Fin m := ⟨(j : ℕ) - q, hlt⟩
      have heq : (j : ℕ) = q + (k0 : ℕ) := (Nat.add_sub_of_le hj).symm
      have hsum : (∑ k : Fin m,
          M i k * (if (j : ℕ) = q + (k : ℕ) then (1 : K) else 0)) = M i k0 := by
        rw [Finset.sum_eq_single k0]
        · rw [ite_eq_left heq, mul_one]
        · intro k _ hne
          have hne' : (j : ℕ) ≠ q + (k : ℕ) := by
            intro hEq
            apply hne
            apply Fin.ext
            exact Nat.add_left_cancel (by rw [← hEq, heq])
          rw [ite_eq_right hne', mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ k0) hnot
      rw [hsum]
    · rw [dite_eq_right hj]
      have hzero : ∀ k : Fin m,
          M i k * (if (j : ℕ) = q + (k : ℕ) then (1 : K) else 0) = 0 := by
        intro k
        have hne : (j : ℕ) ≠ q + (k : ℕ) := by
          intro hEq
          apply hj
          rw [hEq]
          exact Nat.le_add_right q (k : ℕ)
        rw [ite_eq_right hne, mul_zero]
      rw [Finset.sum_eq_zero (fun k _ => hzero k)]
  have hle1 : Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm M) ≤
      Matrix.rank M := by
    rw [hmul]
    exact Matrix.rank_mul_le_left M B
  have hle2 : Matrix.rank M ≤
      Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm M) := by
    let c : Fin m → Fin 7 := fun j =>
      ⟨q + (j : ℕ), by
        rw [← hqm]
        exact Nat.add_lt_add_left j.isLt q⟩
    have heq : (Zpd.A4Paper.borderExtend (K := K) q m hqm M).submatrix id c = M := by
      ext i j
      have htrim := congr_fun (congr_fun
        (Zpd.A4Paper.borderTrim_extend (K := K) q m hqm M) i) j
      rw [Matrix.submatrix_apply, id_eq]
      rw [← htrim]
      rw [Zpd.A4Paper.borderTrim_apply]
    calc Matrix.rank M
        = Matrix.rank ((Zpd.A4Paper.borderExtend (K := K) q m hqm M).submatrix id c) := by
          rw [heq]
      _ ≤ Matrix.rank (Zpd.A4Paper.borderExtend (K := K) q m hqm M) :=
          Matrix.rank_submatrix_le_of_finite_height
            (Zpd.A4Paper.borderExtend (K := K) q m hqm M) id c
  exact le_antisymm hle1 hle2

/-! ## Abstract slice reduction -/

/-- Theorem `thm:affine-rank-bound` upper-bound form for `7 × m` matrices
of rank at least `3`, with the arithmetic constant `6` made explicit. -/
lemma finrank_direction_le_of_rank_ge_three {m : ℕ} (hm3 : 3 ≤ m)
    (S : AffineSubspace K (Matrix (Fin 7) (Fin m) K))
    (hne : (↑S : Set (Matrix (Fin 7) (Fin m) K)).Nonempty)
    (hrank : ∀ A ∈ S, (3 : ℕ) ≤ A.rank) :
    Module.finrank K S.direction ≤ 7 * m - 6 := by
  have hmin : 3 ≤ min 7 m := le_min (by norm_num) hm3
  have hb := finrank_direction_le_of_rank_ge (K := K) hmin S hne hrank
  have hconst : 3 * (3 + 1) / 2 = 6 := by norm_num
  rwa [hconst] at hb

/-- Lemma `lem:slice-reduction` for a kernel space `V = K_i ⊔ U`
where `U = borderSpaceK q` is isomorphic to `M_{7×m}(K)` with `q + m = 7`
and `m ≥ 3`. -/
lemma sliceReduction_borderSpace {q m : ℕ} (hqm : q + m = 7) (hm3 : 3 ≤ m)
    {V Ki : Submodule K (Mat77 K)}
    (hU : Zpd.A4Paper.borderSpaceK (K := K) q ≤ V) (hKi : Ki ≤ V)
    (hsup : V = Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q) :
    SliceReductionStatement V (Zpd.A4Paper.borderSpaceK (K := K) q) Ki hU hKi := by
  classical
  intro π b hπsurj havoid
  -- The image `W = π(U)` of the border space and its dimension `s`.
  let πU : Zpd.A4Paper.borderSpaceK (K := K) q →ₗ[K] (Fin 3 → K) :=
    π.comp (subIncl hU)
  let W : Submodule K (Fin 3 → K) := LinearMap.range πU
  let s : ℕ := Module.finrank K W

  -- `W` is contained in `K³`, hence `s ≤ 3`.
  have hs3 : s ≤ 3 := by
    calc s = Module.finrank K W := rfl
      _ ≤ Module.finrank K (Fin 3 → K) := Submodule.finrank_le W
      _ = 3 := Module.finrank_fin_fun K

  -- Step 1: `b ∉ W`.  Otherwise the fibre over `b` in `U` is a
  -- rank-at-least-three affine subspace of `M_{7×m}(K)` of dimension
  -- `finrank U - s`, contradicting the affine rank bound.
  have hbW : b ∉ W := by
    intro hb
    obtain ⟨u0, hu0⟩ := LinearMap.mem_range.mp hb
    -- The border equivalence `M_{7×m}(K) ≃ U`.
    let e := Zpd.A4Paper.borderEquiv (K := K) q m hqm
    let ψ : Matrix (Fin 7) (Fin m) K →ₗ[K] (Fin 3 → K) := πU.comp e.toLinearMap
    let M0 : Matrix (Fin 7) (Fin m) K := e.symm u0
    have hψM0 : ψ M0 = b := by
      change πU (e (e.symm u0)) = b
      rw [e.apply_symm_apply]
      exact hu0
    -- The affine fibre `{M : πU(e M) = b}` in `M_{7×m}(K)`.
    let S : AffineSubspace K (Matrix (Fin 7) (Fin m) K) :=
      AffineSubspace.mk' M0 (LinearMap.ker ψ)
    have hSne : (↑S : Set (Matrix (Fin 7) (Fin m) K)).Nonempty :=
      ⟨M0, AffineSubspace.self_mem_mk' M0 (LinearMap.ker ψ)⟩
    have hSrank : ∀ M ∈ S, (3 : ℕ) ≤ Matrix.rank M := by
      intro M hM
      rw [AffineSubspace.mem_mk'] at hM
      have hMker : M - M0 ∈ LinearMap.ker ψ := by
        rwa [vsub_eq_sub] at hM
      have hsub : ψ (M - M0) = 0 := LinearMap.mem_ker.mp hMker
      have hψM : ψ M = b := by
        have h1 : ψ M - ψ M0 = 0 := by
          rw [← map_sub]
          exact hsub
        have h2 : ψ M = ψ M0 := sub_eq_zero.mp h1
        rw [h2, hψM0]
      -- `e M` lies in the fibre set of `V`, so its rank is at least 3.
      have heMfibre : ((e M : Zpd.A4Paper.borderSpaceK (K := K) q) : Mat77 K) ∈
          FiberSet V 3 π b := by
        refine ⟨hU (e M).2, ?_⟩
        change πU (e M) = b
        exact hψM
      have hrank3 : (3 : ℕ) ≤ ((e M : Zpd.A4Paper.borderSpaceK (K := K) q) : Mat77 K).rank :=
        havoid _ heMfibre
      -- `e M = borderExtend M`, whose rank equals the rank of `M`.
      have heM : ((e M : Zpd.A4Paper.borderSpaceK (K := K) q) : Mat77 K) =
          Zpd.A4Paper.borderExtend (K := K) q m hqm M := rfl
      rw [heM, borderExtend_rank q m hqm M] at hrank3
      exact hrank3
    -- Apply the affine rank bound.
    have hbound := finrank_direction_le_of_rank_ge_three (K := K) hm3 S hSne hSrank
    have hker_le : Module.finrank K (LinearMap.ker ψ) ≤ 7 * m - 6 := by
      have hdir : S.direction = LinearMap.ker ψ :=
        AffineSubspace.direction_mk' M0 (LinearMap.ker ψ)
      rwa [hdir] at hbound
    -- Rank-nullity for `ψ`: `s + dim ker ψ = 7m`.
    have hrange : LinearMap.range ψ = W := by
      apply le_antisymm
      · rintro y ⟨M, rfl⟩
        exact ⟨e M, rfl⟩
      · rintro y ⟨u, rfl⟩
        exact ⟨e.symm u, by
          change πU (e (e.symm u)) = πU u
          rw [e.apply_symm_apply]⟩
    have hfinM : Module.finrank K (Matrix (Fin 7) (Fin m) K) = 7 * m := by
      rw [Module.finrank_matrix]
      simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    have hRN : s + Module.finrank K (LinearMap.ker ψ) = 7 * m := by
      have h := LinearMap.finrank_range_add_finrank_ker (K := K) ψ
      rw [hrange, hfinM] at h
      exact h
    -- Arithmetic contradiction: `6 ≤ s` against `s ≤ 3`.
    have hm7 : 6 ≤ 7 * m := by
      have h := Nat.mul_le_mul_left 7 hm3
      exact le_trans (by norm_num : (6 : ℕ) ≤ 7 * 3) h
    have hker6 : Module.finrank K (LinearMap.ker ψ) + 6 ≤ 7 * m := by
      have h := Nat.add_le_add_right hker_le 6
      have hc : (7 * m - 6) + 6 = 7 * m := Nat.sub_add_cancel hm7
      rwa [hc] at h
    have h6s : 6 ≤ s := by
      have h' : Module.finrank K (LinearMap.ker ψ) + 6 ≤
          Module.finrank K (LinearMap.ker ψ) + s := by
        calc Module.finrank K (LinearMap.ker ψ) + 6 ≤ 7 * m := hker6
          _ = s + Module.finrank K (LinearMap.ker ψ) := hRN.symm
          _ = Module.finrank K (LinearMap.ker ψ) + s := Nat.add_comm s _
      exact Nat.add_le_add_iff_left.mp h'
    exact (by norm_num : ¬ (6 : ℕ) ≤ 3) (le_trans h6s hs3)

  -- Step 2: `s ≤ 2`, since `W ≠ ⊤`.
  have hs2 : s ≤ 2 := by
    have hWne : W ≠ ⊤ := by
      intro htop
      apply hbW
      rw [htop]
      exact Submodule.mem_top
    have hlt : Module.finrank K W < Module.finrank K (Fin 3 → K) :=
      Submodule.finrank_lt hWne
    rw [Module.finrank_fin_fun] at hlt
    exact Nat.le_of_lt_succ hlt

  -- Step 3: build the quotient map `φ : K_i → K³/W` and its kernel.
  let πKi : Ki →ₗ[K] (Fin 3 → K) := π.comp (subIncl hKi)
  let φ : Ki →ₗ[K] ((Fin 3 → K) ⧸ W) := W.mkQ.comp πKi
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨v, hv⟩ := W.mkQ_surjective y
    obtain ⟨x, hx⟩ := hπsurj v
    have hxV : (x : Mat77 K) ∈ Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q := by
      rw [← hsup]
      exact x.2
    obtain ⟨k, hkKi, u, hkU, hku⟩ := Submodule.mem_sup.mp hxV
    refine ⟨⟨k, hkKi⟩, ?_⟩
    have hx_eq : x = (⟨k, hKi hkKi⟩ : V) + (⟨u, hU hkU⟩ : V) := by
      apply Subtype.ext
      exact hku.symm
    have hπk : π ⟨k, hKi hkKi⟩ = v - π ⟨u, hU hkU⟩ := by
      have hsum : π ⟨k, hKi hkKi⟩ + π ⟨u, hU hkU⟩ = v := by
        rw [← map_add, ← hx_eq]
        exact hx
      calc π ⟨k, hKi hkKi⟩ = (π ⟨k, hKi hkKi⟩ + π ⟨u, hU hkU⟩) -
            π ⟨u, hU hkU⟩ := (add_sub_cancel_right _ _).symm
        _ = v - π ⟨u, hU hkU⟩ := by rw [hsum]
    have hu_ker : W.mkQ (π ⟨u, hU hkU⟩) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      change πU ⟨u, hkU⟩ ∈ W
      exact LinearMap.mem_range_self πU ⟨u, hkU⟩
    change W.mkQ (π ⟨k, hKi hkKi⟩) = y
    calc W.mkQ (π ⟨k, hKi hkKi⟩) = W.mkQ (v - π ⟨u, hU hkU⟩) := by rw [hπk]
      _ = W.mkQ v - W.mkQ (π ⟨u, hU hkU⟩) := by rw [map_sub]
      _ = y - 0 := by rw [hv, hu_ker]
      _ = y := sub_zero y

  -- A basepoint `p0 ∈ K_i` of `T`: choose `x ∈ V` with `π x = b` and
  -- decompose `x = p0 + u` with `p0 ∈ K_i`, `u ∈ U`.
  obtain ⟨x, hx⟩ := hπsurj b
  have hxV : (x : Mat77 K) ∈ Ki ⊔ Zpd.A4Paper.borderSpaceK (K := K) q := by
    rw [← hsup]
    exact x.2
  obtain ⟨p0, hp0Ki, u0, hu0U, hpx⟩ := Submodule.mem_sup.mp hxV
  have hx_eq : x = (⟨p0, hKi hp0Ki⟩ : V) + (⟨u0, hU hu0U⟩ : V) := by
    apply Subtype.ext
    exact hpx.symm
  have hp0W : b - π ⟨p0, hKi hp0Ki⟩ ∈ W := by
    have hπp0 : π ⟨p0, hKi hp0Ki⟩ = b - π ⟨u0, hU hu0U⟩ := by
      have hsum : π ⟨p0, hKi hp0Ki⟩ + π ⟨u0, hU hu0U⟩ = b := by
        rw [← map_add, ← hx_eq]
        exact hx
      calc π ⟨p0, hKi hp0Ki⟩ = (π ⟨p0, hKi hp0Ki⟩ + π ⟨u0, hU hu0U⟩) -
            π ⟨u0, hU hu0U⟩ := (add_sub_cancel_right _ _).symm
        _ = b - π ⟨u0, hU hu0U⟩ := by rw [hsum]
    have huW : π ⟨u0, hU hu0U⟩ ∈ W := by
      change πU ⟨u0, hu0U⟩ ∈ W
      exact LinearMap.mem_range_self πU ⟨u0, hu0U⟩
    have hEq : b - π ⟨p0, hKi hp0Ki⟩ = π ⟨u0, hU hu0U⟩ := by
      rw [hπp0]
      abel
    rw [hEq]
    exact huW

  -- The direction `D` of `T`, the image of `ker φ` in `M_7(K)`.
  let D : Submodule K (Mat77 K) := (LinearMap.ker φ).map Ki.subtype
  let T : AffineSubspace K (Mat77 K) := AffineSubspace.mk' p0 D

  -- The carrier of `T` is exactly the slice set.
  have hTmem : ∀ A : Mat77 K, A ∈ T ↔ A ∈ SliceTset V Ki hKi π b W := by
    intro A
    constructor
    · intro hA
      rw [AffineSubspace.mem_mk'] at hA
      have hdiff_mem : A - p0 ∈ D := by
        rwa [vsub_eq_sub] at hA
      obtain ⟨y, hyker, hyeq⟩ := Submodule.mem_map.mp hdiff_mem
      have hAminusp0Ki : A - p0 ∈ Ki := by
        rw [← hyeq]
        exact y.2
      have hA_Ki : A ∈ Ki := by
        have hAeq : A = (A - p0) + p0 := by abel
        rw [hAeq]
        exact Submodule.add_mem Ki hAminusp0Ki hp0Ki
      refine ⟨hA_Ki, ?_⟩
      have hφy : φ y = 0 := LinearMap.mem_ker.mp hyker
      have hπdiffW : π ⟨A - p0, hKi hAminusp0Ki⟩ ∈ W := by
        have hφ0 : W.mkQ (π ⟨A - p0, hKi hAminusp0Ki⟩) = 0 := by
          have hyV : (⟨(y : Mat77 K), hKi y.2⟩ : V) =
              ⟨A - p0, hKi hAminusp0Ki⟩ := by
            apply Subtype.ext
            exact hyeq
          rw [← hyV]
          exact hφy
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hφ0
        exact hφ0
      have hA_sub : π ⟨A, hKi hA_Ki⟩ =
          π ⟨p0, hKi hp0Ki⟩ + π ⟨A - p0, hKi hAminusp0Ki⟩ := by
        have hAeq : (⟨A, hKi hA_Ki⟩ : V) =
            ⟨p0, hKi hp0Ki⟩ + ⟨A - p0, hKi hAminusp0Ki⟩ := by
          apply Subtype.ext
          change A = p0 + (A - p0)
          abel
        rw [hAeq, map_add]
      have hEq : b - π ⟨A, hKi hA_Ki⟩ =
          (b - π ⟨p0, hKi hp0Ki⟩) - π ⟨A - p0, hKi hAminusp0Ki⟩ := by
        rw [hA_sub]
        abel
      rw [hEq]
      exact W.sub_mem hp0W hπdiffW
    · intro hA
      obtain ⟨hA_Ki, hAW⟩ := hA
      have hAminusp0Ki : A - p0 ∈ Ki := Submodule.sub_mem Ki hA_Ki hp0Ki
      have hπdiffW : π ⟨A - p0, hKi hAminusp0Ki⟩ ∈ W := by
        have hEq : π ⟨A - p0, hKi hAminusp0Ki⟩ =
            (b - π ⟨p0, hKi hp0Ki⟩) - (b - π ⟨A, hKi hA_Ki⟩) := by
          have hπsub : π ⟨A - p0, hKi hAminusp0Ki⟩ =
              π ⟨A, hKi hA_Ki⟩ - π ⟨p0, hKi hp0Ki⟩ := by
            have hAeq : (⟨A - p0, hKi hAminusp0Ki⟩ : V) =
                ⟨A, hKi hA_Ki⟩ - ⟨p0, hKi hp0Ki⟩ := by
              apply Subtype.ext
              change A - p0 = A - p0
              rfl
            rw [hAeq, map_sub]
          rw [hπsub]
          abel
        rw [hEq]
        exact W.sub_mem hp0W hAW
      have hφ0 : φ ⟨A - p0, hAminusp0Ki⟩ = 0 := by
        change W.mkQ (π ⟨A - p0, hKi hAminusp0Ki⟩) = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hπdiffW
      have hmemD : A - p0 ∈ D := by
        apply Submodule.mem_map.mpr
        refine ⟨⟨A - p0, hAminusp0Ki⟩, ?_, ?_⟩
        · exact LinearMap.mem_ker.mpr hφ0
        · rfl
      rw [AffineSubspace.mem_mk']
      rwa [vsub_eq_sub]

  -- Containment in `K_i`.
  have hTcont : AffContained T Ki := by
    intro A hA
    obtain ⟨hAKi, _⟩ := (hTmem A).mp hA
    exact hAKi

  -- Codimension `dim K_i - dim ker φ = 3 - s`.
  have hcodim : AffCodim Ki T = 3 - s := by
    have hdirT : T.direction = D := AffineSubspace.direction_mk' p0 D
    have hDfin : Module.finrank K D = Module.finrank K (LinearMap.ker φ) :=
      Submodule.finrank_map_subtype_eq Ki (LinearMap.ker φ)
    have hquot : Module.finrank K ((Fin 3 → K) ⧸ W) = 3 - s := by
      have h := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_fin_fun] at h
      exact Nat.eq_sub_of_add_eq h
    have hrangeφ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφsurj
    have hRNφ : (3 - s) + Module.finrank K (LinearMap.ker φ) = Module.finrank K Ki := by
      have h := LinearMap.finrank_range_add_finrank_ker (K := K) φ
      rw [hrangeφ, finrank_top, hquot] at h
      exact h
    unfold AffCodim
    rw [hdirT, hDfin]
    exact Nat.sub_eq_of_eq_add' (by rw [← hRNφ, Nat.add_comm])

  -- Zero is not in `T`, since `0 ∈ T` would force `b ∈ W`.
  have h0notT : (0 : Mat77 K) ∉ (T : Set (Mat77 K)) := by
    intro h0T
    obtain ⟨h0Ki, h0W⟩ := (hTmem 0).mp h0T
    have hzeroV : (⟨(0 : Mat77 K), hKi h0Ki⟩ : V) = 0 := by
      apply Subtype.ext
      rfl
    have hπ0 : π ⟨(0 : Mat77 K), hKi h0Ki⟩ = 0 := by
      rw [hzeroV, map_zero]
    rw [hπ0, sub_zero] at h0W
    exact hbW h0W

  refine ⟨hs2, hbW, T, hTmem, hTcont, hcodim, h0notT⟩

/-! ## The faithful statement `lem:slice-reduction` -/

/-- Lemma `lem:slice-reduction` for both kernel blocks `K_3` and `K_4`. -/
theorem paper_lem_slice_reduction :
    Statement_lem_slice_reduction (K := K) := by
  constructor
  · -- `K_3`: border `q = 4`, `m = 3`.
    have hU : Zpd.A4Paper.borderSpaceK (K := K) 4 ≤ paperVK3 (K := K) := by
      rw [Zpd.A4Paper.borderSpaceK_four]
      exact border3_le_VK3
    have hKi : block3 (K := K) ≤ paperVK3 (K := K) := block3_le_VK3
    have hsup : paperVK3 (K := K) =
        block3 (K := K) ⊔ Zpd.A4Paper.borderSpaceK (K := K) 4 := by
      rw [Zpd.A4Paper.borderSpaceK_four]
      exact VK3_eq_block3_sup_border3
    exact sliceReduction_borderSpace (K := K) (q := 4) (m := 3)
      (by norm_num) (by norm_num) hU hKi hsup
  · -- `K_4`: border `q = 3`, `m = 4`.
    have hU : Zpd.A4Paper.borderSpaceK (K := K) 3 ≤ paperVK4 (K := K) := by
      rw [Zpd.A4Paper.borderSpaceK_three]
      exact border4_le_VK4
    have hKi : block4 (K := K) ≤ paperVK4 (K := K) := block4_le_VK4
    have hsup : paperVK4 (K := K) =
        block4 (K := K) ⊔ Zpd.A4Paper.borderSpaceK (K := K) 3 := by
      rw [Zpd.A4Paper.borderSpaceK_three]
      exact VK4_eq_block4_sup_border4
    exact sliceReduction_borderSpace (K := K) (q := 3) (m := 4)
      (by norm_num) (by norm_num) hU hKi hsup

end ZpdPaperAudit
