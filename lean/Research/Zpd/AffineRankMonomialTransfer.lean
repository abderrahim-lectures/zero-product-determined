import Research.Zpd.AffineRankMonomialBase

/-!
# Entrywise transfer along a ring equivalence

This module develops elementary transfer lemmas for matrices and vector spaces along
a ring equivalence `e : K ≃+* L`: the entrywise map preserves affine subspaces,
linear dimensions, matrix rank, and the monomial kernel `Vmon`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false

namespace ZpdAffineRank.Monomial

open scoped Matrix

variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

/-- Entrywise action of a ring equivalence on functions `ι → K`. -/
def funEquiv (ι : Type*) : (ι → K) ≃ (ι → L) :=
  Equiv.piCongrRight (fun _ => e.toEquiv)

@[simp] lemma funEquiv_apply (ι : Type*) (f : ι → K) (i : ι) :
    funEquiv e ι f i = e (f i) := rfl

@[simp] lemma funEquiv_symm_apply (ι : Type*) (g : ι → L) (i : ι) :
    (funEquiv e ι).symm g i = e.symm (g i) := rfl

lemma funEquiv_add (ι : Type*) (f g : ι → K) :
    funEquiv e ι (f + g) = funEquiv e ι f + funEquiv e ι g := by
  funext i
  simp only [funEquiv_apply, Pi.add_apply, map_add]

lemma funEquiv_zero (ι : Type*) :
    funEquiv e ι (0 : ι → K) = 0 := by
  funext i
  simp only [funEquiv_apply, Pi.zero_apply, map_zero]

lemma funEquiv_smul (ι : Type*) (c : K) (f : ι → K) :
    funEquiv e ι (c • f) = e c • funEquiv e ι f := by
  funext i
  simp only [funEquiv_apply, Pi.smul_apply, smul_eq_mul, map_mul]

lemma funEquiv_symm_smul (ι : Type*) (c : L) (f : ι → L) :
    (funEquiv e ι).symm (c • f) = e.symm c • (funEquiv e ι).symm f := by
  funext i
  simp only [funEquiv_symm_apply, Pi.smul_apply, smul_eq_mul, map_mul]

lemma funEquiv_map_sum {ι α : Type*} [Fintype α] (f : α → ι → K) (c : α → K) :
    funEquiv e ι (∑ i, c i • f i) = ∑ i, e (c i) • funEquiv e ι (f i) := by
  classical
  induction' (Finset.univ : Finset α) using Finset.induction_on with a s ha ih
  · simp only [Finset.sum_empty, funEquiv_zero]
  · rw [Finset.sum_insert ha, Finset.sum_insert ha, funEquiv_add, funEquiv_smul, ih]

/-- Image of a `K`-subspace of `ι → K` under the entrywise ring equivalence. -/
def mapSubmoduleFun (ι : Type*) (D : Submodule K (ι → K)) :
    Submodule L (ι → L) where
  carrier := {g | ∃ f ∈ D, funEquiv e ι f = g}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    refine ⟨f₁ + f₂, D.add_mem hf₁ hf₂, ?_⟩
    rw [funEquiv_add]
  zero_mem' := ⟨0, D.zero_mem, funEquiv_zero e ι⟩
  smul_mem' := by
    rintro c g ⟨f, hf, rfl⟩
    refine ⟨(e.symm c) • f, D.smul_mem (e.symm c) hf, ?_⟩
    rw [funEquiv_smul, RingEquiv.apply_symm_apply]

lemma mem_mapSubmoduleFun {ι : Type*} {D : Submodule K (ι → K)} {g : ι → L} :
    g ∈ mapSubmoduleFun e ι D ↔ ∃ f ∈ D, funEquiv e ι f = g := Iff.rfl

/-- The entrywise equivalence preserves the dimension of a subspace. -/
lemma finrank_mapSubmoduleFun {ι : Type*} [Fintype ι] (D : Submodule K (ι → K)) :
    Module.finrank L (mapSubmoduleFun e ι D) = Module.finrank K D := by
  classical
  let d := Module.finrank K D
  let b : Module.Basis (Fin d) K D := Module.finBasis K D
  let v : Fin d → mapSubmoduleFun e ι D := fun i =>
    ⟨funEquiv e ι (b i).1, ⟨(b i).1, (b i).2, rfl⟩⟩
  have hli : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : (∑ i, g i • (v i : ι → L)) = 0 := by
      have h := congrArg Subtype.val hg
      simpa using h
    have hfun : funEquiv e ι (∑ i, e.symm (g i) • (b i).1) = 0 := by
      calc funEquiv e ι (∑ i, e.symm (g i) • (b i).1)
          = ∑ i, e (e.symm (g i)) • funEquiv e ι (b i).1 :=
            funEquiv_map_sum e (fun i => (b i).1) (fun i => e.symm (g i))
        _ = ∑ i, g i • (v i : ι → L) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [RingEquiv.apply_symm_apply]
        _ = 0 := hval
    have hsum_fun : ∑ i, e.symm (g i) • (b i).1 = 0 :=
      (funEquiv e ι).injective (by simpa [funEquiv_zero] using hfun)
    have hsum : ∑ i, e.symm (g i) • b i = 0 := by
      apply Subtype.ext
      simpa using hsum_fun
    have hcoeff := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun i => e.symm (g i)) hsum
    intro i
    have h := congrArg e (hcoeff i)
    simpa using h
  have hsp : ⊤ ≤ Submodule.span L (Set.range v) := by
    intro y hy
    rcases y.2 with ⟨f, hf, hfy⟩
    let u : D := ⟨f, hf⟩
    have hrepr := congrArg (fun z : D => (z : ι → K)) (b.sum_repr u)
    have hrepr' : (∑ i, b.repr u i • (b i).1 : ι → K) = f := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrepr
    have hf_fun : f = ∑ i, b.repr u i • (b i).1 := hrepr'.symm
    have hsum : funEquiv e ι f =
        ∑ i, e (b.repr u i) • (v i : ι → L) := by
      calc funEquiv e ι f
          = funEquiv e ι (∑ i, b.repr u i • (b i).1) := by rw [hf_fun]
        _ = ∑ i, e (b.repr u i) • funEquiv e ι (b i).1 :=
            funEquiv_map_sum e (fun i => (b i).1) (fun i => b.repr u i)
        _ = ∑ i, e (b.repr u i) • (v i : ι → L) := rfl
    let svec : mapSubmoduleFun e ι D :=
      ∑ i, e (b.repr u i) • v i
    have hy_eq : y = svec := by
      apply Subtype.ext
      rw [← hfy]
      simpa [svec] using hsum
    rw [hy_eq]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let vb : Module.Basis (Fin d) L (mapSubmoduleFun e ι D) :=
    Module.Basis.mk hli hsp
  have hcard := Module.finrank_eq_card_basis vb
  simpa [d] using hcard

/-- The entrywise image of the span of the columns is the span of the image
columns. -/
lemma mapSubmoduleFun_span_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    mapSubmoduleFun e (Fin m) (Submodule.span K (Set.range A.col)) =
      Submodule.span L (Set.range (A.map e).col) := by
  classical
  have hcol : ∀ j : Fin n, (A.map e).col j = funEquiv e (Fin m) (A.col j) := by
    intro j
    rfl
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => e (c j), ?_⟩
    calc ∑ j, e (c j) • (A.map e).col j
        = ∑ j, e (c j) • funEquiv e (Fin m) (A.col j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hcol j]
      _ = funEquiv e (Fin m) (∑ j, c j • A.col j) :=
          (funEquiv_map_sum e (fun j => A.col j) c).symm
  · intro hg
    rw [Submodule.mem_span_range_iff_exists_fun] at hg
    rcases hg with ⟨d, rfl⟩
    refine ⟨∑ j, e.symm (d j) • A.col j, ?_, ?_⟩
    · rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j => e.symm (d j), rfl⟩
    · calc funEquiv e (Fin m) (∑ j, e.symm (d j) • A.col j)
          = ∑ j, e (e.symm (d j)) • funEquiv e (Fin m) (A.col j) :=
            funEquiv_map_sum e (fun j => A.col j) (fun j => e.symm (d j))
        _ = ∑ j, d j • (A.map e).col j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [RingEquiv.apply_symm_apply]
            rw [hcol j]

/-- The entrywise ring equivalence preserves matrix rank. -/
lemma rank_map_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (A.map e).rank = A.rank := by
  rw [← Matrix.finrank_span_range_col (A.map e), ← Matrix.finrank_span_range_col A]
  rw [← mapSubmoduleFun_span_col e A, finrank_mapSubmoduleFun e]

/-! ## Matrices and submodules -/

/-- The entrywise equivalence on matrices induced by a ring equivalence. -/
def matEquiv {m n : ℕ} : Matrix (Fin m) (Fin n) K ≃ Matrix (Fin m) (Fin n) L where
  toFun M := M.map e
  invFun N := N.map e.symm
  left_inv M := by
    ext i j
    simp only [Matrix.map_apply, RingEquiv.symm_apply_apply]
  right_inv N := by
    ext i j
    simp only [Matrix.map_apply, RingEquiv.apply_symm_apply]

@[simp] lemma matEquiv_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    matEquiv e M = M.map e := rfl

lemma matEquiv_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) K) :
    matEquiv e (M + N) = matEquiv e M + matEquiv e N := by
  ext i j
  simp only [matEquiv_apply, Matrix.map_apply, Matrix.add_apply, map_add]

lemma matEquiv_zero {m n : ℕ} :
    matEquiv e (0 : Matrix (Fin m) (Fin n) K) = 0 := by
  ext i j
  simp only [matEquiv_apply, Matrix.map_apply, Matrix.zero_apply, map_zero]

lemma matEquiv_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    matEquiv e (-M) = -matEquiv e M := by
  ext i j
  simp only [matEquiv_apply, Matrix.map_apply, Matrix.neg_apply, map_neg]

lemma matEquiv_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) K) :
    matEquiv e (M - N) = matEquiv e M - matEquiv e N := by
  ext i j
  simp only [matEquiv_apply, Matrix.map_apply, Matrix.sub_apply, map_sub]

lemma matEquiv_smul {m n : ℕ} (c : K) (M : Matrix (Fin m) (Fin n) K) :
    matEquiv e (c • M) = e c • matEquiv e M := by
  ext i j
  simp only [matEquiv_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Image of a `K`-submodule of `7 × 7` matrices under the entrywise ring
equivalence. -/
def mapSubmoduleMat (D : Submodule K (Mat7 K)) : Submodule L (Mat7 L) where
  carrier := {N | ∃ M ∈ D, matEquiv e M = N}
  add_mem' := by
    rintro N₁ N₂ ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, rfl⟩
    refine ⟨M₁ + M₂, D.add_mem hM₁ hM₂, ?_⟩
    rw [matEquiv_add]
  zero_mem' := ⟨0, D.zero_mem, matEquiv_zero e⟩
  smul_mem' := by
    rintro c N ⟨M, hM, rfl⟩
    refine ⟨(e.symm c) • M, D.smul_mem (e.symm c) hM, ?_⟩
    rw [matEquiv_smul, RingEquiv.apply_symm_apply]

lemma mem_mapSubmoduleMat {D : Submodule K (Mat7 K)} {N : Mat7 L} :
    N ∈ mapSubmoduleMat e D ↔ ∃ M ∈ D, matEquiv e M = N := Iff.rfl

/-- Entrywise ring equivalence preserves the dimension of a submodule of
matrices. -/
lemma finrank_mapSubmoduleMat (D : Submodule K (Mat7 K)) :
    Module.finrank L (mapSubmoduleMat e D) = Module.finrank K D := by
  classical
  let d := Module.finrank K D
  let b : Module.Basis (Fin d) K D := Module.finBasis K D
  let v : Fin d → mapSubmoduleMat e D := fun i =>
    ⟨matEquiv e (b i).1, ⟨(b i).1, (b i).2, rfl⟩⟩
  have hli : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : (∑ i, g i • (v i : Mat7 L)) = 0 := by
      have h := congrArg Subtype.val hg
      simpa using h
    have hsum_fun : ∑ i, e.symm (g i) • (b i).1 = 0 := by
      apply (matEquiv e).injective
      -- map the sum by the additive equivalence
      rw [matEquiv_zero]
      calc matEquiv e (∑ i, e.symm (g i) • (b i).1)
          = ∑ i, e (e.symm (g i)) • matEquiv e (b i).1 := by
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, matEquiv_zero]
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, matEquiv_add, matEquiv_smul, ih]
        _ = ∑ i, g i • (v i : Mat7 L) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [RingEquiv.apply_symm_apply]
        _ = 0 := hval
    have hsum : ∑ i, e.symm (g i) • b i = 0 := by
      apply Subtype.ext
      simpa using hsum_fun
    have hcoeff := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun i => e.symm (g i)) hsum
    intro i
    have h := congrArg e (hcoeff i)
    simpa using h
  have hsp : ⊤ ≤ Submodule.span L (Set.range v) := by
    intro y hy
    rcases y.2 with ⟨f, hf, hfy⟩
    let u : D := ⟨f, hf⟩
    have hrepr := congrArg (fun z : D => (z : Mat7 K)) (b.sum_repr u)
    have hrepr' : (∑ i, b.repr u i • (b i).1) = f := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrepr
    have hf_fun : f = ∑ i, b.repr u i • (b i).1 := hrepr'.symm
    let svec : mapSubmoduleMat e D := ∑ i, e (b.repr u i) • v i
    have hsvec_coe : (svec : Mat7 L) =
        ∑ i, e (b.repr u i) • (v i : Mat7 L) := by
      simp only [svec, Submodule.coe_sum, Submodule.coe_smul]
    have hsum : matEquiv e f = (svec : Mat7 L) := by
      rw [hsvec_coe]
      calc matEquiv e f
          = matEquiv e (∑ i, b.repr u i • (b i).1) := by rw [hf_fun]
        _ = ∑ i, e (b.repr u i) • matEquiv e (b i).1 := by
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, matEquiv_zero]
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, matEquiv_add, matEquiv_smul, ih]
        _ = ∑ i, e (b.repr u i) • (v i : Mat7 L) := rfl
    have hy_eq : y = svec := by
      apply Subtype.ext
      rw [← hfy]
      exact hsum
    rw [hy_eq]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let vb : Module.Basis (Fin d) L (mapSubmoduleMat e D) := Module.Basis.mk hli hsp
  have hcard := Module.finrank_eq_card_basis vb
  simpa [d] using hcard

/-! ## Preservation of `KSpace`, `Vmon`, and rank -/

lemma convL_map (C : Mat5 K) (k : Fin 5) :
    convL L (C.map e) k = e (convL K C k) := by
  unfold convL
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp only [map_zero]

lemma mem_KSpace_map_iff (C : Mat5 K) :
    C.map e ∈ KSpace L ↔ C ∈ KSpace K := by
  constructor
  · intro h
    change convL K C = 0
    ext k
    apply e.injective
    rw [← convL_map e C k]
    have hk : convL L (C.map e) k = 0 := congrFun h k
    rw [hk]
    simp only [Pi.zero_apply, map_zero]
  · intro h
    change convL L (C.map e) = 0
    ext k
    rw [convL_map e C k]
    have hk : convL K C k = 0 := congrFun h k
    rw [hk, map_zero]
    simp only [Pi.zero_apply]

lemma topLeft_map (M : Mat7 K) :
    topLeftLin L (M.map e) = (topLeftLin K M).map e := by
  ext i j
  rfl

lemma mem_Vmon_map_iff (M : Mat7 K) :
    M.map e ∈ Vmon L ↔ M ∈ Vmon K := by
  rw [mem_Vmon_iff, mem_Vmon_iff, topLeft_map, mem_KSpace_map_iff]

lemma mapSubmoduleMat_Vmon :
    mapSubmoduleMat e (Vmon K) = Vmon L := by
  ext N
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact (mem_Vmon_map_iff e M).mpr hM
  · intro hN
    refine ⟨N.map e.symm, ?_, ?_⟩
    · exact (mem_Vmon_map_iff e.symm N).mpr hN
    · ext i j
      simp only [matEquiv_apply, Matrix.map_apply, RingEquiv.apply_symm_apply]

include e

/-- The entrywise equivalence maps an avoiding affine subspace of `Vmon K` to
an avoiding affine subspace of `Vmon L` with the same direction dimension. -/
lemma map_affineSubspace_avoiding {S : AffineSubspace K (Mat7 K)}
    (hSV : (↑S : Set (Mat7 K)) ⊆ (↑(Vmon K) : Set (Mat7 K)))
    (hne : (↑S : Set (Mat7 K)).Nonempty)
    (hav : AvoidsRankLe2 S) :
    ∃ S' : AffineSubspace L (Mat7 L),
      (↑S' : Set (Mat7 L)) ⊆ (↑(Vmon L) : Set (Mat7 L)) ∧
      (↑S' : Set (Mat7 L)).Nonempty ∧ AvoidsRankLe2 S' ∧
      Module.finrank L S'.direction = Module.finrank K S.direction := by
  classical
  obtain ⟨p, hpS⟩ := hne
  let p' : Mat7 L := matEquiv e p
  let S' : AffineSubspace L (Mat7 L) :=
    AffineSubspace.mk' p' (mapSubmoduleMat e S.direction)
  have hmem : ∀ x : Mat7 K, matEquiv e x ∈ S' ↔ x ∈ S := by
    intro x
    rw [show S' = AffineSubspace.mk' p' (mapSubmoduleMat e S.direction) from rfl,
      AffineSubspace.mem_mk']
    have hvsub : matEquiv e x -ᵥ p' = matEquiv e (x -ᵥ p) := by
      ext i j
      change e (x i j) - e (p i j) = e (x i j - p i j)
      rw [map_sub]
    rw [hvsub, mem_mapSubmoduleMat]
    constructor
    · rintro ⟨M, hM, hMx⟩
      have hMx' : M = x -ᵥ p := (matEquiv e).injective hMx
      rw [hMx'] at hM
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpS x).mp hM
    · intro hx
      refine ⟨x -ᵥ p, ?_, ?_⟩
      · exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpS x).mpr hx
      · rfl
  have himage : ∀ y : Mat7 L, y ∈ S' ↔ ∃ x ∈ S, matEquiv e x = y := by
    intro y
    constructor
    · intro hy
      refine ⟨matEquiv e.symm y, ?_, ?_⟩
      · apply (hmem (matEquiv e.symm y)).mp
        have hval : matEquiv e (matEquiv e.symm y) = y := by
          ext i j
          simp only [matEquiv_apply, Matrix.map_apply, RingEquiv.apply_symm_apply]
        rwa [hval]
      · ext i j
        simp only [matEquiv_apply, Matrix.map_apply, RingEquiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
  refine ⟨S', ?_, ⟨p', ?_⟩, ?_, ?_⟩
  · intro y hy'
    obtain ⟨x, hxS, rfl⟩ := (himage y).mp hy'
    exact (mem_Vmon_map_iff e x).mpr (hSV hxS)
  · exact (hmem p).mpr hpS
  · intro y hy'
    obtain ⟨x, hxS, rfl⟩ := (himage y).mp hy'
    rw [show matEquiv e x = x.map e from rfl, rank_map_eq]
    exact hav x hxS
  · have hdir : S'.direction = mapSubmoduleMat e S.direction := by
      rw [show S' = AffineSubspace.mk' p' (mapSubmoduleMat e S.direction) from rfl,
        AffineSubspace.direction_mk']
    rw [hdir, finrank_mapSubmoduleMat]

/-- The invariant `mValue (Vmon _)` is monotone under a ring equivalence. -/
lemma mValue_Vmon_le_of_ringEquiv :
    ZpdAffineRank.mValue (Vmon K) ≤ ZpdAffineRank.mValue (Vmon L) := by
  classical
  have hbK := mValue_bddAbove_mat7 (K := K) (Vmon K)
  have hbL := mValue_bddAbove_mat7 (K := L) (Vmon L)
  have hsupK : ZpdAffineRank.mValue (Vmon K) = Nat.find hbK := by
    unfold ZpdAffineRank.mValue
    exact Nat.sSup_def hbK
  have hsupL : ZpdAffineRank.mValue (Vmon L) = Nat.find hbL := by
    unfold ZpdAffineRank.mValue
    exact Nat.sSup_def hbL
  rw [hsupK, hsupL]
  apply Nat.find_le
  intro a ha
  rcases ha with ⟨S, hSV, hne, hav, hdim⟩
  obtain ⟨S', hS'V, hne', hav', hdim'⟩ :=
    map_affineSubspace_avoiding e hSV hne hav
  have hmemL : a ∈ {d : ℕ | ∃ S : AffineSubspace L (Mat7 L),
      (↑S : Set (Mat7 L)) ⊆ (↑(Vmon L) : Set (Mat7 L)) ∧
      (↑S : Set (Mat7 L)).Nonempty ∧ AvoidsRankLe2 S ∧
      Module.finrank L S.direction = d} :=
    ⟨S', hS'V, hne', hav', by rw [hdim', hdim]⟩
  exact Nat.find_spec hbL a hmemL

/-- The invariant `mValue (Vmon _)` is preserved by a ring equivalence. -/
lemma mValue_Vmon_eq_of_ringEquiv :
    ZpdAffineRank.mValue (Vmon K) = ZpdAffineRank.mValue (Vmon L) :=
  le_antisymm (mValue_Vmon_le_of_ringEquiv e) (mValue_Vmon_le_of_ringEquiv e.symm)

end ZpdAffineRank.Monomial
