import Mathlib
import Research.Zpd.AffineRankFoundation
import Research.Zpd.AffineRankA3
import Research.Zpd.AffineRankA4
import Research.Zpd.AffineRankA4Lower

/-!
# Audit definitions for `zpd-affine-rank-a4.tex`

This file reads the paper's definitions into Lean and proves that the various
existing models of the `A_3` and `A_4` multiplication kernels agree.  No
`sorry`, `admit`, new axioms, `unsafe` or `native_decide` are used.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdPaperAudit

variable {K : Type*} [Field K]

abbrev Mat77 (K : Type*) := Matrix (Fin 7) (Fin 7) K
abbrev Mat73 (K : Type*) := Matrix (Fin 7) (Fin 3) K
abbrev Mat74 (K : Type*) := Matrix (Fin 7) (Fin 4) K

/-! ## The two model algebras of Definition `def:a3a4` -/

/-- Structure constants of `A_3` in the paper basis `e,v,w,u,x,y,z`
(indices `0,...,6`), with the eight nonzero products of (1.1):
`e²=e`, `ve=v`, `we=w`, `ue=u`, `xw=u`, `yv=w`, `zv=u`, `xy=z`. -/
def a3Struct (i j k : Fin 7) : K :=
  if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨
     (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 3 ∧ j = 0 ∧ k = 3) ∨
     (i = 4 ∧ j = 2 ∧ k = 3) ∨ (i = 5 ∧ j = 1 ∧ k = 2) ∨
     (i = 6 ∧ j = 1 ∧ k = 3) ∨ (i = 4 ∧ j = 5 ∧ k = 6)
    then (1 : K) else 0

/-- The model algebra `A_3` over `K`. -/
def A3Alg (K : Type*) [Field K] : StructAlgebra K 7 :=
  ⟨fun i j k => a3Struct (K := K) i j k⟩

/-- Structure constants of `A_4` in the paper basis `e,y₁,y₂,y₃,y₄,c₁,c₂`. -/
def a4Struct (i j k : Fin 7) : K := Zpd.A4Lower.a4c (K := K) i j k

/-- The model algebra `A_4` over `K`. -/
def A4Alg (K : Type*) [Field K] : StructAlgebra K 7 :=
  ⟨fun i j k => a4Struct (K := K) i j k⟩

/-! ## Kernel equations of the two structure-constant algebras -/

lemma sum_a3Struct_zero (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 0) = M 0 0 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma sum_a3Struct_one (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 1) = M 1 0 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma sum_a3Struct_two (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 2) = M 2 0 + M 5 1 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma sum_a3Struct_three (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 3) =
      M 3 0 + M 4 2 + M 6 1 := by
  simp [Fin.sum_univ_seven, a3Struct, add_assoc]

lemma sum_a3Struct_four (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 4) = 0 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma sum_a3Struct_five (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 5) = 0 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma sum_a3Struct_six (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 6) = M 4 5 := by
  simp [Fin.sum_univ_seven, a3Struct]

lemma mem_A3Alg_kerMuMat_iff (M : Mat77 K) :
    M ∈ (A3Alg K).kerMuMat ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 5 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 4 2 + M 6 1 = 0 := by
  rw [StructAlgebra.mem_kerMuMat]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h6 := h 6
    simp only [A3Alg] at h0 h1 h2 h3 h6
    rw [sum_a3Struct_zero] at h0
    rw [sum_a3Struct_one] at h1
    rw [sum_a3Struct_two] at h2
    rw [sum_a3Struct_three] at h3
    rw [sum_a3Struct_six] at h6
    exact ⟨h0, h1, h6, h2, h3⟩
  · rintro ⟨h0, h1, h45, h2, h3⟩
    intro k
    fin_cases k
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 0) = 0
      rw [sum_a3Struct_zero, h0]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 1) = 0
      rw [sum_a3Struct_one, h1]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 2) = 0
      rw [sum_a3Struct_two, h2]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 3) = 0
      rw [sum_a3Struct_three, h3]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 4) = 0
      rw [sum_a3Struct_four]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 5) = 0
      rw [sum_a3Struct_five]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a3Struct (K := K) i j 6) = 0
      rw [sum_a3Struct_six, h45]

lemma sum_a4Struct_zero (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 0) = M 0 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma sum_a4Struct_one (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 1) = M 1 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma sum_a4Struct_two (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 2) = M 2 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma sum_a4Struct_three (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 3) = M 3 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma sum_a4Struct_four (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 4) =
      M 4 0 + M 5 1 + M 6 2 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c, add_assoc]

lemma sum_a4Struct_five (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 5) = 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma sum_a4Struct_six (M : Mat77 K) :
    (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 6) = 0 := by
  simp [Fin.sum_univ_seven, a4Struct, Zpd.A4Lower.a4c]

lemma mem_A4Alg_kerMuMat_iff (M : Mat77 K) :
    M ∈ (A4Alg K).kerMuMat ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 := by
  rw [StructAlgebra.mem_kerMuMat]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp only [A4Alg] at h0 h1 h2 h3 h4
    rw [sum_a4Struct_zero] at h0
    rw [sum_a4Struct_one] at h1
    rw [sum_a4Struct_two] at h2
    rw [sum_a4Struct_three] at h3
    rw [sum_a4Struct_four] at h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    intro k
    fin_cases k
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 0) = 0
      rw [sum_a4Struct_zero, h0]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 1) = 0
      rw [sum_a4Struct_one, h1]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 2) = 0
      rw [sum_a4Struct_two, h2]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 3) = 0
      rw [sum_a4Struct_three, h3]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 4) = 0
      rw [sum_a4Struct_four, h4]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 5) = 0
      rw [sum_a4Struct_five]
    · dsimp only
      change (∑ i : Fin 7, ∑ j : Fin 7, M i j * a4Struct (K := K) i j 6) = 0
      rw [sum_a4Struct_six]

/-! ## Agreement of the kernel spaces with the existing Lean models -/

lemma A4Alg_kerMuMat_eq_VK4_A4Lower :
    (A4Alg K).kerMuMat = Zpd.A4Lower.VK4 (K := K) := by
  ext M
  rw [mem_A4Alg_kerMuMat_iff, Zpd.A4Lower.mem_VK4_iff]

lemma A4Alg_kerMuMat_eq_VK4_affineRank :
    (A4Alg K).kerMuMat = ZpdAffineRankA4.VK4 (K := K) := by
  ext M
  rw [mem_A4Alg_kerMuMat_iff, ZpdAffineRankA4.mem_VK4_iff]

lemma VK4_A4Lower_eq_affineRank :
    Zpd.A4Lower.VK4 (K := K) = ZpdAffineRankA4.VK4 (K := K) := by
  ext M
  rw [Zpd.A4Lower.mem_VK4_iff, ZpdAffineRankA4.mem_VK4_iff]

lemma VK3_A4Lower_eq_kerA3 :
    Zpd.A4Lower.VK3 K = ZpdAffineA3.kerA3 (K := K) := by
  ext M
  rw [Zpd.A4Lower.mem_VK3_iff, ZpdAffineA3.mem_kerA3_iff]

/-! ## The adapted column permutation relating the two bases of `A₃` -/

/-- The permutation `adapted column -> original column` of `A_3`:
adapted order `e,v,w,y,u,x,z` versus paper order `e,v,w,u,x,y,z`. -/
noncomputable def sigmaA3 : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective (fun i : Fin 7 => ![0, 1, 2, 5, 3, 4, 6] i) (by decide)

lemma sigmaA3_apply (i : Fin 7) :
    sigmaA3 i = ![0, 1, 2, 5, 3, 4, 6] i := rfl

lemma cA3_eq_a3Struct (i j k : Fin 7) :
    ZpdAffineA3.cA3 (K := K) i j k = a3Struct (K := K) i (sigmaA3 j) k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ZpdAffineA3.cA3, a3Struct, sigmaA3]

/-- Column permutation on `7 × 7` matrices: `(colEquiv e M) i j = M i (e j)`. -/
noncomputable def colEquiv (e : Fin 7 ≃ Fin 7) : Mat77 K ≃ₗ[K] Mat77 K where
  toFun M := M.submatrix id e
  invFun M := M.submatrix id e.symm
  left_inv M := by
    ext i j
    simp [Matrix.submatrix]
  right_inv M := by
    ext i j
    simp [Matrix.submatrix]
  map_add' A B := by
    ext i j
    simp [Matrix.submatrix]
  map_smul' a M := by
    ext i j
    simp [Matrix.submatrix]

lemma colEquiv_apply (e : Fin 7 ≃ Fin 7) (M : Mat77 K) (i j : Fin 7) :
    colEquiv e M i j = M i (e j) := rfl

lemma colEquiv_rank (e : Fin 7 ≃ Fin 7) (M : Mat77 K) :
    (colEquiv e M).rank = M.rank := by
  have h := Matrix.rank_submatrix M (Equiv.refl (Fin 7)) e
  simpa [colEquiv, Matrix.submatrix] using h

lemma mem_A3Alg_kerMuMat_iff_colEquiv (M : Mat77 K) :
    M ∈ (A3Alg K).kerMuMat ↔
      colEquiv sigmaA3 M ∈ ZpdAffineA3.kerA3 (K := K) := by
  rw [mem_A3Alg_kerMuMat_iff, ZpdAffineA3.mem_kerA3_iff]
  constructor
  · rintro ⟨h00, h10, h45, h20, h30⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [colEquiv_apply, sigmaA3] using h00
    · simpa [colEquiv_apply, sigmaA3] using h10
    · simpa [colEquiv_apply, sigmaA3] using h45
    · simpa [colEquiv_apply, sigmaA3] using h20
    · simpa [colEquiv_apply, sigmaA3] using h30
  · rintro ⟨h00, h10, h43, h20, h30⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [colEquiv_apply, sigmaA3] using h00
    · simpa [colEquiv_apply, sigmaA3] using h10
    · simpa [colEquiv_apply, sigmaA3] using h43
    · simpa [colEquiv_apply, sigmaA3] using h20
    · simpa [colEquiv_apply, sigmaA3] using h30

lemma A3Alg_kerMuMat_eq_map_kerA3 :
    (A3Alg K).kerMuMat =
      (ZpdAffineA3.kerA3 (K := K)).map (colEquiv sigmaA3.symm).toLinearMap := by
  ext M
  constructor
  · intro hM
    have hN : colEquiv sigmaA3 M ∈ ZpdAffineA3.kerA3 (K := K) :=
      (mem_A3Alg_kerMuMat_iff_colEquiv M).mp hM
    refine Submodule.mem_map.mpr ⟨colEquiv sigmaA3 M, hN, ?_⟩
    simp [colEquiv]
  · rintro ⟨N, hN, rfl⟩
    apply (mem_A3Alg_kerMuMat_iff_colEquiv _).mpr
    simpa [colEquiv] using hN

/-! ## The paper invariant `m(A)` from Definition `def:m` -/

/-- Definition `def:m`: the affine rank-avoidance value of the multiplication
kernel of a seven-dimensional algebra with structure constants `A`. -/
noncomputable def paperM (A : StructAlgebra K 7) : ℕ :=
  ZpdAffineRank.mValue A.kerMuMat

/-- The kernel block `K_4` of Definition `def:kernels`. -/
noncomputable def paperK4 : Submodule K (Mat73 K) := ZpdAffineRankA4.K4 (K := K)

/-- The kernel block `K_3` of Definition `def:kernels`. -/
noncomputable def paperK3 : Submodule K (Mat74 K) := ZpdAffineA3.kerK3 (K := K)

/-- The full kernel space `V_{K_4}` of Definition `def:kernels`. -/
noncomputable def paperVK4 : Submodule K (Mat77 K) := Zpd.A4Lower.VK4 (K := K)

/-- The full adapted kernel space `V_{K_3}` of Definition `def:kernels`. -/
noncomputable def paperVK3 : Submodule K (Mat77 K) := Zpd.A4Lower.VK3 K

noncomputable def paperMA3 (K : Type*) [Field K] : ℕ := paperM (K := K) (A3Alg K)
noncomputable def paperMA4 (K : Type*) [Field K] : ℕ := paperM (K := K) (A4Alg K)

/-! ## Invariance of `mValue` under rank-preserving linear equivalences -/

lemma mValue_eq_of_rankPreservingEquiv
    (e : Mat77 K ≃ₗ[K] Mat77 K)
    (he : ∀ A, (e A).rank = A.rank)
    (V : Submodule K (Mat77 K)) :
    ZpdAffineRank.mValue (V.map e.toLinearMap) =
      ZpdAffineRank.mValue V := by
  unfold ZpdAffineRank.mValue
  congr 1
  ext d
  constructor
  · rintro ⟨S, hSV, hne, havoid, hdim⟩
    let f : Mat77 K →ᵃ[K] Mat77 K := e.symm.toLinearMap.toAffineMap
    refine ⟨AffineSubspace.map f S, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ AffineSubspace.map f S at hx
      rw [AffineSubspace.mem_map] at hx
      obtain ⟨y, hyS, rfl⟩ := hx
      have hyV : y ∈ V.map e.toLinearMap := hSV hyS
      rw [Submodule.mem_map] at hyV
      obtain ⟨v, hvV, hveq⟩ := hyV
      have hy : y = e v := hveq.symm
      change e.symm y ∈ V
      have : e.symm y = v := by rw [hy, e.symm_apply_apply]
      rw [this]
      exact hvV
    · obtain ⟨y, hyS⟩ := hne
      refine ⟨e.symm y, ?_⟩
      change e.symm y ∈ AffineSubspace.map f S
      rw [AffineSubspace.mem_map]
      exact ⟨y, hyS, rfl⟩
    · intro x hx
      change x ∈ AffineSubspace.map f S at hx
      rw [AffineSubspace.mem_map] at hx
      obtain ⟨y, hyS, rfl⟩ := hx
      have hrank_y : 3 ≤ y.rank := havoid y hyS
      have hrank_x : (e.symm y).rank = y.rank := by
        have h := he (e.symm y)
        rw [e.apply_symm_apply] at h
        exact h.symm
      change 3 ≤ (e.symm y).rank
      rw [hrank_x]
      exact hrank_y
    · have hdir : (AffineSubspace.map f S).direction =
          Submodule.map (e.symm : Mat77 K →ₗ[K] Mat77 K) S.direction := by
        rw [AffineSubspace.map_direction]
        rfl
      change Module.finrank K (AffineSubspace.map f S).direction = d
      rw [hdir]
      exact (LinearEquiv.finrank_map_eq e.symm S.direction).trans hdim
  · rintro ⟨S, hSV, hne, havoid, hdim⟩
    let f : Mat77 K →ᵃ[K] Mat77 K := e.toLinearMap.toAffineMap
    refine ⟨AffineSubspace.map f S, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change x ∈ AffineSubspace.map f S at hx
      rw [AffineSubspace.mem_map] at hx
      obtain ⟨y, hyS, rfl⟩ := hx
      exact Submodule.mem_map.mpr ⟨y, hSV hyS, rfl⟩
    · obtain ⟨y, hyS⟩ := hne
      refine ⟨e y, ?_⟩
      change e y ∈ AffineSubspace.map f S
      rw [AffineSubspace.mem_map]
      exact ⟨y, hyS, rfl⟩
    · intro x hx
      change x ∈ AffineSubspace.map f S at hx
      rw [AffineSubspace.mem_map] at hx
      obtain ⟨y, hyS, rfl⟩ := hx
      have hrank_y : 3 ≤ y.rank := havoid y hyS
      change 3 ≤ (e y).rank
      rw [he y]
      exact hrank_y
    · have hdir : (AffineSubspace.map f S).direction =
          Submodule.map (e : Mat77 K →ₗ[K] Mat77 K) S.direction := by
        rw [AffineSubspace.map_direction]
        rfl
      change Module.finrank K (AffineSubspace.map f S).direction = d
      rw [hdir]
      exact (LinearEquiv.finrank_map_eq e S.direction).trans hdim

/-! ## Consequences: `m(A_4)` and `m(A_3)` agree with the matrix models -/

lemma paperMA4_eq_mValue_VK4 :
    paperMA4 (K := K) = ZpdAffineRank.mValue (paperVK4 (K := K)) := by
  unfold paperMA4 paperM paperVK4
  rw [A4Alg_kerMuMat_eq_VK4_A4Lower]

lemma paperMA3_eq_mValue_kerA3 :
    paperMA3 (K := K) = ZpdAffineRank.mValue (ZpdAffineA3.kerA3 (K := K)) := by
  unfold paperMA3 paperM
  rw [A3Alg_kerMuMat_eq_map_kerA3]
  exact mValue_eq_of_rankPreservingEquiv (colEquiv sigmaA3.symm)
    (colEquiv_rank sigmaA3.symm) (ZpdAffineA3.kerA3 (K := K))

end ZpdPaperAudit
