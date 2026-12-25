import Research.Zpd.AffineRankA5Cases

/-!
# Paper wrapper: `zpd-affine-rank-a5.tex`

Complete formalization of "Affine Rank Avoidance for the Model Algebra
`A_5`".

Every numbered theorem, proposition, corollary and supporting lemma of the
paper is proved unconditionally over an arbitrary field:

* `def:a5`, `lem:a5-structure`, `lem:a5-kernel`, `lem:codim-reduction`
  (in `AffineRankA5.lean`);
* `thm:lower` (`paper_thm_lower`, `paper_mA5_ge_40`);
* `thm:affine-rank-bound` (Rubei/De Seguins Pazzis bound,
  `paper_thm_affine_rank_bound`);
* `lem:rank-one-fibre` (`paper_lem_rank_one_fibre`);
* `prop:reduction` (`paper_prop_reduction`);
* `lem:no-rank-one-slice` (`paper_lem_no_rank_one_slice`);
* `thm:no-s2`, `thm:no-s1`, `thm:no-s0`;
* `lem:Etau` (`paper_lem_Etau`);
* `thm:a5-main` (`paper_thm_a5_main`).
-/

open Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace PaperAffineRankA5

/-- Lemma `lem:a5-structure`. -/
theorem paper_lem_a5_structure {K : Type*} [Field K] :
    (∀ x y z : ZpdAffine.A5.Vec7 K,
        ZpdAffine.A5.a5Mul K (ZpdAffine.A5.a5Mul K x y) z =
          ZpdAffine.A5.a5Mul K x (ZpdAffine.A5.a5Mul K y z)) ∧
      Module.finrank K (ZpdAffine.A5.A5square K) = 5 ∧
      ZpdAffine.A5.AnnL K = ⊥ ∧
      ZpdAffine.A5.AnnR K = Submodule.span K
        (Set.range fun j : Fin 5 =>
          ZpdAffine.A5.basisVec K ⟨j.val + 2, by lia⟩) :=
  ZpdAffine.A5.lem_a5_structure K

/-- Lemma `lem:a5-kernel`. -/
theorem paper_lem_a5_kernel {K : Type*} [Field K] :
    (∀ M : ZpdAffine.A5.Mat72 K, M ∈ ZpdAffine.A5.K5 K ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 0 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 6 1 = 0) ∧
      Module.finrank K (ZpdAffine.A5.K5 K) = 9 ∧
      LinearMap.ker (ZpdAffine.A5.a5TensorMulLin K) =
        ZpdAffine.A5.VK5 K ∧
      Module.finrank K (ZpdAffine.A5.VK5 K) = 44 :=
  ZpdAffine.A5.lem_a5_kernel K

/-- Theorem `thm:lower`: explicit 40-dimensional affine subspace of `V_{K_5}`
inside `ker μ_{A_5}` on which all ranks are ≥ 3. -/
theorem paper_thm_lower (K : Type*) [Field K] :
    (ZpdAffine.A5.lowerAff K).dim = 40 ∧
      (∀ M ∈ (ZpdAffine.A5.lowerAff K).carrier,
        M ∈ ZpdAffine.A5.VK5 K) ∧
      (∀ M ∈ (ZpdAffine.A5.lowerAff K).carrier,
        3 ≤ Matrix.rank M) :=
  ZpdAffine.A5.thm_lower K

/-- Consequence `40 ≤ m(A_5)`. -/
theorem paper_mA5_ge_40 (K : Type*) [Field K] :
    40 ≤ ZpdAffine.A5.mA5 K :=
  ZpdAffine.A5.mA5_ge_40 K

/-- Lemma `lem:codim-reduction`. -/
theorem paper_lem_codim_reduction (K : Type*) [Field K] :
    ZpdAffine.A5.mA5 K ≤ 40 ↔
      ∀ S : ZpdAffine.A5.AffSub K (ZpdAffine.A5.Mat7 K),
        (∀ M ∈ S.carrier, M ∈ ZpdAffine.A5.VK5 K) →
        Module.finrank K (ZpdAffine.A5.VK5 K) - S.dim = 3 →
        ∃ M ∈ S.carrier, Matrix.rank M ≤ 2 :=
  ZpdAffine.A5.lem_codim_reduction K

/-- Theorem `thm:affine-rank-bound` (Rubei 2024, Theorem 9; de Seguins
Pazzis 2011). -/
theorem paper_thm_affine_rank_bound {K : Type*} [Field K] :
    ZpdAffine.A5.thm_affine_rank_bound_statement (K := K) :=
  ZpdAffine.A5.thm_affine_rank_bound (K := K)

/-- Lemma `lem:rank-one-fibre`. -/
theorem paper_lem_rank_one_fibre {K : Type*} [Field K] :
    ZpdAffine.A5.lem_rank_one_fibre_statement (K := K) :=
  ZpdAffine.A5.lem_rank_one_fibre (K := K)

/-- Proposition `prop:reduction`. -/
theorem paper_prop_reduction {K : Type*} [Field K]
    (π : ZpdAffine.A5.VK5 K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K)
    (havoid : ∀ M : ZpdAffine.A5.VK5 K, π M = b → 3 ≤ Matrix.rank M.1) :
    let W := ZpdAffine.A5.imageU π
    let Z := (Fin 3 → K) ⧸ W
    let φ := ZpdAffine.A5.slicePhi π
    let bZ := Submodule.mkQ W b
    b ∉ W ∧
      Module.finrank K W ≤ 2 ∧
      Module.finrank K Z = 3 - Module.finrank K W ∧
      bZ ≠ 0 ∧
      Function.Surjective φ ∧
      (∃ T : ZpdAffine.A5.AffSub K (ZpdAffine.A5.K5 K),
        T.carrier = {A : ZpdAffine.A5.K5 K | φ A = bZ} ∧
        T.carrier.Nonempty ∧
        T.dim = 9 - Module.finrank K Z ∧
        (0 : ZpdAffine.A5.K5 K) ∉ T.carrier) :=
  ZpdAffine.A5.prop_reduction (K := K) π hπ b havoid

/-- Lemma `lem:no-rank-one-slice`. -/
theorem paper_lem_no_rank_one_slice {K : Type*} [Field K]
    (π : ZpdAffine.A5.VK5 K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K)
    (havoid : ∀ M : ZpdAffine.A5.VK5 K, π M = b → 3 ≤ Matrix.rank M.1) :
    ∀ A : ZpdAffine.A5.K5 K,
      ZpdAffine.A5.slicePhi π A =
          Submodule.mkQ (ZpdAffine.A5.imageU π) b →
        2 ≤ Matrix.rank A.1 :=
  ZpdAffine.A5.lem_no_rank_one_slice (K := K) π hπ b havoid

/-- Theorem `thm:no-s2`. -/
theorem paper_thm_no_s2 {K : Type*} [Field K]
    (π : ZpdAffine.A5.VK5 K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K)
    (havoid : ∀ M : ZpdAffine.A5.VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (ZpdAffine.A5.imageU π) = 2) : False :=
  ZpdAffine.A5.thm_no_s2 (K := K) π hπ b havoid hs

/-- Lemma `lem:Etau`. -/
theorem paper_lem_Etau {K : Type*} [Field K] :
    ZpdAffine.A5.lem_Etau_statement (K := K) :=
  ZpdAffine.A5.lem_Etau (K := K)

/-- Theorem `thm:no-s1`. -/
theorem paper_thm_no_s1 {K : Type*} [Field K]
    (π : ZpdAffine.A5.VK5 K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K)
    (havoid : ∀ M : ZpdAffine.A5.VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (ZpdAffine.A5.imageU π) = 1) : False :=
  ZpdAffine.A5.thm_no_s1 (K := K) π hπ b havoid hs

/-- Theorem `thm:no-s0`. -/
theorem paper_thm_no_s0 {K : Type*} [Field K]
    (π : ZpdAffine.A5.VK5 K →ₗ[K] (Fin 3 → K))
    (hπ : Function.Surjective π) (b : Fin 3 → K)
    (havoid : ∀ M : ZpdAffine.A5.VK5 K, π M = b → 3 ≤ Matrix.rank M.1)
    (hs : Module.finrank K (ZpdAffine.A5.imageU π) = 0) : False :=
  ZpdAffine.A5.thm_no_s0 (K := K) π hπ b havoid hs

/-- Main theorem `thm:a5-main`: for every field `K`, `m(A_5) = 40`. -/
theorem paper_thm_a5_main (K : Type*) [Field K] :
    ZpdAffine.A5.mA5 K = 40 :=
  ZpdAffine.A5.thm_a5_main (K := K)

/-- Every codimension-three affine subspace of `V_{K_5}` meets rank `≤ 2`. -/
theorem paper_exists_rank_le_two_of_codim_three {K : Type*} [Field K]
    (S : ZpdAffine.A5.AffSub K (ZpdAffine.A5.Mat7 K))
    (hSV : ∀ M ∈ S.carrier, M ∈ ZpdAffine.A5.VK5 K)
    (hcodim : Module.finrank K (ZpdAffine.A5.VK5 K) - S.dim = 3) :
    ∃ M ∈ S.carrier, Matrix.rank M ≤ 2 :=
  ZpdAffine.A5.exists_rank_le_two_of_codim_three (K := K) S hSV hcodim

end PaperAffineRankA5
end Zpd
