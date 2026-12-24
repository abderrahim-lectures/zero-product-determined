import Research.Zpd.AffineRankA5

/-!
# Paper wrapper: `zpd-affine-rank-a5.tex`

Partial formalization of "Affine Rank Avoidance for the Model Algebra `A_5`".
`AffineRankA5` defines `A_5`, its kernel block `K_5`, `V_{K_5}`, and proves
`lem:a5-structure`, `lem:a5-kernel`, `thm:lower`, `mA5 ≥ 40`,
`lem:codim-reduction`, and the conditional exact value
`mA5 = 40` assuming every codimension-three affine subspace meets rank ≤ 2.
The upper-bound geometric lemmas (`prop:reduction`, `lem:no-rank-one-slice`,
`thm:no-s2`, `lem:Etau`, `thm:no-s1`, `thm:no-s0`) and `thm:a5-main` remain
open in Lean and are recorded in `results/formalization-status.md`.
-/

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
          ZpdAffine.A5.basisVec K ⟨j.val + 2, by omega⟩) :=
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

/-- Conditional form of `thm:a5-main`: if every codimension-three affine
subspace of `V_{K_5}` meets rank ≤ 2, then `m(A_5)=40`. -/
theorem paper_thm_a5_main_conditional (K : Type*) [Field K]
    (h : ∀ S : ZpdAffine.A5.AffSub K (ZpdAffine.A5.Mat7 K),
      (∀ M ∈ S.carrier, M ∈ ZpdAffine.A5.VK5 K) →
      Module.finrank K (ZpdAffine.A5.VK5 K) - S.dim = 3 →
      ∃ M ∈ S.carrier, Matrix.rank M ≤ 2) :
    ZpdAffine.A5.mA5 K = 40 :=
  ZpdAffine.A5.mA5_eq_40_of_codim_hit K h

end PaperAffineRankA5
end Zpd
