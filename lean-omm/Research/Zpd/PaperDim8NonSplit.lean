import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Models
import Research.Zpd.Dim8Derivation
import Research.Zpd.Dim8Quadratic

/-!
# Paper wrapper: `zpd-dim8-nonsplit.tex`

Paper-facing declarations for "Eight-Dimensional Zero Product Determined
Algebras with Non-Split Semisimple Quotient".
The proofs of the recalled structure results, the concrete models and the
quadratic-extension dichotomy live in `Dim8NonSplit`, `Dim8Models`,
`Dim8Derivation` and `Dim8Quadratic`.  The full classification and exact
defects are recorded as open in `results/formalization-status.md`.
-/

open scoped TensorProduct
open Matrix

namespace Zpd
namespace PaperDim8

/-- Theorem `thm:idempotent-zpd` (Brešar). -/
theorem paper_thm_idempotent_zpd {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hgen : GeneratedByIdempotents (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := A) :=
  ZpdPaper.thm_idempotent_zpd (F := F) (A := A) hgen

/-- Corollary `thm:quotient-zpd` (Brešar). -/
theorem paper_thm_quotient_zpd {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (f : A →ₐ[F] B) (hf : Function.Surjective f)
    (hA : IsZPDAlgebra (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := B) :=
  ZpdPaper.thm_quotient_zpd (F := F) (A := A) (B := B) f hf hA

/-- Proposition `thm:product-2zpd` (Bajuk--Brešar). -/
theorem paper_thm_product_2zpd {F A B : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] :
    (IsTwoSidedZPDAlgebra (K := F) (A := A) ∧
      IsTwoSidedZPDAlgebra (K := F) (A := B)) ↔
    IsTwoSidedZPDAlgebra (K := F) (A := A × B) :=
  ZpdPaper.thm_product_2zpd (F := F) (A := A) (B := B)

/-- Theorem `thm:wedderburn-artin` (Drozd--Kirichenko). -/
theorem paper_thm_wedderburn_artin {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] :
    ZpdPaper.IsSemisimpleAlgebra F A ↔
      ∃ (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
        (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i))
        (_ : ∀ i, Module.Finite F (D i)) (_ : ∀ i, NeZero (d i)),
        Nonempty (A ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  ZpdPaper.thm_wedderburn_artin (F := F) (A := A)

/-- Proposition `thm:radical-nilpotent` (Drozd--Kirichenko). -/
theorem paper_thm_radical_nilpotent {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    IsNilpotent (Ring.jacobson A) ∧
      ∀ I : Ideal A, IsNilpotent I → I ≤ Ring.jacobson A :=
  ZpdPaper.thm_radical_nilpotent (F := F) (A := A)

/-- Lemma `lem:quotient-semisimple`. -/
theorem paper_lem_quotient_semisimple {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    ZpdPaper.IsSemisimpleAlgebra F (A ⧸ Ring.jacobson A) :=
  ZpdPaper.lem_quotient_semisimple (F := F) (A := A)

/-- Lemma `lem:rank-identity`: `rank T_A = n + dim [A,A]` and
`dim ker T_A = n² - n - dim [A,A]`. -/
theorem paper_lem_rank_identity {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    let n := Module.finrank F A
    Module.finrank F (LinearMap.range (ZpdPaper.TA F A)) =
        n + Module.finrank F (ZpdPaper.commutatorSubspace F A) ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) =
        n ^ 2 - n - Module.finrank F (ZpdPaper.commutatorSubspace F A) :=
  ZpdPaper.lem_rank_identity (F := F) (A := A)

/-- Lemma `lem:two-sided-criterion`. -/
theorem paper_lem_two_sided_criterion {F A : Type*} [Field F] [Ring A] [Algebra F A] :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔
      ZpdPaper.W0 F A = LinearMap.ker (ZpdPaper.TA F A) :=
  ZpdPaper.lem_two_sided_criterion (F := F) (A := A)

/-- Lemma `lem:quadratic`: a degree-two field extension is separable, or is
purely inseparable in characteristic two with a nonsquare generator. -/
theorem paper_lem_quadratic {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] :
    Algebra.IsSeparable F L ∨
      (CharP F 2 ∧ ∃ c : F, ¬ IsSquare c ∧ ∃ α : L,
        α ^ 2 = algebraMap F L c ∧
        (∀ x : L, ∃ r s : F, x = algebraMap F L r + algebraMap F L s * α) ∧
        IsPurelyInseparable F L) :=
  quadratic_dichotomy

/-- The `M₂(L)` zpd assertion in Proposition `prop:simple`, and non-2-zpd in
the purely inseparable case via the derivation of `Dim8Quadratic`. -/
theorem paper_prop_simple_partial {F L : Type*} [Field F] [Field L] [Algebra F L] :
    IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) :=
  Models.matrix2_isZPDAlgebra (K := F) (R := L)

/-- The non-2-zpd half of Proposition `prop:simple` in the purely inseparable
quadratic case. -/
theorem paper_prop_simple_pure_inseparable_not_twoSided
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Algebra.IsQuadraticExtension F L] [IsPurelyInseparable F L] [CharP F 2] :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) L) := by
  have hns : ¬ Algebra.IsSeparable F L :=
    not_isSeparable_of_isPurelyInseparable (F := F) (L := L)
  obtain ⟨α, c, d, hαsq, hc, hspan, hdα, hdF, hdleib, hker, hdd, him⟩ :=
    exists_inseparable_derivation (F := F) (L := L) hns
  obtain ⟨lam, hlam⟩ : ∃ lam : L →ₗ[F] F, lam 1 ≠ 0 := by
    have hli : LinearIndepOn F (fun _ : Unit => (1 : L)) Set.univ := by
      rw [linearIndepOn_univ_iff]
      simpa using (linearIndependent_unique_iff (R := F)
        (v := fun _ : Unit => (1 : L))).mpr (one_ne_zero : (1 : L) ≠ 0)
    obtain ⟨lam, hlam⟩ := Module.exists_dual_forall_apply_eq_one (K := F)
      (V := L) (s := Set.univ) (v := fun _ : Unit => (1 : L)) hli
    refine ⟨lam, ?_⟩
    have h := hlam () (Set.mem_univ ())
    rw [h]
    exact one_ne_zero
  refine Models.matrix2_not_twoSidedZPD_of_derivation (F := F) (D := L)
    d hdleib lam α ?_
  simpa [hdα] using hlam

/-- Theorem `thm:d8` partially: `D₈ = M₂(F[ε]/(ε²))` is zpd and not 2-zpd
over every field.  The numerical rank/defect equalities are still open in Lean. -/
theorem paper_thm_d8_zpd_not_twoSided (F : Type*) [Field F] :
    IsZPDAlgebra (K := F) (A := Models.D8 F) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := Models.D8 F) :=
  ⟨Models.D8_isZPDAlgebra F, Models.D8_not_isTwoSidedZPDAlgebra F⟩

/-- Theorem `thm:qd` partially: for a purely inseparable quadratic extension
`L/F`, `M₂(L)` is zpd and not 2-zpd.  The numerical rank/defect equalities are
still open in Lean. -/
theorem paper_thm_qd_zpd_not_twoSided {F D : Type*} [Field F] [Field D] [Algebra F D]
    [Algebra.IsQuadraticExtension F D] [IsPurelyInseparable F D] [CharP F 2] :
    IsZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) ∧
      ¬ IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin 2) (Fin 2) D) := by
  refine ⟨Models.matrix2_isZPDAlgebra (K := F) (R := D), ?_⟩
  have hns : ¬ Algebra.IsSeparable F D :=
    not_isSeparable_of_isPurelyInseparable (F := F) (L := D)
  obtain ⟨α, c, d, hαsq, hc, hspan, hdα, hdF, hdleib, hker, hdd, him⟩ :=
    exists_inseparable_derivation (F := F) (L := D) hns
  obtain ⟨lam, hlam⟩ : ∃ lam : D →ₗ[F] F, lam 1 ≠ 0 := by
    have hli : LinearIndepOn F (fun _ : Unit => (1 : D)) Set.univ := by
      rw [linearIndepOn_univ_iff]
      simpa using (linearIndependent_unique_iff (R := F)
        (v := fun _ : Unit => (1 : D))).mpr (one_ne_zero : (1 : D) ≠ 0)
    obtain ⟨lam, hlam⟩ := Module.exists_dual_forall_apply_eq_one (K := F)
      (V := D) (s := Set.univ) (v := fun _ : Unit => (1 : D)) hli
    refine ⟨lam, ?_⟩
    have h := hlam () (Set.mem_univ ())
    rw [h]
    exact one_ne_zero
  refine Models.matrix2_not_twoSidedZPD_of_derivation (F := F) (D := D)
    d hdleib lam α ?_
  simpa [hdα] using hlam

end PaperDim8
end Zpd
