import Research.Zpd.ZadClosure
import Research.Zpd.ZadPath
import Research.Zpd.ZadConcrete
import Research.Zpd.ZadGen
import Research.Zpd.ZadNonunital
import Research.Zpd.ZadSimple
import Research.Zpd.ZadLoopArrow
import Research.Zpd.ZadLocal
import Research.Zpd.ZadTruncated
import Research.Zpd.ZadProd
import Research.Zpd.ZadN2Minimal
import Research.Zpd.ZadT2
import Research.Zpd.ZadMunn
import Research.Zpd.ZadSubmodule
import Research.Zpd.ZadSubmoduleCompletion
import Research.Zpd.ZadPathLoop
import Research.Zpd.ZadIrreducible
import Research.Zpd.ZadTestAlgebra
import Research.Zpd.ZadSemisimple
import Research.Zpd.ZadTruncatedCompletion
import Research.Zpd.ZadCommutative
import Research.Zpd.ZadT2Classification
import Research.Zpd.ZadMunnGenuine

open Research.Zpd

/-!
# Paper wrapper: `zpd-zad-modules.tex`

Paper-facing declarations for *Zero Action Determined Modules for Associative
Algebras*.  Each declaration corresponds to a numbered item of the paper;
the supporting modules contain the detailed proofs.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace PaperZadModules

universe u v w

/-! ## Recalled results (Hu--Xiao [HuXiao2017]) -/

/-- Hu--Xiao Lemma 2.3: tensor criterion for a zero action determined module. -/
theorem paper_lem_recall_kernel {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    Zad.IsZADModule K A V ↔
      LinearMap.ker (Zad.actTensor (Zad.moduleAct K A V)) =
        Zad.zadZ (Zad.moduleAct K A V) :=
  Zad.isZADModule_iff_ker_eq

/-- Hu--Xiao Lemma 2.4: elementwise criterion `a ⊗ v - 1 ⊗ (a v) ∈ Z(A,V)`. -/
theorem paper_lem_recall_elementwise {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    Zad.IsZADModule K A V ↔
      ∀ (a : A) (v : V),
        a ⊗ₜ[K] v - (1 : A) ⊗ₜ[K] (a • v) ∈ Zad.zadZ (Zad.moduleAct K A V) := by
  change Zad.IsZAD (Zad.moduleAct K A V) ↔ _
  rw [Zad.isZAD_iff_tmul_sub_mem (Zad.moduleAct K A V) 1
    (Zad.moduleAct_one K A V)]
  constructor
  · intro h a v
    simpa only [Zad.moduleAct_apply] using h a v
  · intro h a v
    simpa only [Zad.moduleAct_apply] using h a v

/-- Hu--Xiao Lemma 2.5: quotients of zero action determined modules. -/
theorem paper_lem_recall_quotient {K A V U : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
    (π : V →ₗ[A] U) (hπ : Function.Surjective π)
    (hV : Zad.IsZADModule K A V) : Zad.IsZADModule K A U :=
  Zad.isZADModule_of_surjective π hπ hV

/-- Hu--Xiao Lemma 2.6: finite direct sums of zero action determined modules. -/
theorem paper_lem_recall_direct_sum {K A V W : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W] :
    Zad.IsZADModule K A (V × W) ↔ Zad.IsZADModule K A V ∧ Zad.IsZADModule K A W := by
  have hact : Zad.moduleAct K A (V × W) =
      Zad.prodAct (Zad.moduleAct K A V) (Zad.moduleAct K A W) := by
    ext a x <;> rfl
  unfold Zad.IsZADModule
  rw [hact]
  exact Zad.isZAD_prod (Zad.moduleAct K A V) (Zad.moduleAct K A W)

/-- Hu--Xiao Lemma 3.1: zpd algebra iff its regular module is zad. -/
theorem paper_lem_recall_zpd_all {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    IsZPDAlgebra (K := K) (A := A) ↔ Zad.IsZADModule K A A :=
  Zad.isZPDAlgebra_iff_regular_isZADModule

/-- Hu--Xiao Lemma 3.1: a zpd algebra has every module zad. -/
theorem paper_lem_recall_zpd_all_modules {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hzpd : IsZPDAlgebra (K := K) (A := A))
    (V : Type*) [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] :
    Zad.IsZADModule K A V :=
  Zad.isZADModule_of_isZPDAlgebra hzpd V

/-- Hu--Xiao Lemma 3.2: annihilator ideal reduction. -/
theorem paper_lem_recall_annihilator {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (J : Ideal A) (hJ : ∀ j ∈ J, ∀ v : V, j • v = 0) :
    Zad.IsZADModule K A V ↔
      Zad.IsZAD (Zad.quotientAct J (Zad.moduleAct K A V) (by
        intro j hj
        ext v
        exact hJ j hj v)) :=
  Zad.isZADModule_iff_quotient_of_annihilates (K := K) J hJ

/-- Brešar Theorem 2.15: idempotent-generated unital algebras are zpd. -/
theorem paper_thm_recall_idempotent {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : GeneratedByIdempotents (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := A) :=
  isZPD_of_generatedByIdempotents h

/-! ## Tensor kernel and defect calculus -/

/-- Theorem `thm:cyclic-criterion`. -/
theorem paper_thm_cyclic_criterion {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (I : Submodule A A) :
    Zad.IsZADModule K A (A ⧸ I) ↔
      Zad.mulPreimage K A I = Zad.idealTensorSpan K A I :=
  Zad.cyclic_criterion I

/-- Corollary `cor:cyclic-submodule`. -/
theorem paper_cor_cyclic_submodule {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hcyc : ∀ v : V, Zad.IsZADModule K A (Submodule.span A {v})) :
    Zad.IsZADModule K A V :=
  Zad.isZADModule_of_cyclic_submodules hcyc

/-- Proposition `prop:direct-sum-defect`. -/
theorem paper_prop_direct_sum_defect {K A V W : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
    [FiniteDimensional K A] [FiniteDimensional K V] [FiniteDimensional K W] :
    (LinearMap.ker (Zad.actTensor (Zad.moduleAct K A (V × W)))).map
        (TensorProduct.prodRight K K A V W).toLinearMap =
      (LinearMap.ker (Zad.actTensor (Zad.moduleAct K A V))).prod
        (LinearMap.ker (Zad.actTensor (Zad.moduleAct K A W))) ∧
    (Zad.zadZ (Zad.moduleAct K A (V × W))).map
        (TensorProduct.prodRight K K A V W).toLinearMap =
      (Zad.zadZ (Zad.moduleAct K A V)).prod
        (Zad.zadZ (Zad.moduleAct K A W)) ∧
    Zad.zadDefect (Zad.moduleAct K A (V × W)) =
      Zad.zadDefect (Zad.moduleAct K A V) + Zad.zadDefect (Zad.moduleAct K A W) := by
  have hact : Zad.moduleAct K A (V × W) =
      Zad.prodAct (Zad.moduleAct K A V) (Zad.moduleAct K A W) := by
    ext a x <;> rfl
  rw [hact]
  refine ⟨?_, ?_, ?_⟩
  · exact Zad.zadK_prod_map (Zad.moduleAct K A V) (Zad.moduleAct K A W)
  · exact Zad.zadZ_prod_map (Zad.moduleAct K A V) (Zad.moduleAct K A W)
  · exact Zad.zadDefect_prod (Zad.moduleAct K A V) (Zad.moduleAct K A W)

/-- Proposition `prop:sum-submodules`. -/
theorem paper_prop_sum_submodules {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    {ι : Type*} [Fintype ι] (W : ι → Submodule A V)
    (hW : ∀ i, Zad.IsZADModule K A (W i))
    (hsup : ⨆ i, W i = ⊤) : Zad.IsZADModule K A V :=
  Zad.isZADModule_of_iSup_eq_top W hW hsup

/-- Corollary `cor:all-cyclic`, in the same universe: if every cyclic
quotient is zad then every finite-dimensional module is zad. -/
theorem paper_cor_all_cyclic_direction {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K V]
    (hquot : ∀ I : Submodule A A, Zad.IsZADModule K A (A ⧸ I)) :
    Zad.IsZADModule K A V :=
  Zad.isZADModule_of_cyclic_quotients (K := K) (A := A) (V := V) hquot

/-- Corollary `cor:all-cyclic`, in the same universe: every finite-dimensional
module is zad iff every cyclic quotient is. -/
theorem paper_cor_all_cyclic {K A : Type u} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [Module A V]
        [IsScalarTower K A V] [FiniteDimensional K V], Zad.IsZADModule K A V) ↔
      (∀ I : Submodule A A, Zad.IsZADModule K A (A ⧸ I)) :=
  Zad.forall_isZADModule_iff_cyclic_quotients

/-! ## Nonunital decomposition -/

/-- Theorem `thm:nonunital-decomposition`. -/
theorem paper_thm_nonunital_decomposition {K S N V : Type*} [Field K] [Ring S]
    [Algebra K S] [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]
    (ac : DecompAction K S N V) :
    IsCompl ac.Usub ac.Wsub ∧
    actionK ac.act = ac.KBlock ∧
    actionZ ac.act = ac.ZBlock ∧
    (IsZAD ac.act ↔ IsZAD ac.actSU ∧ IsZAD ac.actNW) :=
  ac.nonunital_decomposition

/-- Theorem `thm:nonunital-decomposition`, including the defect formula
`δ_A(V) = δ_S(U) + δ_N(W)` in finite dimension. -/
theorem paper_thm_nonunital_decomposition_defect {K S N V : Type*} [Field K] [Ring S]
    [Algebra K S] [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]
    [FiniteDimensional K S] [FiniteDimensional K N] [FiniteDimensional K V]
    (ac : DecompAction K S N V) :
    IsCompl ac.Usub ac.Wsub ∧
    actionK ac.act = ac.KBlock ∧
    actionZ ac.act = ac.ZBlock ∧
    (IsZAD ac.act ↔ IsZAD ac.actSU ∧ IsZAD ac.actNW) ∧
    actionDefect ac.act = actionDefect ac.actSU + actionDefect ac.actNW :=
  ac.nonunital_decomposition_defect

/-- Corollary `cor:nonunital-regular`. -/
theorem paper_cor_nonunital_regular {K S N : Type*} [Field K] [Ring S]
    [Algebra K S] [AddCommGroup N] [Module K N] :
    IsZAD (regularDecompAction (K := K) (S := S) (N := N)).act ↔
      IsZPDAlgebra (K := K) (A := S) :=
  nonunital_regular_zad_iff

/-! ## Loop-arrow theorem -/

/-- Theorem `thm:loop-arrow`. -/
theorem paper_thm_loop_arrow {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (M : LoopArrow.LoopModule k F V) :
    M.defect = Module.finrank F (LoopArrow.LoopModule.imx M) -
      Module.finrank F ↥(LoopArrow.LoopModule.S M ⊓ LoopArrow.LoopModule.imx M) :=
  LoopArrow.LoopModule.defect_eq_loop_arrow M

/-- Corollary `cor:loop-arrow-criterion`. -/
theorem paper_cor_loop_arrow_criterion {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (M : LoopArrow.LoopModule k F V) :
    M.IsZad ↔ LoopArrow.LoopModule.imx M ≤ LoopArrow.LoopModule.S M :=
  LoopArrow.LoopModule.isZad_iff M

/-! ## Local algebras: `thm:local-modules` -/

/-- Theorem `thm:local-modules` (i): if the residue division algebra has
dimension `> 1`, no nonzero finite-dimensional module is zero action
determined. -/
theorem paper_thm_local_modules_part_i {K A V : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K A] [FiniteDimensional K V]
    (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a ∉ J, IsUnit a) (hd : 1 < Module.finrank K (A ⧸ J))
    (hne : Nontrivial V) : ¬ Zad.IsZADModule K A V :=
  Zad.local_not_isZADModule_of_finrank_residue_gt_one J hunit hd hne

/-- Theorem `thm:local-modules` (ii): the simple module `D = A/J` has defect
`d(d-1)` and fails when `d > 1`. -/
theorem paper_thm_local_modules_part_ii {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a ∉ J, IsUnit a) :
    Zad.zadDefect (Zad.moduleAct K A (A ⧸ J)) =
        (Module.finrank K (A ⧸ J) : ℤ) *
          ((Module.finrank K (A ⧸ J) : ℤ) - 1) ∧
    (1 < Module.finrank K (A ⧸ J) → ¬ Zad.IsZADModule K A (A ⧸ J)) := by
  refine ⟨Zad.local_quotient_module_defect J hunit, ?_⟩
  intro hd hzad
  have hzero := (Zad.zadDefect_eq_zero_iff
    (Zad.moduleAct K A (A ⧸ J))).mpr hzad
  rw [Zad.local_quotient_module_defect J hunit] at hzero
  have hd' : (1 : ℤ) < (Module.finrank K (A ⧸ J) : ℤ) := by
    exact_mod_cast hd
  have hpos : (0 : ℤ) < (Module.finrank K (A ⧸ J) : ℤ) *
      ((Module.finrank K (A ⧸ J) : ℤ) - 1) := by
    have hpos1 : (0 : ℤ) < (Module.finrank K (A ⧸ J) : ℤ) - 1 := by
      linarith
    exact mul_pos (by linarith) hpos1
  linarith

/-- Theorem `thm:local-modules` (iii): when `D = F`, a finite-dimensional
module is zero action determined iff `J` annihilates it. -/
theorem paper_thm_local_modules_part_iii {K A V : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [FiniteDimensional K A] [FiniteDimensional K V]
    (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a ∉ J, IsUnit a) (hd : Module.finrank K (A ⧸ J) = 1) :
    Zad.IsZADModule K A V ↔ ∀ j ∈ J, ∀ v : V, j • v = 0 :=
  Zad.local_isZADModule_iff_J_smul_zero_of_finrank_one J hunit hd

/-- Theorem `thm:local-modules` (iv): when `D = F` and `J ≠ 0`, there is a
two-dimensional failing representation (hence a failing module of dimension
`2`). -/
theorem paper_thm_local_modules_part_iv {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a ∉ J, IsUnit a)
    (hd : Module.finrank K (A ⧸ J) = 1) (hJne : J ≠ ⊥) :
    ∃ ρ : A →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K),
      ρ 1 = LinearMap.id ∧
      (∀ a b : A, (ρ a).comp (ρ b) = ρ (a * b)) ∧
      ¬ Zad.IsZAD ρ :=
  Zad.local_exists_two_dim_failing_action J hunit hd hJne

/-! ## Truncated polynomial algebras: `thm:truncated-modules` -/

/-- Theorem `thm:truncated-modules`, span formula for `Z(A_m, J_k)`. -/
theorem paper_thm_truncated_modules_span {K : Type*} [Field K] (m k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    Zad.zadZ (ZadTruncated.truncActionJ (K := K) m k) =
      Submodule.span K
        {T | ∃ (a : Fin m) (b : Fin k),
          k ≤ (b : ℕ) + (a : ℕ) ∧
          T = (ZadTruncated.truncBasis (K := K) m) a ⊗ₜ[K]
            (ZadTruncated.stdBasis (K := K) k) b} :=
  ZadTruncated.zadZ_J_eq_monomials m k hk hkm

/-- Theorem `thm:truncated-modules`, `dim K(A_m, J_k) = (m-1)k`. -/
theorem paper_thm_truncated_modules_finrank_K {K : Type*} [Field K] (m k : ℕ)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Module.finrank K ↥(Zad.zadK (ZadTruncated.truncActionJ (K := K) m k)) =
      (m - 1) * k :=
  ZadTruncated.finrank_zadK_J m k hm

/-- Theorem `thm:truncated-modules`, `dim Z(A_m, J_k) = k(2m-k-1)/2`. -/
theorem paper_thm_truncated_modules_finrank_Z {K : Type*} [Field K] (m k : ℕ)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Module.finrank K ↥(Zad.zadZ (ZadTruncated.truncActionJ (K := K) m k)) =
      k * (2 * m - k - 1) / 2 :=
  ZadTruncated.finrank_zadZ_J m k hk hkm

/-- Theorem `thm:truncated-modules`, `δ(A_m, J_k) = binom(k, 2)`. -/
theorem paper_thm_truncated_modules_defect {K : Type*} [Field K] (m k : ℕ)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Zad.zadDefect (ZadTruncated.truncActionJ (K := K) m k) =
      (Nat.choose k 2 : ℤ) :=
  ZadTruncated.defect_J m k hm hk hkm

/-! ## Semisimple algebras: supporting results for `thm:semisimple-modules` -/

/-- Supporting result for `thm:semisimple-modules`: the regular module of a
division algebra `D` is zero action determined iff `dim_F D = 1`. -/
theorem paper_semisimple_division_self {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] :
    Zad.IsZADModule K D D ↔ Module.finrank K D = 1 :=
  Zad.isZADModule_division_self_iff

/-- Supporting result for `thm:semisimple-modules`: a finite-dimensional
division `F`-algebra is zero product determined iff its dimension is `1`. -/
theorem paper_semisimple_division_zpd {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] :
    IsZPDAlgebra (K := K) (A := D) ↔ Module.finrank K D = 1 :=
  Zad.isZPDAlgebra_division_iff

/-- Supporting result for `thm:semisimple-modules`: for `n ≥ 2`, the matrix
algebra `M_n(D)` over a division algebra is zero product determined and every
module over it is zero action determined. -/
theorem paper_semisimple_matrix_division {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] {n : ℕ} (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) D) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module K V]
      [Module (Matrix (Fin n) (Fin n) D) V]
      [IsScalarTower K (Matrix (Fin n) (Fin n) D) V],
      Zad.IsZADModule K (Matrix (Fin n) (Fin n) D) V := by
  refine ⟨Zad.matrix_isZPDAlgebra_division hn, ?_⟩
  intro V _ _ _ _
  exact Zad.matrix_all_modules_zad_division hn V

/-! ## Path, incidence and matrix algebras -/

/-- Theorem `thm:path-modules` (i): a finite loop-free quiver has zero product
determined path algebra, and every module over it is zero action determined. -/
theorem paper_thm_path_modules_loop_free {K V : Type*} [Field K] [Quiver V]
    [Fintype V] (hloop : ∀ (a b : V) (x : a ⟶ b), a ≠ b) :
    IsZPDAlgebra (K := K) (A := PathQuiver.PathAlgebra K V) ∧
    ∀ (W : Type*) [AddCommGroup W] [Module K W]
      [Module (PathQuiver.PathAlgebra K V) W]
      [IsScalarTower K (PathQuiver.PathAlgebra K V) W],
      Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W := by
  refine ⟨Zad.path_isZPDAlgebra_of_loop_free (K := K) (V := V) hloop, ?_⟩
  intro W _ _ _ _
  exact Zad.path_all_modules_zad_of_loop_free (K := K) (V := V) hloop W

/-- Corollary `cor:incidence-modules`: the incidence algebra of a finite poset
is generated by idempotents, hence zpd, and all its modules are zad. -/
theorem paper_cor_incidence_modules {F P : Type*} [Field F] [PartialOrder P]
    [Fintype P] [DecidableEq P] :
    IsZPDAlgebra (K := F) (A := PathIncidence.incidenceAlg (F := F) (P := P)) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module F V]
      [Module (PathIncidence.incidenceAlg (F := F) (P := P)) V]
      [IsScalarTower F (PathIncidence.incidenceAlg (F := F) (P := P)) V],
      Zad.IsZADModule F (PathIncidence.incidenceAlg (F := F) (P := P)) V := by
  refine ⟨Zad.incidence_isZPDAlgebra (F := F) (P := P), ?_⟩
  intro V _ _ _ _
  exact Zad.incidence_all_modules_zad (F := F) (P := P) V

/-- Corollary `cor:matrix-cycle-modules` (i), zad part: every module over
`T_2(F)` is zero action determined. -/
theorem paper_cor_matrix_cycle_t2 {F : Type*} [Field F] :
    IsZPDAlgebra (K := F) (A := ZadT2.T2 F) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Module (ZadT2.T2 F) V]
      [IsScalarTower F (ZadT2.T2 F) V],
      Zad.IsZADModule F (ZadT2.T2 F) V := by
  refine ⟨ZadT2.t2_zpd F, ?_⟩
  intro V _ _ _ _
  exact ZadT2.t2_all_modules_zad F V

/-- Corollary `cor:matrix-cycle-modules` (ii): every module over `M_n(F)`
(`n ≥ 2`) is zero action determined. -/
theorem paper_cor_matrix_cycle_matrix {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) F) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module F V]
      [Module (Matrix (Fin n) (Fin n) F) V]
      [IsScalarTower F (Matrix (Fin n) (Fin n) F) V],
      Zad.IsZADModule F (Matrix (Fin n) (Fin n) F) V := by
  refine ⟨Zad.matrix_isZPDAlgebra (F := F) (n := Fin n), ?_⟩
  intro V _ _ _ _
  exact Zad.matrix_all_modules_zad (F := F) (n := Fin n) V

/-- Corollary `cor:matrix-cycle-modules` (iii): for `q ≥ 2`, the truncated
`q`-cycle algebra `B_q` is zpd and every module over it is zad. -/
theorem paper_cor_matrix_cycle_bq {F : Type*} [Field F] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) :
    IsZPDAlgebra (K := F) (A := TruncatedCycle.Bq F q) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module F V]
      [Module (TruncatedCycle.Bq F q) V]
      [IsScalarTower F (TruncatedCycle.Bq F q) V],
      Zad.IsZADModule F (TruncatedCycle.Bq F q) V := by
  refine ⟨Zad.bq_isZPDAlgebra (F := F) hq, ?_⟩
  intro V _ _ _ _
  exact Zad.bq_all_modules_zad (F := F) hq V

/-! ## Concrete examples -/

/-- Proposition `prop:end-criterion-fails`: the counterexample `A_NC` with a
three-dimensional module whose endomorphism algebra has dimension `2`, defect
`2`, and which is not zad. -/
theorem paper_prop_end_criterion_fails {K : Type*} [Field K] :
    Module.finrank K (Fin 3 → K) = 3 ∧
      Module.finrank K ↥(ZadConcrete.NC4.EndSpace (K := K)) = 2 ∧
      Module.finrank K ↥(ZadConcrete.NC4.mod K).KsubCoord = 9 ∧
      Module.finrank K ↥(ZadConcrete.NC4.mod K).ZsubCoord = 7 ∧
      (ZadConcrete.NC4.mod K).defect = 2 ∧
      ¬ (ZadConcrete.NC4.mod K).IsZad ∧
      Module.finrank K (Fin 3 → K) >
        Module.finrank K ↥(ZadConcrete.NC4.EndSpace (K := K)) :=
  ZadConcrete.NC4.prop_end_criterion_fails

/-- Proposition `prop:n2-first-failure`, dimension-at-most-three part. -/
theorem paper_prop_n2_le_three {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (act : (Fin 2 → K) →ₗ[K] V →ₗ[K] V)
    (hact : ∀ (a b : Fin 2 → K) (v : V), act a (act b v) = 0)
    [FiniteDimensional K V] (hdim : Module.finrank K V ≤ 3) :
    Zad.IsZAD act :=
  Zad.N2.isZAD_of_finrank_le_three act hact hdim

/-- Proposition `prop:n2-first-failure`, explicit four-dimensional failure. -/
theorem paper_prop_n2_first_failure_explicit {K : Type*} [Field K] :
    Module.finrank K ((Fin 2 → K) × (Fin 2 → K)) = 4 ∧
    (∀ (a b : Fin 2 → K) (v : (Fin 2 → K) × (Fin 2 → K)),
      (Zad.N2.actM4 K) a ((Zad.N2.actM4 K) b v) = 0) ∧
    Module.finrank K ↥(Zad.zadK (Zad.N2.actM4 K)) = 6 ∧
    Module.finrank K ↥(Zad.zadZ (Zad.N2.actM4 K)) = 5 ∧
    Zad.zadDefect (Zad.N2.actM4 K) = 1 ∧
    ¬ Zad.IsZAD (Zad.N2.actM4 K) :=
  Zad.N2.prop_n2_first_failure_explicit

/-- Proposition `prop:n2-supermodule`: the five-dimensional module `W_5`
contains `M_4` invariantly and is zad. -/
theorem paper_prop_n2_supermodule {K : Type*} [Field K] :
    (∀ (i : Fin 2) (v : Fin 4 → K),
      (ZadConcrete.N2.inclV K) ((ZadConcrete.N2.modM4 K).actVec
        (Pi.single i (1 : K)) v) =
      (ZadConcrete.N2.modW5 K).actVec (Pi.single i (1 : K))
        ((ZadConcrete.N2.inclV K) v)) ∧
    Module.finrank K ↥(ZadConcrete.N2.modW5 K).KsubCoord = 8 ∧
    Module.finrank K ↥(ZadConcrete.N2.modW5 K).ZsubCoord = 8 ∧
    (ZadConcrete.N2.modW5 K).defect = 0 ∧
    (ZadConcrete.N2.modW5 K).IsZad :=
  ZadConcrete.N2.prop_n2_supermodule

/-- Corollary `cor:munn-example`: the Munn algebra `M_2(F[ε]/ε²)` with
product `X E_11 Y` has a failing two-dimensional module and regular-module
invariants `(dim K, dim Z, defect) = (56, 52, 4)`. -/
theorem paper_cor_munn_example {K : Type*} [Field K] :
    Module.finrank K (Bool → K) = 2 ∧
      ¬ Zad.IsZAD (ZadMunn.Mquot K).actBilin ∧
      Module.finrank K ↥(Zad.zadK (ZadMunn.Mreg K).actBilin) = 56 ∧
      Module.finrank K ↥(Zad.zadZ (ZadMunn.Mreg K).actBilin) = 52 ∧
      Zad.zadDefect (ZadMunn.Mreg K).actBilin = 4 :=
  ZadMunn.munn_example

/-- Supporting construction for `cor:submodule-failure`: the three-dimensional
`A_4`-module `T_8` is zero action determined, has defect `0`, is cyclic and is
faithful. -/
theorem paper_cor_submodule_failure_T8 {F : Type*} [Field F] :
    ∃ M : LoopArrow.LoopModule 1 F (Fin 3 → F),
      M.IsZad ∧ M.defect = 0 ∧ LoopArrow.Sub.IsCyclic M ∧
        LoopArrow.Sub.IsFaithful M := by
  refine ⟨LoopArrow.Sub.T8 (F := F), ?_, ?_, ?_, ?_⟩
  · exact LoopArrow.Sub.T8_isZad
  · exact LoopArrow.Sub.T8_defect
  · exact LoopArrow.Sub.T8_isCyclic
  · exact LoopArrow.Sub.T8_isFaithful

/-- Theorem `thm:path-modules` (i), literal form: a finite loop-free quiver
has path algebra generated by idempotents, hence zero product determined, and
every module over it is zero action determined. -/
theorem paper_thm_path_modules_loop_free_generated {K : Type u} [Field K]
    {V : Type v} [Quiver V] [Fintype V]
    (hloop : ∀ (a b : V) (_x : a ⟶ b), a ≠ b) :
    GeneratedByIdempotents (K := K) (A := PathQuiver.PathAlgebra K V) ∧
      IsZPDAlgebra (K := K) (A := PathQuiver.PathAlgebra K V) ∧
      ∀ (W : Type w) [AddCommGroup W] [Module K W]
        [Module (PathQuiver.PathAlgebra K V) W]
        [IsScalarTower K (PathQuiver.PathAlgebra K V) W],
        Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W := by
  -- Combine idempotent generation, its zpd consequence, and the
  -- all-modules consequence of zpd.
  refine ⟨PathQuiver.path_generatedByIdempotents (K := K) (V := V) hloop,
    Zad.path_isZPDAlgebra_of_loop_free (K := K) (V := V) hloop, ?_⟩
  intro W _ _ _ _
  exact Zad.path_all_modules_zad_of_loop_free (K := K) (V := V) hloop W

/-- Theorem `thm:path-modules` (ii), universe-general form: a finite quiver
with a loop has a two-dimensional failing path-algebra module, and every
one-dimensional module (in any universe) is zero action determined. -/
theorem paper_thm_path_modules_has_loop_general {K : Type u} [Field K]
    {V : Type v} [Quiver V] [Fintype V]
    (hloop : ∃ v : V, Nonempty (v ⟶ v)) :
    (∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : Module (PathQuiver.PathAlgebra K V) W)
      (_ : IsScalarTower K (PathQuiver.PathAlgebra K V) W)
      (_ : FiniteDimensional K W),
      Module.finrank K W = 2 ∧
        ¬ Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) ∧
    (∀ (W : Type w) [AddCommGroup W] [Module K W]
      [Module (PathQuiver.PathAlgebra K V) W]
      [IsScalarTower K (PathQuiver.PathAlgebra K V) W]
      [FiniteDimensional K W],
      Module.finrank K W = 1 →
        Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) := by
  -- Extract the loop vertex and arrow, then use the two part (ii) lemmas.
  rcases hloop with ⟨v, ⟨ℓ⟩⟩
  refine ⟨PathLoop.path_loop_failing_two_dim (K := K) (V := V) v ℓ, ?_⟩
  intro W _ _ _ _ _ hW
  exact PathLoop.path_one_dim_isZADModule (K := K) (V := V) W hW

end PaperZadModules
end Zpd