import Research.Zpd.PaperNullstellensatzM2SimultaneousResidual

/-!
# Coherent signed-cube expansions at the two split-two words

The earlier same-word cancellation theorem chooses the source and residual
expansions independently. This file instead chooses source and target
expansions once and gives the residual the induced expansion. The same two
lists are then evaluated at the isolated word `σ` and at an `A`-good word `τ`.
The resulting equations are term-level signed-cube identities; they are not a
proof of scalar synchronization.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeTermCoherence

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.SimultaneousResidual

variable {F : Type*} [Field F]

/-- Pointwise evaluation of a finite signed-cube expansion as a list sum. -/
lemma evalList_apply {m t : ℕ} (Cs : List (CubeTerm F m t))
    (σ : Equiv.Perm (Fin m)) :
    evalList Cs σ =
      (Cs.map (fun C => C.coeff * cubeVec (F := F) C.edges C.base σ)).sum := by
  induction Cs with
  | nil =>
      rw [evalList_nil]
      rfl
  | cons C Cs ih =>
      rw [evalList_cons, List.map_cons, List.sum_cons, ← ih]
      change (C.coeff • cubeVec (F := F) C.edges C.base) σ + evalList Cs σ = _
      rw [Pi.smul_apply, smul_eq_mul]

/-- The expansion induced on a residual by fixed source and target expansions. -/
lemma evalList_residual {m t : ℕ} (Cs Ds : List (CubeTerm F m t)) (lam : F) :
    evalList (Ds ++ Cs.map (scale (-lam))) =
      residual (evalList Cs) (evalList Ds) lam := by
  rw [evalList_append, evalList_map_scale]
  change evalList Ds + (-lam) • evalList Cs =
    evalList Ds - lam • evalList Cs
  rw [neg_smul, sub_eq_add_neg]

/-- Fixed source and target expansions give a coherent residual expansion. -/
lemma exists_residual_evalList {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    (Cs Ds : List (CubeTerm F m t))
    (hα : α = evalList Cs) (hβ : β = evalList Ds) (lam : F) :
    residual α β lam = evalList (Ds ++ Cs.map (scale (-lam))) := by
  calc
    residual α β lam = residual (evalList Cs) (evalList Ds) lam := by
      rw [← hα, ← hβ]
    _ = evalList (Ds ++ Cs.map (scale (-lam))) :=
      (evalList_residual Cs Ds lam).symm

/-- **Two-word coherent signed-cube certificate.** In the split-two mixed
configuration, one source expansion and one target expansion apply at both
`σ` and `τ`. Their pointwise signed sums have scalar `lamT` at the isolated
word and `lamA` at the `A`-good word. The residual has the induced expansion,
so its signed sum is `(lamT - lamA)` times the source sum at `σ` and vanishes
at `τ`. This retains actual cube terms across words, but does not identify a
pair of cancelling terms and does not rule out the configuration. -/
theorem exists_twoWord_signed_cube_equations_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (σ τ : Equiv.Perm (Fin 10)),
      α = evalList Cs ∧ β = evalList Ds ∧
      residual α β lamA = evalList (Ds ++ Cs.map (scale (-lamA))) ∧
      Isolates T σ ∧ Isolates Tᶜ σ ∧ σ ≠ τ ∧
      α σ ≠ 0 ∧ residual α β lamA σ ≠ 0 ∧
      α τ ≠ 0 ∧ residual α β lamA τ = 0 ∧
      (Cs.map (fun C => C.coeff *
        cubeVec (F := F) C.edges C.base σ)).sum ≠ 0 ∧
      (Ds.map (fun D => D.coeff *
        cubeVec (F := F) D.edges D.base σ)).sum = lamT *
          (Cs.map (fun C => C.coeff *
            cubeVec (F := F) C.edges C.base σ)).sum ∧
      ((Ds ++ Cs.map (scale (-lamA))).map (fun E => E.coeff *
        cubeVec (F := F) E.edges E.base σ)).sum = (lamT - lamA) *
          (Cs.map (fun C => C.coeff *
            cubeVec (F := F) C.edges C.base σ)).sum ∧
      (Cs.map (fun C => C.coeff *
        cubeVec (F := F) C.edges C.base τ)).sum ≠ 0 ∧
      (Ds.map (fun D => D.coeff *
        cubeVec (F := F) D.edges D.base τ)).sum = lamA *
          (Cs.map (fun C => C.coeff *
            cubeVec (F := F) C.edges C.base τ)).sum ∧
      ((Ds ++ Cs.map (scale (-lamA))).map (fun E => E.coeff *
        cubeVec (F := F) E.edges E.base τ)).sum = 0 := by
  obtain ⟨_Cs₀, _Ds₀, σ, _hα₀, _hres₀, _hresMin, hTisol, hTCisol,
    hασ, hresσ, _hinter, _hbound, _hodd, _hend, _hcross, _hCwit, _hDwit⟩ :=
    exists_sameWord_source_residual_four_cancellation_of_scalar_ne
      hP hK hAmin hTmin hAcard hTcard hA hT hne
  obtain ⟨τ, hατ, hresτ⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_residual_eq_zero_of_minimalDetected_card_four
      hP hAcard hAmin hA
  have hστ : σ ≠ τ := by
    intro heq
    subst τ
    exact hresσ hresτ
  obtain ⟨_, _, hβσ⟩ := source_ne_zero_of_residual_isolates
    hT hTisol hresσ
  have hβτ : β τ = lamA * α τ := by
    have hz := hresτ
    change β τ - lamA * α τ = 0 at hz
    exact sub_eq_zero.mp hz
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  obtain ⟨Cs, hCs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hK)
  obtain ⟨Ds, hDs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hKβ)
  have hresExp : residual α β lamA =
      evalList (Ds ++ Cs.map (scale (-lamA))) :=
    exists_residual_evalList Cs Ds hCs hDs lamA
  have hCsσ : (Cs.map (fun C => C.coeff *
      cubeVec (F := F) C.edges C.base σ)).sum = α σ := by
    rw [← evalList_apply, ← hCs]
  have hDsσ : (Ds.map (fun D => D.coeff *
      cubeVec (F := F) D.edges D.base σ)).sum = β σ := by
    rw [← evalList_apply, ← hDs]
  have hCsτ : (Cs.map (fun C => C.coeff *
      cubeVec (F := F) C.edges C.base τ)).sum = α τ := by
    rw [← evalList_apply, ← hCs]
  have hDsτ : (Ds.map (fun D => D.coeff *
      cubeVec (F := F) D.edges D.base τ)).sum = β τ := by
    rw [← evalList_apply, ← hDs]
  have hresSignedσ : residual α β lamA σ = (lamT - lamA) * α σ := by
    change β σ - lamA * α σ = (lamT - lamA) * α σ
    rw [hβσ]
    ring
  have hRσ : ((Ds ++ Cs.map (scale (-lamA))).map (fun E => E.coeff *
      cubeVec (F := F) E.edges E.base σ)).sum = (lamT - lamA) *
        (Cs.map (fun C => C.coeff *
          cubeVec (F := F) C.edges C.base σ)).sum := by
    rw [← evalList_apply, ← hresExp, hCsσ]
    exact hresSignedσ
  have hRτ : ((Ds ++ Cs.map (scale (-lamA))).map (fun E => E.coeff *
      cubeVec (F := F) E.edges E.base τ)).sum = 0 := by
    rw [← evalList_apply, ← hresExp]
    exact hresτ
  refine ⟨Cs, Ds, σ, τ, hCs, hDs, hresExp, hTisol, hTCisol, hστ,
    hασ, hresσ, hατ, hresτ, ?_, ?_, hRσ, ?_, ?_, hRτ⟩
  · rw [hCsσ]
    exact hασ
  · rw [hDsσ, hCsσ]
    exact hβσ
  · rw [hCsτ]
    exact hατ
  · rw [hDsτ, hCsτ]
    exact hβτ

end Zpd.PaperM2.CubeTermCoherence
