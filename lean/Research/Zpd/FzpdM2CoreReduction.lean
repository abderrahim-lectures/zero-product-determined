import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Support

/-!
# `thm:core-reduction` (`Statement_core_reduction`)

We prove the paper's core reduction from the slice agreement lemma
(`Statement_slice_agreement`): for a quartic form with nonzero coefficient sum
`S`, `f` is `f`-zpd on `M₂(F)` if and only if the projected zero tensors span
`(M₂(F)/FI)^{⊗4}`.  The proof follows the paper's argument and only uses the
proved `lem:deg4-scalar` and the rank criterion from the statement ledger.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-- `sumGen (coeffP4 α)` is the coefficient sum `sum4 α` of the ledger. -/
lemma sumGen_coeffP4 (α : P4c F) : sumGen (coeffP4 α) = sum4 α := by
  rw [sumGen, sum4,
    ← Equiv.sum_comp w4Equiv (fun σ : Equiv.Perm (Fin 4) => coeffP4 α σ)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeffP4, w4Equiv_apply, w4idx_w4perm]

/-- Placing a matrix `a` in slot `k` and `I` in the other three slots
evaluates a quartic form with coefficient sum `S` to `S • a`. -/
lemma eval4_update_one (α : P4c F) (k : Fin 4) (a : M2 F) :
    eval4 α (Function.update (fun _ : Fin 4 => (1 : M2 F)) k a) =
      sum4 α • a := by
  have h := paper_lem_deg4_scalar (F := F) (m := 4) (Or.inr rfl)
    (coeffP4 α) k a
  rw [evalMap_coeffP4_apply, sumGen_coeffP4] at h
  exact h

/-- The identity matrix maps to zero in `M₂(F)/FI`. -/
lemma qmap_one_eq_zero : qmap F (1 : M2 F) = 0 := by
  rw [qmap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_singleton (1 : M2 F))

/-- The `j`-th slot among the three slots different from `i`. -/
noncomputable def slotOf (i : Fin 4) (j : Fin 3) : Fin 4 :=
  if j.val < i.val then
    ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
  else
    ⟨j.val + 1, by have := j.isLt; have := i.isLt; omega⟩

/-- If slot `i` of `x` is the identity, then `x` is `fillSlot4 i` applied to
the other three entries. -/
lemma fillSlot4_extract (i : Fin 4) (x : Fin 4 → M2 F) (hi : x i = 1) :
    fillSlot4 i (fun j : Fin 3 => x (slotOf i j)) = x := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp only [fillSlot4, slotOf, I2, Fin.reduceFinMk, Fin.reduceEq,
      reduceIte, ite_true, ite_false]
  all_goals first | rfl | exact hi.symm

/-- One-slot invariance of a multilinear form that vanishes on tuples with a
coordinate equal to the identity matrix. -/
lemma map_update_eq_of_sub_mem_span
    (ψ : WGen F 4)
    (hψ1 : ∀ (i : Fin 4) (x : Fin 4 → M2 F), x i = 1 → ψ x = 0)
    (m : Fin 4 → M2 F) (i : Fin 4) (y : M2 F) (c : F) :
    ψ (Function.update m i (y + c • (1 : M2 F))) =
      ψ (Function.update m i y) := by
  have hadd : Function.update m i (y + c • (1 : M2 F)) =
      Function.update (Function.update m i y) i (y + c • (1 : M2 F)) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  have hupd : Function.update (Function.update m i y) i y =
      Function.update m i y := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  have hzero : ψ (Function.update (Function.update m i y) i (1 : M2 F)) = 0 := by
    apply hψ1 i
    simp only [Function.update_self]
  rw [hadd, MultilinearMap.map_update_add, hupd,
    MultilinearMap.map_update_smul, hzero, smul_zero, add_zero]

/-- A multilinear form vanishing when a coordinate is `I` is unchanged when,
in every coordinate, a matrix is replaced by another matrix congruent modulo
`FI`. -/
lemma map_eq_of_sub_mem_span_one
    (ψ : WGen F 4)
    (hψ1 : ∀ (i : Fin 4) (x : Fin 4 → M2 F), x i = 1 → ψ x = 0)
    (a b : Fin 4 → M2 F)
    (h : ∀ i : Fin 4, a i - b i ∈ Submodule.span F {(1 : M2 F)}) :
    ψ a = ψ b := by
  have step : ∀ (m : Fin 4 → M2 F) (i : Fin 4),
      m i - b i ∈ Submodule.span F {(1 : M2 F)} →
      ψ m = ψ (Function.update m i (b i)) := by
    intro m i hmi
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmi
    have hmi' : m i = b i + c • (1 : M2 F) := by
      calc m i = (m i - b i) + b i := by rw [sub_add_cancel]
        _ = (c • (1 : M2 F)) + b i := by rw [hc]
        _ = b i + c • (1 : M2 F) := by rw [add_comm]
    have h1 := map_update_eq_of_sub_mem_span ψ hψ1 m i (b i) c
    rw [← hmi'] at h1
    simpa only [Function.update_eq_self] using h1
  let a1 : Fin 4 → M2 F := Function.update a 0 (b 0)
  let a2 : Fin 4 → M2 F := Function.update a1 1 (b 1)
  let a3 : Fin 4 → M2 F := Function.update a2 2 (b 2)
  let a4 : Fin 4 → M2 F := Function.update a3 3 (b 3)
  have s0 : ψ a = ψ a1 := step a 0 (by simpa only [a1] using h 0)
  have h1' : a1 1 - b 1 ∈ Submodule.span F {(1 : M2 F)} := by
    simpa only [a1, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] using h 1
  have s1 : ψ a1 = ψ a2 := step a1 1 h1'
  have h2' : a2 2 - b 2 ∈ Submodule.span F {(1 : M2 F)} := by
    have h21 : (2 : Fin 4) ≠ 0 := by decide
    have h22 : (2 : Fin 4) ≠ 1 := by decide
    simpa only [a2, a1, Function.update_of_ne h21, Function.update_of_ne h22] using h 2
  have s2 : ψ a2 = ψ a3 := step a2 2 h2'
  have h3' : a3 3 - b 3 ∈ Submodule.span F {(1 : M2 F)} := by
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    simpa only [a3, a2, a1, Function.update_of_ne h30,
      Function.update_of_ne h31, Function.update_of_ne h32] using h 3
  have s3 : ψ a3 = ψ a4 := step a3 3 h3'
  have h4 : a4 = b := by
    funext k
    fin_cases k <;> simp [a4, a3, a2, a1, Function.update]
  exact s0.trans (s1.trans (s2.trans (s3.trans (by rw [h4]))))

/-- `thm:core-reduction`, conditional on the slice agreement lemma. -/
theorem paper_thm_core_reduction.{u} (hsag : Statement_slice_agreement.{u}) :
    Statement_core_reduction.{u} := by
  intro F _ α hS
  constructor
  · intro hf ψ hψ0
    let φ : WGen F 4 := ψ.compLinearMap (fun _ : Fin 4 => qmap F)
    have hφ0 : ∀ x : Fin 4 → M2 F, eval4 α x = 0 → φ x = 0 := by
      intro x hx
      change ψ (fun i : Fin 4 => qmap F (x i)) = 0
      exact hψ0 x hx
    obtain ⟨τ, hτ⟩ := hf φ hφ0
    have hτzero : ∀ a : M2 F, τ a = 0 := by
      intro a
      let x : Fin 4 → M2 F :=
        Function.update (fun _ : Fin 4 => (1 : M2 F)) 0 a
      have hφx : φ x = 0 := by
        change ψ (fun i : Fin 4 => qmap F (x i)) = 0
        apply ψ.map_coord_zero 1
        show qmap F (x 1) = 0
        have hx1 : x 1 = (1 : M2 F) := by
          simp only [x, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
        rw [hx1]
        exact qmap_one_eq_zero
      have h := hτ x
      rw [hφx, eval4_update_one, map_smul] at h
      have h0 : sum4 α * τ a = 0 := by
        simpa only [smul_eq_mul] using h.symm
      rcases mul_eq_zero.mp h0 with hS0 | hta
      · exact absurd hS0 hS
      · exact hta
    have hτext : τ = 0 := LinearMap.ext fun a => hτzero a
    apply MultilinearMap.ext
    intro v
    rcases Function.Surjective.piMap
      (fun _ : Fin 4 =>
        Submodule.mkQ_surjective (p := Submodule.span F {(1 : M2 F)})) v with
      ⟨a, rfl⟩
    have hφa : φ a = 0 := by
      rw [hτ a, hτext]
      simp only [LinearMap.zero_apply]
    change ψ (fun i : Fin 4 => qmap F (a i)) = 0
    simpa only [φ, MultilinearMap.compLinearMap_apply] using hφa
  · intro hcore φ hφ
    obtain ⟨τ, hτ, -⟩ := hsag F α hS φ hφ
    obtain ⟨sec, hsec_comp⟩ := (qmap F).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr
        (Submodule.mkQ_surjective (p := Submodule.span F {(1 : M2 F)})))
    have hsec : ∀ v : Vquot F, qmap F (sec v) = v := by
      intro v
      have h := congrArg (fun L : Vquot F →ₗ[F] Vquot F => L v) hsec_comp
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
    let ψ : WGen F 4 := φ - τ.compMultilinearMap (Zpd.FZPDM2.toML4 (F := F) α)
    have hψ1 : ∀ (i : Fin 4) (x : Fin 4 → M2 F), x i = 1 → ψ x = 0 := by
      intro i x hxi
      have hfill : fillSlot4 i (fun j : Fin 3 => x (slotOf i j)) = x :=
        fillSlot4_extract i x hxi
      have hφfill := hτ i (fun j : Fin 3 => x (slotOf i j))
      simp only [ψ, MultilinearMap.sub_apply,
        LinearMap.compMultilinearMap_apply]
      rw [← hfill, hφfill, Zpd.FZPDM2.toML4_apply]
      change τ (singleContraction4 α i (fun j : Fin 3 => x (slotOf i j))) -
        τ (singleContraction4 α i (fun j : Fin 3 => x (slotOf i j))) = 0
      exact sub_self _
    have hψsub : ∀ a : Fin 4 → M2 F,
        ψ a = ψ (fun i : Fin 4 => sec (qmap F (a i))) := by
      intro a
      apply map_eq_of_sub_mem_span_one ψ hψ1
      intro i
      have hker : a i - sec (qmap F (a i)) ∈ LinearMap.ker (qmap F) := by
        rw [LinearMap.mem_ker, map_sub, hsec, sub_self]
      simpa only [qmap, Submodule.ker_mkQ] using hker
    let ψbar : MultilinearMap (RingHom.id F) (fun _ : Fin 4 => Vquot F) F :=
      ψ.compLinearMap (fun _ : Fin 4 => sec)
    have hψbar_zero : ∀ a : Fin 4 → M2 F, eval4 α a = 0 →
        ψbar (fun i : Fin 4 => qmap F (a i)) = 0 := by
      intro a ha
      have hψa : ψ a = 0 := by
        simp only [ψ, MultilinearMap.sub_apply,
          LinearMap.compMultilinearMap_apply, Zpd.FZPDM2.toML4_apply,
          hφ a ha, ha, map_zero, sub_zero]
      rw [show ψbar (fun i : Fin 4 => qmap F (a i)) =
          ψ (fun i : Fin 4 => sec (qmap F (a i))) by
        simp only [ψbar, MultilinearMap.compLinearMap_apply]]
      rw [← hψsub a]
      exact hψa
    have hψbar_eq : ψbar = 0 := hcore ψbar hψbar_zero
    have hψzero : ∀ a : Fin 4 → M2 F, ψ a = 0 := by
      intro a
      rw [hψsub a]
      have h := congrArg (fun χ : MultilinearMap (RingHom.id F)
        (fun _ : Fin 4 => Vquot F) F => χ (fun i : Fin 4 => qmap F (a i)))
        hψbar_eq
      simpa only [ψbar, MultilinearMap.compLinearMap_apply,
        MultilinearMap.zero_apply] using h
    refine ⟨τ, fun x => ?_⟩
    have hxψ : ψ x = 0 := hψzero x
    have hsub : φ x - τ (eval4 α x) = 0 := by
      simpa only [ψ, MultilinearMap.sub_apply,
        LinearMap.compMultilinearMap_apply, Zpd.FZPDM2.toML4_apply] using hxψ
    exact sub_eq_zero.mp hsub

end Zpd.FzpdM2
