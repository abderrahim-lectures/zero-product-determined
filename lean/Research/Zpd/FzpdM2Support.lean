import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2Char2
import Research.Zpd.FzpdM2SwarmSymmetry

/-!
# Easy supporting lemmas for `zpd-fzpd-m2.tex`

This module proves three supporting lemmas from the paper in the exact
statement-ledger formulation:

* `lem:symmetry` (corrected statement `Statement_symmetry_fixed`) from the
  general symmetry lemmas of `FzpdM2SwarmSymmetry`;
* `lem:deg4-scalar` (`Statement_deg4_scalar`): placing `a` in one slot and
  `I` in the others evaluates every word to `a`, so the value is `S • a`;
* `lem:deg4-trace-equiv` (`Statement_deg4_trace_equiv`) from the concrete
  degree-four evaluation lemmas of `FzpdM2Char2`.

All proofs use only the existing definitions and explicit rewrite lemmas.
-/

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-! ## `lem:symmetry` (corrected left relabelling action) -/

/-- `scalarCoeff c f` agrees with the pointwise scalar multiple `c • f`. -/
lemma scalarCoeff_eq_smul {m : ℕ} (c : F) (f : Equiv.Perm (Fin m) → F) :
    Zpd.FZPDM2.M8.scalarCoeff c f = c • f := by
  funext σ
  simp only [Zpd.FZPDM2.M8.scalarCoeff_apply, Pi.smul_apply, smul_eq_mul]

/-- `permCoeffGen π f` is the coefficient vector `σ ↦ f (π⁻¹ * σ)` of the
corrected variable relabelling action. -/
lemma permCoeffGen_eq_relabel {m : ℕ} (π : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin m) → F) :
    Zpd.FZPDM2.M8.permCoeffGen π f = fun σ => f (π⁻¹ * σ) := rfl

/-- `revCoeffGen f` is the coefficient vector `σ ↦ f (σ * Fin.revPerm)` of
word reversal. -/
lemma revCoeffGen_eq_rev {m : ℕ} (f : Equiv.Perm (Fin m) → F) :
    Zpd.FZPDM2.M8.revCoeffGen f =
      fun σ => f (σ * (Fin.revPerm : Equiv.Perm (Fin m))) := rfl

/-- Lemma `lem:symmetry` in the corrected left-relabelling formulation:
`f`-zpd is invariant under nonzero scaling, left variable relabelling,
word reversal and addition of a polynomial identity of `M₂(F)`. -/
theorem paper_lem_symmetry : Statement_symmetry_fixed := by
  intro F _ m f
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [← scalarCoeff_eq_smul c f]
    exact Zpd.FZPDM2.M8.isFZPDGen_scalarCoeff_iff c hc f
  · intro π
    rw [← permCoeffGen_eq_relabel π f]
    exact Zpd.FZPDM2.M8.isFZPDGen_permCoeffGen_iff π f
  · rw [← revCoeffGen_eq_rev f]
    exact Zpd.FZPDM2.M8.isFZPDGen_revCoeffGen_iff f
  · intro h hh
    exact Zpd.FZPDM2.M8.isFZPDGen_add_identity_iff f h hh

/-! ## `lem:deg4-scalar` -/

/-- For `m ≥ 1`, replacing one slot of the all-identity tuple by `a` makes
every word evaluate to `a` (the other factors are `1`). -/
lemma wordMap_update_one {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (a : M2 F) :
    wordMap (F := F) σ (Function.update (fun _ : Fin m => (1 : M2 F)) i a) = a := by
  rw [wordMap_apply]
  have hfun : (fun k : Fin m =>
      Function.update (fun _ : Fin m => (1 : M2 F)) i a (σ k)) =
      Function.update (fun _ : Fin m => (1 : M2 F)) (σ.symm i) a := by
    funext k
    by_cases hk : k = σ.symm i
    · subst hk
      rw [Equiv.apply_symm_apply,
        Function.update_self i a (fun _ : Fin m => (1 : M2 F)),
        Function.update_self (σ.symm i) a (fun _ : Fin m => (1 : M2 F))]
    · have hne : σ k ≠ i := by
        intro h
        apply hk
        calc
          k = σ.symm (σ k) := (Equiv.symm_apply_apply σ k).symm
          _ = σ.symm i := by rw [h]
      rw [Function.update_of_ne hne a (fun _ : Fin m => (1 : M2 F)),
        Function.update_of_ne hk a (fun _ : Fin m => (1 : M2 F))]
  rw [hfun]
  exact Zpd.FZPDM2.prod_ofFn_update_one (σ.symm i) a

/-- Lemma `lem:deg4-scalar`: if `a` is placed in one slot and `I` in all
other slots of a form `f` of degree `3` or `4` with coefficient sum `S`, the
value is `S • a`. -/
theorem paper_lem_deg4_scalar : Statement_deg4_scalar := by
  intro F _ m hm f i a
  rw [evalMap_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      f σ • (List.ofFn fun k : Fin m =>
        Function.update (fun _ : Fin m => (1 : M2 F)) i a (σ k)).prod =
      f σ • a := by
    intro σ
    have hw : (List.ofFn fun k : Fin m =>
        Function.update (fun _ : Fin m => (1 : M2 F)) i a (σ k)).prod = a := by
      rw [← wordMap_apply]
      exact wordMap_update_one σ i a
    rw [hw]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [sumGen, Finset.sum_smul]

/-! ## `lem:deg4-trace-equiv` -/

/-- The nested if-then-else tuple of `doubleContraction4` equals the
`doubleAt4` tuple of `FzpdM2Char2` at equal arguments. -/
lemma ite_two_eq_doubleAt4_apply {i j : Fin 4} (x : M2 F) (k : Fin 4) :
    (if k = i then x else if k = j then x else (1 : M2 F)) =
      Zpd.FZPDM2.doubleAt4 i j x k := by
  unfold Zpd.FZPDM2.doubleAt4
  by_cases hki : k = i
  · rw [ite_eq_left hki, ite_eq_left (Or.inl hki)]
  · by_cases hkj : k = j
    · rw [ite_eq_right hki, ite_eq_left hkj, ite_eq_left (Or.inr hkj)]
    · rw [ite_eq_right hki, ite_eq_right hkj, ite_eq_right (fun h => h.elim hki hkj)]

/-- `doubleContraction4 α i j x x` is the `doubleAt4 i j x` evaluation of
`evalP4`. -/
lemma doubleContraction4_eq_evalP4_doubleAt4 (α : P4c F) {i j : Fin 4}
    (_hij : i ≠ j) (x : M2 F) :
    doubleContraction4 α i j x x =
      Zpd.M2Deg4.evalP4 α (Zpd.FZPDM2.doubleAt4 i j x) := by
  unfold doubleContraction4
  rw [Zpd.M2Deg4.evalP4]
  congr 1
  funext k
  exact ite_two_eq_doubleAt4_apply x k

/-- The vector `![1,1,1,1]` is the constant-one tuple. -/
lemma vec_one_four : (![ (1 : M2 F), (1 : M2 F), (1 : M2 F), (1 : M2 F)] :
    Fin 4 → M2 F) = fun _ : Fin 4 => (1 : M2 F) := by
  funext k
  fin_cases k <;> rfl

/-- Lemma `lem:deg4-trace-equiv`: for a quartic form, vanishing at
`(I, I, I, I)`, vanishing of the coefficient sum, and vanishing of every
double contraction on the diagonal `B_ij(x,x)` are equivalent. -/
theorem paper_lem_deg4_trace_equiv : Statement_deg4_trace_equiv := by
  intro F _ α
  have hmain := Zpd.FZPDM2.evalP4_trace_equiv α
  have hval : eval4At α (I2 F) (I2 F) (I2 F) (I2 F) =
      Zpd.M2Deg4.evalP4 α (fun _ : Fin 4 => (1 : M2 F)) := by
    unfold eval4At eval4 I2
    rw [vec_one_four]
  constructor
  · constructor
    · intro h
      rw [hval] at h
      exact hmain.1.mp h
    · intro h
      rw [hval]
      exact hmain.1.mpr h
  · constructor
    · intro h i j hij x
      have hdiag : Zpd.M2Deg4.evalP4 α (Zpd.FZPDM2.doubleAt4 i j x) = 0 :=
        (hmain.2.mp h) i j hij x
      rw [doubleContraction4_eq_evalP4_doubleAt4 α hij x]
      exact hdiag
    · intro h
      apply hmain.2.mpr
      intro i j hij x
      have hdiag := h i j hij x
      rw [doubleContraction4_eq_evalP4_doubleAt4 α hij x] at hdiag
      exact hdiag

/-- Corollary `cor:deg4-rf4` in the general coefficient-sum formulation of the
statement ledger: for degree `3` or `4`, a nonzero coefficient sum forces
`r_f = 4`. -/
theorem paper_lem_deg4_rf4 : Statement_deg4_rf4 := by
  intro F _ m hm f hS
  have htop : Submodule.span F (Set.range (evalMap f)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have hscalar : ∀ i : Fin m,
        evalMap f (Function.update (fun _ : Fin m => (1 : M2 F)) i
          ((sumGen f)⁻¹ • a)) = a := by
      intro i
      rw [paper_lem_deg4_scalar (F := F) (m := m) hm f i ((sumGen f)⁻¹ • a),
        smul_smul, mul_inv_cancel₀ hS, one_smul]
    have hmem : a ∈ Set.range (evalMap f) := by
      rcases hm with rfl | rfl
      · exact ⟨Function.update (fun _ : Fin 3 => (1 : M2 F)) 0
          ((sumGen f)⁻¹ • a), hscalar 0⟩
      · exact ⟨Function.update (fun _ : Fin 4 => (1 : M2 F)) 0
          ((sumGen f)⁻¹ • a), hscalar 0⟩
    exact Submodule.subset_span hmem
  rw [rf, htop, finrank_top, finrank_M2]


/-! ## Degree-four coefficient bridge and `lem:v0-criterion` (from swarm m10) -/

variable {F : Type*} [Field F]

/-! ## Explicit inverse of the lexicographic enumeration `w4` -/

/-- Decoder for the 24-element lexicographic enumeration `w4`: it sends a
function `Fin 4 → Fin 4` to the index of the matching permutation when one
exists, and is defined arbitrarily otherwise.  The only property we need is
`w4decode (w4 j) = j`. -/
def w4decode (f : Fin 4 → Fin 4) : Fin 24 :=
  if f 0 = 0 then
    if f 1 = 1 then (if f 2 = 2 then 0 else 1)
    else if f 1 = 2 then (if f 2 = 1 then 2 else 3)
    else (if f 2 = 1 then 4 else 5)
  else if f 0 = 1 then
    if f 1 = 0 then (if f 2 = 2 then 6 else 7)
    else if f 1 = 2 then (if f 2 = 0 then 8 else 9)
    else (if f 2 = 0 then 10 else 11)
  else if f 0 = 2 then
    if f 1 = 0 then (if f 2 = 1 then 12 else 13)
    else if f 1 = 1 then (if f 2 = 0 then 14 else 15)
    else (if f 2 = 0 then 16 else 17)
  else
    if f 1 = 0 then (if f 2 = 1 then 18 else 19)
    else if f 1 = 1 then (if f 2 = 0 then 20 else 21)
    else (if f 2 = 0 then 22 else 23)

/-- The decoder recovers the index of every entry of `w4` (checked by the 24
explicit cases of `fin_cases`). -/
lemma w4decode_w4 (j : Fin 24) :
    w4decode (Zpd.M2Deg4.w4 j) = j := by
  fin_cases j <;> rfl

/-- The lexicographic enumeration `w4 : Fin 24 → (Fin 4 → Fin 4)` is injective:
two entries of the list cannot coincide. -/
lemma w4_injective : Function.Injective Zpd.M2Deg4.w4 := by
  intro j k h
  have h' := congrArg w4decode h
  rw [w4decode_w4 j, w4decode_w4 k] at h'
  exact h'

/-- The permutation-valued map `j ↦ w4perm j` is bijective from `Fin 24` to
`Equiv.Perm (Fin 4)` (injectivity from `w4_injective`, and both types have 24
elements). -/
lemma w4perm_bijective :
    Function.Bijective (fun j : Fin 24 => Zpd.FZPDM2.w4perm j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro j k h
    apply w4_injective
    exact congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4)) h
  · rw [Fintype.card_perm, Fintype.card_fin]
    norm_num

/-- The bijection `Fin 24 ≃ Equiv.Perm (Fin 4)` induced by `w4`, used to
reindex the permutation sum in `evalMap`. -/
noncomputable def w4Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun j : Fin 24 => Zpd.FZPDM2.w4perm j) w4perm_bijective

@[simp] lemma w4Equiv_apply (j : Fin 24) :
    w4Equiv j = Zpd.FZPDM2.w4perm j := rfl

/-- `w4idx` returns `j` on the entry `w4 j`. -/
lemma w4idx_w4 (j : Fin 24) :
    w4idx (Zpd.M2Deg4.w4 j) = j := by
  unfold w4idx
  have hex : ∃ l : Fin 24, Zpd.M2Deg4.w4 l = Zpd.M2Deg4.w4 j := ⟨j, rfl⟩
  rw [dite_eq_left hex]
  exact w4_injective (Classical.choose_spec hex)

/-- `w4idx` returns `j` on `(w4perm j : Fin 4 → Fin 4)`. -/
lemma w4idx_w4perm (j : Fin 24) :
    w4idx (Zpd.FZPDM2.w4perm j : Fin 4 → Fin 4) = j := by
  change w4idx (Zpd.M2Deg4.w4 j) = j
  exact w4idx_w4 j

/-! ## Evaluation of the paper coefficient vector -/

/-- Pointwise evaluation of `coeffP4 α`: it agrees with the lexicographic
evaluation `evalP4 α`. -/
lemma evalMap_coeffP4_apply (α : P4c F) (x : Fin 4 → M2 F) :
    evalMap (coeffP4 α) x = Zpd.M2Deg4.evalP4 (F := F) α x := by
  rw [evalMap_apply, Zpd.M2Deg4.evalP4]
  -- Expand `coeffP4` and rewrite `word4` as a list product, so both sides are
  -- sums of the same summand indexed by `Equiv.Perm (Fin 4)` and `Fin 24`.
  simp only [coeffP4, Zpd.FZPDM2.word4_eq_list_prod]
  -- Reindex the permutation sum by the bijection `w4Equiv`.
  rw [← Equiv.sum_comp w4Equiv
    (fun σ : Equiv.Perm (Fin 4) =>
      α (w4idx (σ : Fin 4 → Fin 4)) •
        (List.ofFn fun i : Fin 4 => x (σ i)).prod)]
  apply Finset.sum_congr rfl
  intro j _
  -- At `σ = w4Equiv j`, `w4idx` returns `j`, and the list product is `word4 j x`.
  have hidx : w4idx ((w4Equiv j : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) = j := by
    rw [w4Equiv_apply]
    exact w4idx_w4perm j
  rw [hidx]
  have hfun : (fun i : Fin 4 =>
      x ((w4Equiv j : Equiv.Perm (Fin 4)) i)) =
      (fun i : Fin 4 => x (Zpd.M2Deg4.w4 j i)) := by
    funext i
    rw [w4Equiv_apply, Zpd.FZPDM2.w4perm_apply]
  rw [hfun]

/-- `coeffP4 α` evaluates, as a multilinear map, to the multilinear map
`toML4 α` whose value at `x` is `evalP4 α x`. -/
lemma evalMap_coeffP4 (α : P4c F) :
    evalMap (coeffP4 α) = Zpd.FZPDM2.toML4 (F := F) α := by
  apply MultilinearMap.ext
  intro x
  rw [Zpd.FZPDM2.toML4_apply]
  exact evalMap_coeffP4_apply α x

/-- `IsFZPD4 α` agrees with the general `IsFZPDGen` rank-criterion predicate
for the permutation-coefficient function `coeffP4 α`. -/
lemma isFZPD4_iff_isFZPDGen_coeffP4 (α : P4c F) :
    IsFZPD4 α ↔ IsFZPDGen (coeffP4 α) := by
  unfold IsFZPD4 IsFZPDGen Zpd.IsFZPD
  rw [evalMap_coeffP4 α]
  simp only [Zpd.FZPDM2.toML4_apply]

/-! ## The `V₀` criterion -/

/-- Lemma `lem:v0-criterion`: for a quartic form in the scalar-blind subspace
`V_0`, being `f`-zpd is equivalent to the dimension formula
`dim E_f = 175 + (81 - r_f)`. -/
theorem statement_v0_criterion_proof : Statement_v0_criterion := by
  intro F _field α _hα
  -- Convert `IsFZPD4` to the general `IsFZPDGen` predicate.
  rw [isFZPD4_iff_isFZPDGen_coeffP4 α]
  -- Apply the rank criterion in dimension form.
  rw [isFZPDGen_iff_finrank_Ef (coeffP4 α)]
  -- The right-hand side `4^4 - r_f` equals `175 + (81 - r_f)` because `r_f ≤ 4`.
  have hrf_le_four : rf (coeffP4 α) ≤ 4 := by
    rw [rf]
    calc finrank F (Submodule.span F (Set.range (evalMap (coeffP4 α))))
        ≤ finrank F (⊤ : Submodule F (M2 F)) := Submodule.finrank_mono le_top
      _ = 4 := by rw [finrank_top, finrank_M2]
  have hrf_le : rf (coeffP4 α) ≤ 81 := le_trans hrf_le_four (by norm_num)
  have hsub : (4 : ℕ) ^ 4 - rf (coeffP4 α) =
      175 + (81 - rf (coeffP4 α)) := by
    rw [show (4 : ℕ) ^ 4 = 175 + 81 by norm_num]
    exact Nat.add_sub_assoc hrf_le 175
  rw [hsub]


end Zpd.FzpdM2
