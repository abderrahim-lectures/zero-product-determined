
import Research.Zpd.MultilinearNullstellensatzM2Deg4

open scoped BigOperators
open Matrix
open Zpd Zpd.M2Deg4
open Module

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Zpd.FZPDM2

variable {F : Type*} [Field F]

/-! ## Paper coefficient conventions and basic objects -/

lemma finrank_M2 : Module.finrank F (M2 F) = 4 := by
  rw [Module.finrank_matrix]
  norm_num

/-- Paper order of the six words of `P_3`: 123, 213, 132, 312, 231, 321. -/
def perm3 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => pv1 | 1 => pv6 | 2 => pv2 | 3 => pv3 | 4 => pv5 | 5 => pv4

lemma perm3_bijective : Function.Bijective perm3 := by decide

noncomputable def perm3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective perm3 perm3_bijective

@[simp] lemma perm3Equiv_apply (i : Fin 6) : perm3Equiv i = perm3 i := rfl

/-- Coefficient vector in the paper order. -/
def coeff3 (f : P3 F) : Fin 6 → F := fun i => f (perm3 i)

/-- Build a `P_3` form from a coefficient vector in the paper order. -/
noncomputable def mkP3 (α : Fin 6 → F) : P3 F := fun σ => α (perm3Equiv.symm σ)

@[simp] lemma coeff3_mkP3 (α : Fin 6 → F) : coeff3 (mkP3 α) = α := by
  funext i
  have h : perm3Equiv.symm (perm3 i) = i := by
    rw [← perm3Equiv_apply i, Equiv.symm_apply_apply]
  simp [coeff3, mkP3, h]

@[simp] lemma mkP3_coeff3 (f : P3 F) : mkP3 (coeff3 f) = f := by
  funext σ
  have h : perm3 (perm3Equiv.symm σ) = σ := by
    rw [← perm3Equiv_apply (perm3Equiv.symm σ), Equiv.apply_symm_apply]
  simp [coeff3, mkP3, h]

/-- The two cyclic coefficient sums. -/
def CPlus (f : P3 F) : F := f pv1 + f pv5 + f pv3
def CMinus (f : P3 F) : F := f pv2 + f pv6 + f pv4

lemma CPlus_eq_coeff (f : P3 F) :
    CPlus f = coeff3 f 0 + coeff3 f 4 + coeff3 f 3 := rfl
lemma CMinus_eq_coeff (f : P3 F) :
    CMinus f = coeff3 f 2 + coeff3 f 1 + coeff3 f 5 := rfl

/-- The coefficient sum of a ternary form. -/
def coeffSum3 (f : P3 F) : F := ∑ σ : Equiv.Perm (Fin 3), f σ

lemma coeffSum3_eq_sum_coeff (f : P3 F) :
    coeffSum3 f = ∑ i : Fin 6, coeff3 f i := by
  have h := Equiv.sum_comp perm3Equiv (fun σ => f σ)
  simp only [coeff3, perm3Equiv_apply] at h
  rw [coeffSum3]
  exact h.symm

lemma coeffSum3_eq_CPlus_add_CMinus (f : P3 F) :
    coeffSum3 f = CPlus f + CMinus f := by
  rw [coeffSum3_eq_sum_coeff, Fin.sum_univ_six]
  simp [CPlus, CMinus, coeff3, perm3]
  ring

/-- Evaluation over the paper ordering of the six words. -/
lemma evalP3_eq_sum6_paper (f : P3 F) (x : Fin 3 → M2 F) :
    evalP3 f x = ∑ i : Fin 6, coeff3 f i • wordEval F (perm3 i) x := by
  have h := Equiv.sum_comp perm3Equiv (fun σ => f σ • wordEval F σ x)
  simp only [perm3Equiv_apply] at h
  rw [evalP3]
  rw [← h]
  rfl

/-- The Lie plane parametrisation `α(a,b) = (a,b,a+b,b,a+b,a)`. -/
noncomputable def alphaLie (a b : F) : P3 F := mkP3 ![a, b, a + b, b, a + b, a]

def InLiePlane (f : P3 F) : Prop :=
  ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ f = alphaLie a b

/-- The trace-zero plane `T = {C_+ = C_- = 0}`. -/
def InTraceZeroPlane (f : P3 F) : Prop := CPlus f = 0 ∧ CMinus f = 0

noncomputable def alphaTZ (A B C D : F) : P3 F :=
  mkP3 ![A, B, C, D, -A - D, -B - C]

lemma alphaTZ_mem_traceZero (A B C D : F) :
    InTraceZeroPlane (alphaTZ (F := F) A B C D) := by
  constructor
  · rw [CPlus_eq_coeff, alphaTZ, coeff3_mkP3]
    simp; ring
  · rw [CMinus_eq_coeff, alphaTZ, coeff3_mkP3]
    simp; ring

/-- The characteristic-two family `α(t) = (1,t,1+t,t,1+t,1)`. -/
noncomputable def alphaT (t : F) : P3 F := mkP3 ![1, t, 1 + t, t, 1 + t, 1]

/-- Coefficient sum of a quartic form. -/
def coeffSum4 (f : P4 F) : F := ∑ j : Fin 24, f j

/-! ## Multilinear maps associated to `P_3` and `P_4` -/

noncomputable def wordML3 (σ : Equiv.Perm (Fin 3)) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) (M2 F) :=
  (MultilinearMap.mkPiAlgebraFin F 3 (M2 F)).domDomCongr σ

lemma wordML3_apply (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    wordML3 (F := F) σ x = wordEval F σ x := by
  simp [wordML3, MultilinearMap.domDomCongr, wordEval, List.ofFn_succ,
    List.prod_cons, mul_assoc]

noncomputable def toML3 (f : P3 F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) (M2 F) :=
  ∑ σ : Equiv.Perm (Fin 3), f σ • wordML3 (F := F) σ

@[simp] lemma toML3_apply (f : P3 F) (x : Fin 3 → M2 F) :
    toML3 f x = evalP3 f x := by
  simp [toML3, evalP3, wordML3_apply, MultilinearMap.sum_apply]

lemma w4_bijective (j : Fin 24) : Function.Bijective (w4 j) := by
  fin_cases j <;> decide

noncomputable def w4perm (j : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (w4 j) (w4_bijective j)

@[simp] lemma w4perm_apply (j : Fin 24) (i : Fin 4) : w4perm j i = w4 j i := rfl

@[simp] lemma w4_symm_apply (j : Fin 24) (i : Fin 4) : w4 j ((w4perm j).symm i) = i := by
  change w4perm j ((w4perm j).symm i) = i
  simp

noncomputable def wordML4 (j : Fin 24) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) (M2 F) :=
  (MultilinearMap.mkPiAlgebraFin F 4 (M2 F)).domDomCongr (w4perm j)

lemma wordML4_apply (j : Fin 24) (x : Fin 4 → M2 F) :
    wordML4 (F := F) j x = word4 j x := by
  simp [wordML4, MultilinearMap.domDomCongr, word4, List.ofFn_succ,
    List.prod_cons, mul_assoc]

noncomputable def toML4 (f : P4 F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 4 => M2 F) (M2 F) :=
  ∑ j : Fin 24, f j • wordML4 (F := F) j

@[simp] lemma toML4_apply (f : P4 F) (x : Fin 4 → M2 F) :
    toML4 f x = evalP4 f x := by
  simp [toML4, evalP4, wordML4_apply, MultilinearMap.sum_apply]

/-! ## The rank criterion -/

noncomputable def composeRight {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    (M2 F →ₗ[F] F) →ₗ[F] MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F where
  toFun τ := τ.compMultilinearMap f
  map_add' τ₁ τ₂ := by
    apply MultilinearMap.ext
    intro x
    simp
  map_smul' c τ := by
    apply MultilinearMap.ext
    intro x
    simp

noncomputable def Uf {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    Submodule F (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) :=
  LinearMap.range (composeRight f)

def ZFunc {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    Submodule F (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) where
  carrier := {φ | ∀ a : Fin m → M2 F, f a = 0 → φ a = 0}
  add_mem' := by
    intro φ ψ hφ hψ a ha
    simp [hφ a ha, hψ a ha]
  zero_mem' := by
    intro a ha
    simp
  smul_mem' := by
    intro c φ hφ a ha
    simp [hφ a ha]

noncomputable def rangeSpan {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    Submodule F (M2 F) :=
  Submodule.span F (Set.range f)

noncomputable def rf {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) : ℕ :=
  finrank F (rangeSpan f)

lemma mem_Uf_iff {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F))
    (φ : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) :
    φ ∈ Uf f ↔ ∃ τ : M2 F →ₗ[F] F, φ = τ.compMultilinearMap f := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, hτ.symm⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ, rfl⟩

lemma Uf_le_ZFunc {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    Uf f ≤ ZFunc f := by
  intro φ hφ a ha
  rcases (mem_Uf_iff f φ).mp hφ with ⟨τ, rfl⟩
  simp [ha]

lemma isFZPD_iff_ZFunc_eq_Uf {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    IsFZPD m f ↔ ZFunc f = Uf f := by
  constructor
  · intro h
    apply le_antisymm
    · intro φ hφ
      obtain ⟨τ, hτ⟩ := h φ (fun a ha => hφ a ha)
      refine (mem_Uf_iff f φ).mpr ⟨τ, ?_⟩
      apply MultilinearMap.ext
      intro x
      exact hτ x
    · exact Uf_le_ZFunc f
  · intro h φ hφ
    have hmem : φ ∈ ZFunc f := hφ
    rw [h] at hmem
    rcases (mem_Uf_iff f φ).mp hmem with ⟨τ, rfl⟩
    exact ⟨τ, fun a => rfl⟩

lemma composeRight_ker_eq_dualAnnihilator {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    LinearMap.ker (composeRight f) = (rangeSpan f).dualAnnihilator := by
  ext τ
  constructor
  · intro hτ
    rw [LinearMap.mem_ker] at hτ
    change τ.compMultilinearMap f = 0 at hτ
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, rfl⟩
      have h : (τ.compMultilinearMap f) a = (0 : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) a :=
        congrArg (fun ψ : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F => ψ a) hτ
      simpa using h
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx, ihy]
    | smul c x hx ih => simp [ih]
  · intro hτ
    rw [LinearMap.mem_ker]
    change τ.compMultilinearMap f = 0
    apply MultilinearMap.ext
    intro a
    have hmem : f a ∈ rangeSpan f := Submodule.subset_span ⟨a, rfl⟩
    have h : τ (f a) = 0 := (Submodule.mem_dualAnnihilator τ).mp hτ (f a) hmem
    simpa [LinearMap.compMultilinearMap_apply] using h

lemma finrank_Uf_eq_rf {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    finrank F (Uf f) = rf f := by
  have hker := composeRight_ker_eq_dualAnnihilator f
  have hsum1 := LinearMap.finrank_range_add_finrank_ker (composeRight f)
  rw [hker] at hsum1
  have hsum1' : finrank F (Uf f) + finrank F (rangeSpan f).dualAnnihilator =
      finrank F (M2 F) := by
    have h := hsum1
    rw [Module.finrank_linearMap_self] at h
    change finrank F (LinearMap.range (composeRight f)) +
      finrank F (rangeSpan f).dualAnnihilator = finrank F (M2 F)
    exact h
  have hsum2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (rangeSpan f)
  rw [rf]
  omega

lemma isFZPD_iff_finrank_ZFunc_eq_rf {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    IsFZPD m f ↔ finrank F (ZFunc f) = rf f := by
  rw [← finrank_Uf_eq_rf f, isFZPD_iff_ZFunc_eq_Uf]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq (Uf_le_ZFunc f) h.symm).symm

/-! ### Dimension of the space of multilinear functionals and `E_f` -/

noncomputable def mlZeroEquiv :
    MultilinearMap (RingHom.id F) (fun _ : Fin 0 => M2 F) F ≃ₗ[F] F where
  toFun f := f (fun i => Fin.elim0 i)
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun c := MultilinearMap.mk' (fun _ => c)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  left_inv f := by
    apply MultilinearMap.ext
    intro m
    have hm : m = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rw [hm]
    rfl
  right_inv c := rfl

lemma finrank_mlZero :
    finrank F (MultilinearMap (RingHom.id F) (fun _ : Fin 0 => M2 F) F) = 1 := by
  rw [LinearEquiv.finrank_eq mlZeroEquiv]
  simp

lemma finrank_multilinearMap_M2 (m : ℕ) :
    finrank F (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) = 4 ^ m := by
  induction m with
  | zero => simpa using finrank_mlZero (F := F)
  | succ n ih =>
    have e := multilinearCurryLeftEquiv (RingHom.id F)
      (fun _ : Fin n.succ => M2 F) F
    rw [LinearEquiv.finrank_eq e]
    have hlin : finrank F (M2 F →ₗ[F]
        MultilinearMap (RingHom.id F) (fun _ : Fin n => M2 F) F) =
        finrank F (M2 F) *
          finrank F (MultilinearMap (RingHom.id F) (fun _ : Fin n => M2 F) F) := by
      rw [Module.finrank_linearMap]
    rw [hlin, finrank_M2, ih, pow_succ']

/-- Evaluation functional at a tuple, as an element of the dual of the space of
multilinear functionals. -/
noncomputable def evalAt {m : ℕ} (a : Fin m → M2 F) :
    Module.Dual F (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F) where
  toFun φ := φ a
  map_add' φ ψ := by simp
  map_smul' c φ := by simp

/-- The zero-tensor span `E_f`, modelled in the double dual. -/
noncomputable def Ef {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    Submodule F (Module.Dual F (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F)) :=
  Submodule.span F {ψ | ∃ a : Fin m → M2 F, f a = 0 ∧ ψ = evalAt a}

lemma mem_Ef_of_zero {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F))
    {a : Fin m → M2 F} (ha : f a = 0) : evalAt a ∈ Ef f :=
  Submodule.subset_span ⟨a, ha, rfl⟩

lemma dualCoannihilator_Ef_eq_ZFunc {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    (Ef f).dualCoannihilator = ZFunc f := by
  ext φ
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h a ha
    have hmem : evalAt a ∈ Ef f := mem_Ef_of_zero f ha
    have h' := h (evalAt a) hmem
    simpa [evalAt] using h'
  · intro h ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      rcases hψ with ⟨a, ha, rfl⟩
      simpa [evalAt] using h a ha
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx, ihy]
    | smul c x hx ih => simp [ih]

lemma finrank_Ef_add_ZFunc {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    finrank F (Ef f) + finrank F (ZFunc f) = 4 ^ m := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Ef f)
  rw [dualCoannihilator_Ef_eq_ZFunc f, finrank_multilinearMap_M2] at h
  exact h

lemma isFZPD_iff_finrank_Ef_eq {m : ℕ}
    (f : MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)) :
    IsFZPD m f ↔ finrank F (Ef f) = 4 ^ m - rf f := by
  rw [isFZPD_iff_finrank_ZFunc_eq_rf]
  have hsum := finrank_Ef_add_ZFunc f
  have hrf : rf f = finrank F (Uf f) := (finrank_Uf_eq_rf f).symm
  have hc : finrank F (Uf f) ≤ 4 ^ m := by
    have hmono : finrank F (Uf f) ≤ finrank F (⊤ : Submodule F
        (MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F)) :=
      Submodule.finrank_mono le_top
    rw [finrank_top] at hmono
    rwa [finrank_multilinearMap_M2] at hmono
  rw [hrf]
  omega

/-! ## Easy degree-3 and degree-4 trace lemmas -/

def singleAt3 (i : Fin 3) (a : M2 F) : Fin 3 → M2 F :=
  fun k => if k = i then a else 1

def singleAt4 (i : Fin 4) (a : M2 F) : Fin 4 → M2 F :=
  fun k => if k = i then a else 1

def doubleAt4 (i j : Fin 4) (x : M2 F) : Fin 4 → M2 F :=
  fun k => if k = i ∨ k = j then x else 1

lemma evalP3_single_slot (f : P3 F) (i : Fin 3) (a : M2 F) :
    evalP3 f (singleAt3 i a) = coeffSum3 f • a := by
  rw [evalP3_eq_sum6_paper, coeffSum3_eq_sum_coeff, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hw : wordEval F (perm3 k) (singleAt3 i a) = a := by
    fin_cases k <;> fin_cases i <;>
      simp [wordEval, singleAt3, perm3, pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2,
        pv3_0, pv3_1, pv3_2, pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2,
        pv6_0, pv6_1, pv6_2, one_mul, mul_one]
  rw [hw]

lemma word4_eq_list_prod (j : Fin 24) (x : Fin 4 → M2 F) :
    word4 j x = (List.ofFn fun i : Fin 4 => x (w4 j i)).prod := by
  simp [word4, List.ofFn_succ, List.prod_cons, mul_assoc]

lemma prod_ofFn_update_one {n : ℕ} (p : Fin n) (a : M2 F) :
    (List.ofFn (Function.update (fun _ : Fin n => (1 : M2 F)) p a)).prod = a := by
  simp [List.ofFn_eq_map, (List.nodup_finRange n).map_update, List.mem_finRange,
    List.prod_set]

lemma prod_update_two (p q : Fin 4) (hpq : p ≠ q) (x : M2 F) :
    (List.ofFn (Function.update (Function.update
      (fun _ : Fin 4 => (1 : M2 F)) p x) q x)).prod = x * x := by
  fin_cases p <;> fin_cases q <;>
    simp [Function.update, List.ofFn_succ, List.prod_cons, mul_assoc] at hpq ⊢

lemma evalP4_single_slot (f : P4 F) (i : Fin 4) (a : M2 F) :
    evalP4 f (singleAt4 i a) = coeffSum4 f • a := by
  rw [evalP4, coeffSum4, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  have hw : word4 j (singleAt4 i a) = a := by
    rw [word4_eq_list_prod]
    have hfun : (fun p : Fin 4 => singleAt4 i a (w4 j p)) =
        Function.update (fun _ : Fin 4 => (1 : M2 F)) ((w4perm j).symm i) a := by
      funext p
      by_cases hp : p = (w4perm j).symm i
      · subst hp
        simp [singleAt4, w4_symm_apply]
      · have hne : w4 j p ≠ i := by
          intro h
          apply hp
          have h' : w4perm j p = i := by simpa [w4perm_apply] using h
          have h2 : (w4perm j).symm (w4perm j p) = (w4perm j).symm i :=
            congrArg (w4perm j).symm h'
          rw [Equiv.symm_apply_apply] at h2
          exact h2
        simp [singleAt4, Function.update, hp, hne]
    rw [hfun, prod_ofFn_update_one]
  rw [hw]

lemma prod_update_two_list (p q : Fin 4) (hpq : p ≠ q) (x : M2 F) :
    (List.ofFn (Function.update (Function.update
      (fun _ : Fin 4 => (1 : M2 F)) p x) q x)).prod = x * x :=
  prod_update_two p q hpq x

lemma evalP4_double_same (f : P4 F) {i j : Fin 4} (hij : i ≠ j) (x : M2 F) :
    evalP4 f (doubleAt4 i j x) = coeffSum4 f • (x * x) := by
  rw [evalP4, coeffSum4, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hw : word4 k (doubleAt4 i j x) = x * x := by
    rw [word4_eq_list_prod]
    have hpq : (w4perm k).symm i ≠ (w4perm k).symm j := by
      intro h
      apply hij
      have := congrArg (w4perm k) h
      simpa using this
    have hfun : (fun p : Fin 4 => doubleAt4 i j x (w4 k p)) =
        Function.update (Function.update (fun _ : Fin 4 => (1 : M2 F))
          ((w4perm k).symm i) x) ((w4perm k).symm j) x := by
      funext p
      by_cases hpi : p = (w4perm k).symm i
      · subst hpi
        simp [doubleAt4, Function.update, w4_symm_apply, hpq, Ne.symm hpq]
      · by_cases hpj : p = (w4perm k).symm j
        · subst hpj
          simp [doubleAt4, Function.update, hpi, w4_symm_apply]
        · have hnei : w4 k p ≠ i := by
            intro h
            apply hpi
            have h' : w4perm k p = i := by simpa [w4perm_apply] using h
            have h2 : (w4perm k).symm (w4perm k p) = (w4perm k).symm i :=
              congrArg (w4perm k).symm h'
            rw [Equiv.symm_apply_apply] at h2
            exact h2
          have hnej : w4 k p ≠ j := by
            intro h
            apply hpj
            have h' : w4perm k p = j := by simpa [w4perm_apply] using h
            have h2 : (w4perm k).symm (w4perm k p) = (w4perm k).symm j :=
              congrArg (w4perm k).symm h'
            rw [Equiv.symm_apply_apply] at h2
            exact h2
          simp [doubleAt4, Function.update, hpi, hpj, hnei, hnej]
    rw [hfun, prod_update_two _ _ hpq x]
  rw [hw]

lemma evalP4_all_one (f : P4 F) :
    evalP4 f (fun _ : Fin 4 => (1 : M2 F)) = coeffSum4 f • (1 : M2 F) := by
  have hfun : singleAt4 (F := F) 0 (1 : M2 F) = fun _ => (1 : M2 F) := by
    funext k
    fin_cases k <;> simp [singleAt4]
  rw [← hfun]
  exact evalP4_single_slot f 0 1

lemma one_ne_zero_M2 : (1 : M2 F) ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.one_apply] at h00

lemma evalP4_trace_equiv (f : P4 F) :
    (evalP4 f (fun _ : Fin 4 => (1 : M2 F)) = 0 ↔ coeffSum4 f = 0) ∧
    (coeffSum4 f = 0 ↔ ∀ i j : Fin 4, i ≠ j → ∀ x : M2 F,
      evalP4 f (doubleAt4 i j x) = 0) := by
  constructor
  · constructor
    · intro h
      rw [evalP4_all_one] at h
      exact (smul_eq_zero.mp h).resolve_right one_ne_zero_M2
    · intro h
      rw [evalP4_all_one, h, zero_smul]
  · constructor
    · intro h i j hij x
      rw [evalP4_double_same f hij x, h, zero_smul]
    · intro h
      have h01 : evalP4 f (doubleAt4 0 1 1) = 0 := h 0 1 (by decide) 1
      rw [evalP4_double_same f (by decide) 1] at h01
      simp only [one_mul] at h01
      exact (smul_eq_zero.mp h01).resolve_right one_ne_zero_M2

lemma rf_eq_four_of_coeffSum4_ne_zero (f : P4 F) (hS : coeffSum4 f ≠ 0) :
    rf (toML4 f) = 4 := by
  have htop : rangeSpan (toML4 f) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : x = coeffSum4 f • ((coeffSum4 f)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hS, one_smul]
    have hx' : evalP4 f (singleAt4 0 ((coeffSum4 f)⁻¹ • x)) = x := by
      rw [evalP4_single_slot, smul_smul, mul_inv_cancel₀ hS, one_smul]
    have hm : evalP4 f (singleAt4 0 ((coeffSum4 f)⁻¹ • x)) ∈ Set.range (toML4 f) :=
      ⟨singleAt4 0 ((coeffSum4 f)⁻¹ • x), by simp⟩
    rw [← hx']
    exact Submodule.subset_span hm
  rw [rf, htop, finrank_top, finrank_M2]

lemma rf_eq_four_of_coeffSum3_ne_zero (f : P3 F) (hS : coeffSum3 f ≠ 0) :
    rf (toML3 f) = 4 := by
  have htop : rangeSpan (toML3 f) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : x = coeffSum3 f • ((coeffSum3 f)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hS, one_smul]
    have hx' : evalP3 f (singleAt3 0 ((coeffSum3 f)⁻¹ • x)) = x := by
      rw [evalP3_single_slot, smul_smul, mul_inv_cancel₀ hS, one_smul]
    have hm : evalP3 f (singleAt3 0 ((coeffSum3 f)⁻¹ • x)) ∈ Set.range (toML3 f) :=
      ⟨singleAt3 0 ((coeffSum3 f)⁻¹ • x), by simp⟩
    rw [← hx']
    exact Submodule.subset_span hm
  rw [rf, htop, finrank_top, finrank_M2]


/-! ## The characteristic-two family `f_t` and its zero-preserving witness -/

section Char2

variable [CharP F 2]

def trF (X : M2 F) : F := X 0 0 + X 1 1

def qq (X Y : M2 F) : F := X 0 1 * Y 1 0 + X 1 0 * Y 0 1

def F00 (t : F) (a b c : M2 F) : F :=
  trF a * t * (b 0 1 * c 1 0 + b 1 0 * c 0 1)
    + trF b * (a 0 1 * c 1 0 + a 1 0 * c 0 1)
    + trF c * (t + 1) * (a 0 1 * b 1 0 + a 1 0 * b 0 1)

def F01 (t : F) (a b c : M2 F) : F :=
  trF a * trF b * (t + 1) * (c 0 1)
    + trF a * trF c * (b 0 1)
    + trF b * trF c * t * (a 0 1)

def F10 (t : F) (a b c : M2 F) : F :=
  trF a * trF b * (t + 1) * (c 1 0)
    + trF a * trF c * (b 1 0)
    + trF b * trF c * t * (a 1 0)

noncomputable def phiTFun (t : F) (a b c : M2 F) : F :=
  trF b * qq a c + (t + 1)⁻¹ * trF c * qq a b

noncomputable def phiTML (t : F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) F :=
  MultilinearMap.mk'
    (fun a => phiTFun t (a 0) (a 1) (a 2))
    (fun m i x y => by
      fin_cases i <;>
        simp [phiTFun, trF, qq, Matrix.add_apply, add_mul, mul_add] <;> ring)
    (fun m i c x => by
      fin_cases i <;>
        simp [phiTFun, trF, qq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          mul_add, add_mul] <;> ring)

@[simp] lemma phiTML_apply (t : F) (a : Fin 3 → M2 F) :
    phiTML t a = phiTFun t (a 0) (a 1) (a 2) := rfl

lemma alphaT_eval_00 (t : F) (a b c : M2 F) :
    (evalP3 (alphaT t) (tr3 a b c)) 0 0 = F00 t a b c := by
  simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3, trF, F00,
    pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
    pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_six]
  ring_nf
  reduce_mod_char!

lemma alphaT_eval_11 (t : F) (a b c : M2 F) :
    (evalP3 (alphaT t) (tr3 a b c)) 1 1 = F00 t a b c := by
  simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3, trF, F00,
    pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
    pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_six]
  ring_nf
  reduce_mod_char!

lemma alphaT_eval_01 (t : F) (a b c : M2 F) :
    (evalP3 (alphaT t) (tr3 a b c)) 0 1 = F01 t a b c := by
  simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3, trF, F01,
    pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
    pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_six]
  ring_nf
  reduce_mod_char!

lemma alphaT_eval_10 (t : F) (a b c : M2 F) :
    (evalP3 (alphaT t) (tr3 a b c)) 1 0 = F10 t a b c := by
  simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3, trF, F10,
    pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
    pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_six]
  ring_nf
  reduce_mod_char!

lemma one_add_ne_zero_of_ne_one {t : F} (ht1 : t ≠ 1) : t + 1 ≠ 0 := by
  intro h
  apply ht1
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2' : (1 : F) + 1 = 0 := by
    have htwo : (1 : F) + 1 = (2 : F) := by norm_num
    rw [htwo, h2]
  have hneg : (-(1 : F)) = 1 := by
    rw [neg_eq_iff_add_eq_zero]
    exact h2'
  have ht : t = -(1 : F) := eq_neg_of_add_eq_zero_left h
  rwa [hneg] at ht

lemma phiTFun_eq_zero_of_eval_zero (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (a b c : M2 F) (hzero : evalP3 (alphaT t) (tr3 a b c) = 0) :
    phiTFun t a b c = 0 := by
  have ht1' : t + 1 ≠ 0 := one_add_ne_zero_of_ne_one ht1
  have h00 : F00 t a b c = 0 := by
    rw [← alphaT_eval_00 t a b c, hzero]
    rfl
  have h01 : F01 t a b c = 0 := by
    rw [← alphaT_eval_01 t a b c, hzero]
    rfl
  have h10 : F10 t a b c = 0 := by
    rw [← alphaT_eval_10 t a b c, hzero]
    rfl
  set A := trF a with hAdef
  set B := trF b with hBdef
  set C := trF c with hCdef
  set x := a 0 1 with hx
  set y := a 1 0 with hy
  set U := b 0 1 with hU
  set V := b 1 0 with hV
  set s := c 0 1 with hs
  set sp := c 1 0 with hsp
  have hqac : qq a c = x * sp + y * s := rfl
  have hqab : qq a b = x * V + y * U := rfl
  have h00' : A * t * (U * sp + V * s) + B * (x * sp + y * s)
      + C * (t + 1) * (x * V + y * U) = 0 := h00
  have h01' : A * B * (t + 1) * s + A * C * U + B * C * t * x = 0 := h01
  have h10' : A * B * (t + 1) * sp + A * C * V + B * C * t * y = 0 := h10
  by_cases hA : A = 0
  · simp only [hA, zero_mul, zero_add, add_zero] at h00' h01' h10'
    by_cases hBC : B * C = 0
    · rcases mul_eq_zero.mp hBC with hB | hC
      · simp only [hB, zero_mul, zero_add, add_zero, one_mul] at h00' h01' h10'
        have hq : C * (t + 1) * (x * V + y * U) = 0 := h00'
        have hB' : trF b = 0 := by rw [← hBdef, hB]
        have hCA : C * (x * V + y * U) = 0 := by
          have hq' : (t + 1) * (C * (x * V + y * U)) = 0 := by
            rw [← hq]; ring
          exact (mul_eq_zero.mp hq').resolve_left ht1'
        calc phiTFun t a b c
            = (t + 1)⁻¹ * C * (x * V + y * U) := by
              rw [phiTFun, hqac, hqab, hB', ← hCdef]; ring
          _ = 0 := by rw [mul_assoc, hCA, mul_zero]
      · simp only [hC, zero_mul, zero_add, add_zero, mul_zero] at h00' h01' h10'
        have hq : B * (x * sp + y * s) = 0 := h00'
        have hC' : trF c = 0 := by rw [← hCdef, hC]
        calc phiTFun t a b c
            = B * (x * sp + y * s) := by
              rw [phiTFun, hqac, hqab, hC']; ring
          _ = 0 := hq
    · have hB : B ≠ 0 := by
        intro h0
        exact hBC (by rw [h0, zero_mul])
      have hC : C ≠ 0 := by
        intro h0
        exact hBC (by rw [h0, mul_zero])
      have hx0 : x = 0 := by
        have : B * C * t * x = 0 := by simpa using h01'
        rcases mul_eq_zero.mp this with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · exact absurd h'' hB
            · exact absurd h'' hC
          · exact absurd h' ht0
        · exact h
      have hy0 : y = 0 := by
        have : B * C * t * y = 0 := by simpa using h10'
        rcases mul_eq_zero.mp this with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · exact absurd h'' hB
            · exact absurd h'' hC
          · exact absurd h' ht0
        · exact h
      simp [phiTFun, hqac, hqab, hx0, hy0]
  · have hkey : x * F10 t a b c + y * F01 t a b c =
        A * (B * (t + 1) * (x * sp + y * s) + C * (x * V + y * U)) := by
      rw [show F10 t a b c = A * B * (t + 1) * sp + A * C * V + B * C * t * y from rfl,
        show F01 t a b c = A * B * (t + 1) * s + A * C * U + B * C * t * x from rfl]
      ring_nf
      reduce_mod_char!
    rw [h01, h10, mul_zero, mul_zero, add_zero] at hkey
    have hbracket : B * (t + 1) * (x * sp + y * s) + C * (x * V + y * U) = 0 := by
      rcases mul_eq_zero.mp hkey.symm with h | h
      · exact absurd h hA
      · exact h
    have hphi : (t + 1) * phiTFun t a b c =
        B * (t + 1) * (x * sp + y * s) + C * (x * V + y * U) := by
      simp only [phiTFun, hqac, hqab]
      field_simp [ht1']; ring
    rw [hbracket] at hphi
    rcases mul_eq_zero.mp hphi with h | h
    · exact absurd h ht1'
    · exact h

lemma eval_alphaT_T3 (t : F) :
    evalP3 (alphaT t) (tr3 (E 0 0) (E 1 0) (E 0 1)) = t • (1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3,
      pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
      pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.sum_univ_six] <;>
    (ring_nf; reduce_mod_char!)

lemma eval_alphaT_T4 (t : F) :
    evalP3 (alphaT t) (tr3 (E 1 0) (E 0 0) (E 0 1)) = (1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalP3_eq_sum6_paper, alphaT, coeff3_mkP3, wordEval, perm3,
      pv1_0, pv1_1, pv1_2, pv2_0, pv2_1, pv2_2, pv3_0, pv3_1, pv3_2,
      pv4_0, pv4_1, pv4_2, pv5_0, pv5_1, pv5_2, pv6_0, pv6_1, pv6_2,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.sum_univ_six] <;>
    (ring_nf; reduce_mod_char!)

lemma phiT_T3 (t : F) :
    phiTFun t (E 0 0) (E 1 0) (E 0 1) = 0 := by
  simp [phiTFun, trF, qq, E]

lemma phiT_T4 (t : F) :
    phiTFun t (E 1 0) (E 0 0) (E 0 1) = 1 := by
  simp [phiTFun, trF, qq, E]

theorem char2_family_not_fzpd (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ IsFZPD 3 (toML3 (alphaT t)) := by
  intro hz
  obtain ⟨τ, hτ⟩ := hz (phiTML t) (by
    intro a ha
    have h0 : evalP3 (alphaT t) a = 0 := by simpa using ha
    have ha' : a = tr3 (a 0) (a 1) (a 2) := by
      funext i
      fin_cases i <;> rfl
    rw [ha'] at h0 ⊢
    simpa [phiTFun] using
      phiTFun_eq_zero_of_eval_zero t ht0 ht1 (a 0) (a 1) (a 2) h0)
  have h3 := hτ (tr3 (E 0 0) (E 1 0) (E 0 1))
  have h4 := hτ (tr3 (E 1 0) (E 0 0) (E 0 1))
  simp only [toML3_apply, eval_alphaT_T3, eval_alphaT_T4, phiTML_apply, tr3_zero,
    tr3_one, tr3_two, phiT_T3, phiT_T4] at h3 h4
  have h1 : τ (1 : M2 F) = 1 := h4.symm
  have ht : t = 0 := by
    have h := h3
    rw [map_smul, h1, smul_eq_mul, mul_one] at h
    exact h.symm
  exact ht0 ht

end Char2

end Zpd.FZPDM2
