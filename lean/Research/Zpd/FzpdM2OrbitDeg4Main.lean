import Research.Zpd.FzpdM2OrbitDeg4M2Action
import Research.Zpd.FzpdM2OrbitDeg4M2Linear
import Research.Zpd.FzpdM2OrbitDeg4BridgeM9

/-!
# Degree-four projective orbit counts: evaluation of the Burnside sum

This module evaluates `g4ProjOrbitCountPaper` over `F₃` and `F₄` using the
normalized 23-dimensional model of `FzpdM2OrbitDeg4InfrastructureM9`, the
Burnside bridge of `FzpdM2OrbitDeg4BridgeM9`, and the general permutation
kernel-dimension lemmas of `FzpdM2OrbitDeg4M2Linear`.
-/

open scoped BigOperators
open Classical
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.OrbitDeg4

variable {F : Type*} [Field F]

/-! ## Elementary facts about the sign and the invariant line -/

lemma sgnF_ne_zero (π : Equiv.Perm (Fin 4)) : sgnF F π ≠ 0 := by
  unfold sgnF
  rcases sgn4_eq_one_or_neg π with h | h <;> norm_num [h]

lemma sgnF_sq (π : Equiv.Perm (Fin 4)) : sgnF F π * sgnF F π = 1 := by
  unfold sgnF
  rcases sgn4_eq_one_or_neg π with h | h <;> norm_num [h]

lemma s4Sign_entry_ne_zero (j : Fin 24) :
    (Zpd.M2Deg4.s4Sign j : F) ≠ 0 := by
  have hval : Zpd.M2Deg4.s4Sign j = 1 ∨ Zpd.M2Deg4.s4Sign j = -1 := by
    fin_cases j <;> norm_num [Zpd.M2Deg4.s4Sign]
  rcases hval with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma s4Coeff_entry_ne_zero (j : Fin 24) : s4Coeff F j ≠ 0 :=
  s4Sign_entry_ne_zero j

lemma s4Coeff_ne_zero : s4Coeff F ≠ 0 := by
  intro h
  have := congrFun h 0
  exact s4Coeff_entry_ne_zero 0 this

lemma actG4_eq_permLM (g : G4Paper) (v : P4c F) :
    actG4 g v = permLM (g4IdxEquiv g) v := rfl

lemma permLM_s4_eigen (g : G4Paper) :
    permLM (g4IdxEquiv g) (s4Coeff F) = sgnF F g.1 • s4Coeff F := by
  rw [← actG4_eq_permLM]
  exact s4Coeff_actG4 g

lemma subMap_s4_eigen (g : G4Paper) :
    subMap (g4IdxEquiv g) (sgnF F g.1) (s4Coeff F) = 0 := by
  rw [subMap_apply, permLM_s4_eigen, sub_self]

/-! ## Transfer of kernels along an equivalence of index types -/

section BetweenTypes
variable {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

noncomputable def reindexBetween (e : I₁ ≃ I₂) :
    (I₁ → F) ≃ₗ[F] (I₂ → F) where
  toFun v i := v (e.symm i)
  invFun w i := w (e i)
  map_add' v w := by funext i; rfl
  map_smul' c v := by funext i; rfl
  left_inv v := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv w := by funext i; simp only [Equiv.apply_symm_apply]

lemma reindex_subMap_between (e : I₁ ≃ I₂) (τ₁ : Equiv.Perm I₁)
    (τ₂ : Equiv.Perm I₂) (hconj : ∀ i, e (τ₁ i) = τ₂ (e i)) (c : F) (v : I₁ → F) :
    reindexBetween (F := F) e (subMap τ₁ c v) =
      subMap τ₂ c (reindexBetween (F := F) e v) := by
  funext i
  change v (τ₁ (e.symm i)) - c * v (e.symm i) =
    v (e.symm (τ₂ i)) - c * v (e.symm i)
  have h := hconj (e.symm i)
  rw [Equiv.apply_symm_apply] at h
  have h' : τ₁ (e.symm i) = e.symm (τ₂ i) := by
    have := congrArg e.symm h
    simpa using this
  rw [h']

theorem finrank_ker_subMap_conj_between (e : I₁ ≃ I₂)
    (τ₁ : Equiv.Perm I₁) (τ₂ : Equiv.Perm I₂)
    (hconj : ∀ i, e (τ₁ i) = τ₂ (e i)) (c : F) :
    Module.finrank F (LinearMap.ker (subMap τ₁ c)) =
      Module.finrank F (LinearMap.ker (subMap τ₂ c)) := by
  let E := reindexBetween (F := F) e
  let φ : LinearMap.ker (subMap τ₁ c) →ₗ[F] LinearMap.ker (subMap τ₂ c) :=
  { toFun := fun v => ⟨E v.1, by
      have h := reindex_subMap_between e τ₁ τ₂ hconj c v.1
      have hv : subMap τ₁ c v.1 = 0 := v.2
      change subMap τ₂ c (E v.1) = 0
      rw [← h, hv, map_zero]⟩
    map_add' := fun v w => by
      apply Subtype.ext
      change E (v.1 + w.1) = E v.1 + E w.1
      exact map_add _ _ _
    map_smul' := fun a v => by
      apply Subtype.ext
      change E (a • v.1) = a • E v.1
      exact map_smul _ _ _ }
  have hbij : Function.Bijective φ := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      have h : E v.1 = E w.1 := congrArg Subtype.val hvw
      exact E.injective h
    · intro y
      refine ⟨⟨E.symm y.1, ?_⟩, ?_⟩
      · have h := reindex_subMap_between e τ₁ τ₂ hconj c (E.symm y.1)
        have hy : subMap τ₂ c y.1 = 0 := y.2
        have hE : E (E.symm y.1) = y.1 := E.apply_symm_apply y.1
        rw [hE, hy] at h
        exact E.injective (by rw [map_zero]; exact h)
      · apply Subtype.ext
        exact E.apply_symm_apply y.1
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)

lemma range_subMap_conj_between_iff (e : I₁ ≃ I₂)
    (τ₁ : Equiv.Perm I₁) (τ₂ : Equiv.Perm I₂)
    (hconj : ∀ i, e (τ₁ i) = τ₂ (e i)) (c : F) (s : I₁ → F) :
    s ∈ LinearMap.range (subMap τ₁ c) ↔
      reindexBetween (F := F) e s ∈ LinearMap.range (subMap τ₂ c) := by
  let E := reindexBetween (F := F) e
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨E v, ?_⟩
    rw [← reindex_subMap_between e τ₁ τ₂ hconj c v, hv]
  · rintro ⟨w, hw⟩
    refine ⟨E.symm w, ?_⟩
    apply E.injective
    have h := reindex_subMap_between e τ₁ τ₂ hconj c (E.symm w)
    rw [E.apply_symm_apply, hw] at h
    exact h

end BetweenTypes

lemma quotDim_eq_of_transfer
    {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (τ₁ : Equiv.Perm I₁) (τ₂ : Equiv.Perm I₂) (s₁ : I₁ → F) (s₂ : I₂ → F)
    (μ₁ μ₂ : F) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hμ₁ : permLM τ₁ s₁ = μ₁ • s₁) (hμ₂ : permLM τ₂ s₂ = μ₂ • s₂)
    (hμeq : μ₁ = μ₂) (c : F)
    (hD : Module.finrank F (LinearMap.ker (subMap τ₁ c)) =
      Module.finrank F (LinearMap.ker (subMap τ₂ c)))
    (hδ : s₁ ∈ LinearMap.range (subMap τ₁ μ₁) ↔
      s₂ ∈ LinearMap.range (subMap τ₂ μ₂)) :
    Module.finrank F (LinearMap.ker (quotMap τ₁ s₁ μ₁ c hμ₁)) =
      Module.finrank F (LinearMap.ker (quotMap τ₂ s₂ μ₂ c hμ₂)) := by
  subst hμeq
  by_cases hc : c = μ₁
  · subst c
    have e1 := finrank_ker_quotMap_eq_mu τ₁ s₁ μ₁ hs₁ hμ₁
    have e2 := finrank_ker_quotMap_eq_mu τ₂ s₂ μ₁ hs₂ hμ₂
    have hif : (if s₁ ∈ LinearMap.range (subMap τ₁ μ₁) then (1 : ℕ) else 0) =
        (if s₂ ∈ LinearMap.range (subMap τ₂ μ₁) then (1 : ℕ) else 0) :=
      if_congr hδ rfl rfl
    rw [hD, hif] at e1
    exact Nat.succ.inj (e1.trans e2.symm)
  · have e1 := finrank_ker_quotMap_of_ne τ₁ s₁ μ₁ c hs₁ hμ₁ hc
    have e2 := finrank_ker_quotMap_of_ne τ₂ s₂ μ₁ c hs₂ hμ₂ hc
    rw [e1, e2, hD]

lemma range_smul_iff (T : (Fin 24 → F) →ₗ[F] (Fin 24 → F))
    {a : F} (ha : a ≠ 0) (s : Fin 24 → F) :
    a • s ∈ LinearMap.range T ↔ s ∈ LinearMap.range T := by
  constructor
  · intro h
    have h' : a⁻¹ • (a • s) ∈ LinearMap.range T :=
      Submodule.smul_mem (LinearMap.range T) a⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h'
  · intro h
    exact Submodule.smul_mem (LinearMap.range T) a h

/-! ## Quotient dimensions for product block models -/

lemma prodPerm_apply (k : ℕ) {J : Type*} (σ : Equiv.Perm J) (x : Fin k × J) :
    prodPerm k σ x = (x.1, σ x.2) := rfl

lemma range_prod_mem_iff (k : ℕ) {J : Type*} [Fintype J] [DecidableEq J]
    (σ : Equiv.Perm J) (μ : F) (y : Fin k × J → F) :
    y ∈ LinearMap.range (subMap (prodPerm k σ) μ) ↔
      ∀ i : Fin k, (fun j => y (i, j)) ∈ LinearMap.range (subMap σ μ) := by
  constructor
  · rintro ⟨v, hv⟩ i
    refine ⟨fun j => v (i, j), ?_⟩
    funext j
    have h := congrFun hv (i, j)
    change v (i, σ j) - μ * v (i, j) = y (i, j) at h
    change (fun j' => v (i, j')) (σ j) - μ * (fun j' => v (i, j')) j = y (i, j)
    exact h
  · intro h
    choose w hw using h
    refine ⟨fun x => w x.1 x.2, ?_⟩
    funext x
    rcases x with ⟨i, j⟩
    have h := congrFun (hw i) j
    change (w i) (σ j) - μ * (w i) j = y (i, j) at h
    change (fun x : Fin k × J => w x.1 x.2) ((prodPerm k σ) (i, j)) -
      μ * (fun x : Fin k × J => w x.1 x.2) (i, j) = y (i, j)
    exact h

lemma range_prodUniform_iff (k n : ℕ) (hk : 0 < k)
    (s : Fin k × Fin (n + 1) → F) (μ : F)
    (hsub : subMap (prodPerm k (finRotate (n + 1))) μ s = 0)
    (hentry : ∀ x, s x ≠ 0) :
    s ∈ LinearMap.range (subMap (prodPerm k (finRotate (n + 1))) μ) ↔
      ((n + 1 : ℕ) : F) = 0 := by
  rw [range_prod_mem_iff]
  have hbase : ∀ i : Fin k,
      ((fun j => s (i, j)) ∈ LinearMap.range
        (subMap (finRotate (n + 1)) μ) ↔ ((n + 1 : ℕ) : F) = 0) := by
    intro i
    apply range_finRotate_subMap_iff n μ (fun j => s (i, j))
    · intro hzero
      apply hentry (i, 0)
      have := congrFun hzero 0
      exact this
    · funext j
      have h := congrFun hsub (i, j)
      simpa [subMap_apply, permLM_apply, prodPerm_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] using h
  constructor
  · intro h
    exact (hbase ⟨0, hk⟩).mp (h ⟨0, hk⟩)
  · intro h i
    exact (hbase i).mpr h

theorem finrank_ker_quotMap_prodUniform (k n : ℕ) (hk : 0 < k)
    (s : Fin k × Fin (n + 1) → F) (μ : F) (hs : s ≠ 0)
    (hμ : permLM (prodPerm k (finRotate (n + 1))) s = μ • s)
    (hμpow : μ ^ (n + 1) = 1)
    (hentry : ∀ x, s x ≠ 0) (c : F) :
    Module.finrank F
        (LinearMap.ker (quotMap (prodPerm k (finRotate (n + 1))) s μ c hμ)) =
      if c = μ then k - 1 + (if ((n + 1 : ℕ) : F) = 0 then 1 else 0)
      else k * (if c ^ (n + 1) = 1 then 1 else 0) := by
  by_cases hc : c = μ
  · subst c
    rw [if_pos rfl]
    have hsub : subMap (prodPerm k (finRotate (n + 1))) μ s = 0 := by
      rw [subMap_apply, hμ, sub_self]
    have hrange := range_prodUniform_iff k n hk s μ hsub hentry
    have hdim1 := finrank_ker_quotMap_eq_mu
      (prodPerm k (finRotate (n + 1))) s μ hs hμ
    have hD : Module.finrank F
        (LinearMap.ker (subMap (prodPerm k (finRotate (n + 1))) μ)) = k := by
      rw [finrank_ker_prodPerm_const k (finRotate (n + 1)) μ,
        finrank_ker_finRotate n μ]
      rw [if_pos hμpow, mul_one]
    rw [hD] at hdim1
    have hif : (if s ∈ LinearMap.range
        (subMap (prodPerm k (finRotate (n + 1))) μ) then (1 : ℕ) else 0) =
        (if ((n + 1 : ℕ) : F) = 0 then (1 : ℕ) else 0) :=
      if_congr hrange rfl rfl
    rw [hif] at hdim1
    -- hdim1 : dim + 1 = k + δ
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hgoal : Module.finrank F
        (LinearMap.ker (quotMap (prodPerm k (finRotate (n + 1))) s μ μ hμ)) + 1 =
        (k - 1 + (if ((n + 1 : ℕ) : F) = 0 then 1 else 0)) + 1 := by
      calc
        Module.finrank F
            (LinearMap.ker (quotMap (prodPerm k (finRotate (n + 1))) s μ μ hμ)) + 1
            = k + (if ((n + 1 : ℕ) : F) = 0 then 1 else 0) := hdim1
        _ = ((k - 1) + 1) + (if ((n + 1 : ℕ) : F) = 0 then 1 else 0) := by rw [← hk1]
        _ = (k - 1 + (if ((n + 1 : ℕ) : F) = 0 then 1 else 0)) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]
    exact Nat.succ.inj hgoal
  · rw [if_neg hc]
    rw [finrank_ker_quotMap_of_ne (prodPerm k (finRotate (n + 1))) s μ c hs hμ hc]
    rw [finrank_ker_prodPerm_const k (finRotate (n + 1)) c,
      finrank_ker_finRotate n c]

lemma range_mixedProd_false (k : ℕ) (hk : 0 < k)
    (s : Fin k × (Fin 1 ⊕ Fin 2) → F)
    (hsub : subMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) 1 s = 0)
    (hentry : ∀ x, s x ≠ 0) :
    ¬ s ∈ LinearMap.range
      (subMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) 1) := by
  intro hmem
  rw [range_prod_mem_iff] at hmem
  have h0 := hmem ⟨0, hk⟩
  rw [range_sumPerm_mem_iff] at h0
  obtain ⟨⟨w, hw⟩, _⟩ := h0
  have hval := congrFun hw 0
  change (subMap (finRotate 1) 1 w) 0 = s (⟨0, hk⟩, Sum.inl 0) at hval
  have hzero : (subMap (finRotate 1) 1 w) 0 = 0 := by
    change w (finRotate 1 0) - 1 * w 0 = 0
    have h0 : finRotate 1 0 = 0 := by
      rw [finRotate_one]; rfl
    rw [h0]; ring
  rw [hzero] at hval
  exact hentry (⟨0, hk⟩, Sum.inl 0) hval.symm

theorem finrank_ker_quotMap_prodMixed (k : ℕ) (hk : 0 < k)
    (s : Fin k × (Fin 1 ⊕ Fin 2) → F) (hs : s ≠ 0)
    (hμ : permLM (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) s = 1 • s)
    (hentry : ∀ x, s x ≠ 0) (c : F) :
    Module.finrank F
        (LinearMap.ker (quotMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2)))
          s 1 c hμ)) =
      if c = 1 then 2 * k - 1 else k * (if c ^ 2 = 1 then 1 else 0) := by
  have hD : ∀ c : F, Module.finrank F
      (LinearMap.ker (subMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) c)) =
      k * ((if c = 1 then 1 else 0) + (if c ^ 2 = 1 then 1 else 0)) := by
    intro c
    rw [finrank_ker_prodPerm_const k (sumPerm (finRotate 1) (finRotate 2)) c,
      finrank_ker_sumPerm (finRotate 1) (finRotate 2) c]
    have h1 : Module.finrank F (LinearMap.ker (subMap (finRotate 1) c)) =
        if c = 1 then 1 else 0 := by
      simpa using finrank_ker_finRotate 0 c
    have h2 : Module.finrank F (LinearMap.ker (subMap (finRotate 2) c)) =
        if c ^ 2 = 1 then 1 else 0 := by
      simpa using finrank_ker_finRotate 1 c
    rw [h1, h2]
  by_cases hc : c = 1
  · subst c
    rw [if_pos rfl]
    have hsub : subMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) 1 s = 0 := by
      rw [subMap_apply, hμ, sub_self]
    have hrange := range_mixedProd_false k hk s hsub hentry
    have hdim1 := finrank_ker_quotMap_eq_mu
      (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) s 1 hs hμ
    have hD1 := hD 1
    rw [if_pos rfl, one_pow, if_pos rfl] at hD1
    rw [hD1, if_neg hrange] at hdim1
    have hk1 : 2 * k = (2 * k - 1) + 1 := by
      have hpos : 0 < 2 * k := by positivity
      exact (Nat.sub_add_cancel hpos).symm
    have h2k : k * (1 + 1) = 2 * k := by ring
    rw [h2k] at hdim1
    have hgoal : Module.finrank F
        (LinearMap.ker (quotMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2)))
          s 1 1 hμ)) + 1 = (2 * k - 1) + 1 := by
      calc
        Module.finrank F
            (LinearMap.ker (quotMap (prodPerm k (sumPerm (finRotate 1) (finRotate 2)))
              s 1 1 hμ)) + 1 = 2 * k + 0 := hdim1
        _ = 2 * k := by rw [Nat.add_zero]
        _ = (2 * k - 1) + 1 := hk1
    exact Nat.succ.inj hgoal
  · rw [if_neg hc]
    rw [finrank_ker_quotMap_of_ne
      (prodPerm k (sumPerm (finRotate 1) (finRotate 2))) s 1 c hs hμ hc]
    rw [hD c, if_neg hc, zero_add]


open Matrix

/-- The `C₂` element corresponding to a Boolean (`true` = reversal swap). -/
def c2OfBool : Bool → C2
  | false => 1
  | true => Equiv.swap (0 : Fin 2) 1

/-- The computable group element indexed by a word index and a Boolean. -/
def gOf (j : Fin 24) (b : Bool) : G4Paper :=
  (Zpd.FZPDM2.OrbitDeg4M9.w4permC j, c2OfBool b)

-- Automatically generated finite data for the ten conjugacy types.
def repJ : Fin 10 → Fin 24 := ![0, 0, 6, 6, 7, 7, 8, 8, 9, 9]
def repBit : Fin 10 → Bool := ![false, true, false, true, false, true, false, true, false, true]

def muSign : Fin 10 → ℤ := ![1, 1, -1, -1, 1, 1, 1, 1, -1, -1]

def typeArr : Fin 48 → Fin 10 := ![0, 1, 2, 3, 2, 3, 6, 7, 6, 7, 2, 3, 2, 3, 4, 5, 6, 7, 8, 9, 8, 9, 6, 7, 6, 7, 8, 9, 2, 3, 6, 7, 4, 5, 8, 9, 8, 9, 6, 7, 6, 7, 2, 3, 8, 9, 4, 5]

def conjJArr : Fin 48 → Fin 24 := ![0, 0, 16, 16, 8, 8, 9, 9, 11, 11, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 5, 5, 4, 4, 5, 5, 4, 4, 4, 4, 4, 4]

def conjBArr : Fin 48 → Bool := ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]


/-- The representative of each of the ten conjugacy types. -/
def repG (t : Fin 10) : G4Paper := gOf (repJ t) (repBit t)

def idx48 (j : Fin 24) (b : Bool) : Fin 48 :=
  Fin.ofNat 48 (2 * j.val + (if b then 1 else 0))

def typeIdx (j : Fin 24) (b : Bool) : Fin 10 := typeArr (idx48 j b)

def conjJ (j : Fin 24) (b : Bool) : Fin 24 := conjJArr (idx48 j b)

def conjB (j : Fin 24) (b : Bool) : Bool := conjBArr (idx48 j b)

lemma g4IdxEquiv_eq_m9 (g : G4Paper) :
    g4IdxEquiv g = (Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp g).symm := by
  apply Equiv.ext
  intro i
  rw [Zpd.FzpdM2.OrbitDeg4.g4IdxEquiv_apply]
  rw [Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp_symm_apply]
  change permIdx4 (g.1⁻¹ * Zpd.FZPDM2.w4perm i * revPow4 g.2) =
    Zpd.FZPDM2.OrbitDeg4M9.permIndex4
      (g.1⁻¹ * Zpd.FZPDM2.OrbitDeg4M9.w4permC i * (revPow4 g.2)⁻¹)
  rw [revPow4_inv, Zpd.FZPDM2.OrbitDeg4M9.w4permC_w4perm]
  rfl

lemma actG4_eq_m9 (g : G4Paper) (v : P4c F) :
    actG4 g v = Zpd.FZPDM2.OrbitDeg4M9.actG4 g v := by
  ext i
  change v (g4IdxEquiv g i) = v ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxEquiv g).symm i)
  congr 1
  rw [g4IdxEquiv_eq_m9]
  rw [← Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp_eq g]

lemma sgn4_rep (t : Fin 10) : sgn4 (repG t).1 = muSign t := by
  change sgn4 (Zpd.FZPDM2.OrbitDeg4M9.w4permC (repJ t)) = muSign t
  rw [Zpd.FZPDM2.OrbitDeg4M9.w4permC_w4perm, sgn4_w4perm]
  fin_cases t <;> rfl

lemma sgnF_rep (t : Fin 10) :
    sgnF F (repG t).1 = if muSign t = 1 then (1 : F) else -1 := by
  unfold sgnF
  rw [sgn4_rep]

def eFun0 : Fin 24 → Fin 24 × Fin 1 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0)]
def eInvArr0 : Fin 24 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def eInvFun0 (x : Fin 24 × Fin 1) : Fin 24 :=
  eInvArr0 (finCongr (by norm_num : 24 * 1 = 24) (finProdFinEquiv x))
lemma eFun0_left : ∀ x : Fin 24, eInvFun0 (eFun0 x) = x := of_decide_eq_true rfl
lemma eFun0_injective : Function.Injective eFun0 := by
  intro x y h
  have hx := eFun0_left x
  have hy := eFun0_left y
  have := congrArg eInvFun0 h
  simpa [hx, hy] using this
noncomputable def eEquiv0 : Fin 24 ≃ Fin 24 × Fin 1 :=
  Equiv.ofBijective eFun0 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun0_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj0 : ∀ i : Fin 24,
    eFun0 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 0)).symm i) =
      prodPerm 24 (finRotate 1) (eFun0 i) := of_decide_eq_true rfl

def eFun1 : Fin 24 → Fin 12 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (5, 1), (9, 0), (3, 1), (10, 0), (9, 1), (11, 0), (4, 1), (7, 1), (1, 1), (11, 1), (8, 1), (10, 1), (2, 1), (6, 1), (0, 1)]
def eInvArr1 : Fin 24 → Fin 24 := ![0, 23, 1, 17, 2, 21, 3, 11, 4, 15, 5, 9, 6, 22, 7, 16, 8, 19, 10, 13, 12, 20, 14, 18]
def eInvFun1 (x : Fin 12 × Fin 2) : Fin 24 :=
  eInvArr1 (finCongr (by norm_num : 12 * 2 = 24) (finProdFinEquiv x))
lemma eFun1_left : ∀ x : Fin 24, eInvFun1 (eFun1 x) = x := of_decide_eq_true rfl
lemma eFun1_injective : Function.Injective eFun1 := by
  intro x y h
  have hx := eFun1_left x
  have hy := eFun1_left y
  have := congrArg eInvFun1 h
  simpa [hx, hy] using this
noncomputable def eEquiv1 : Fin 24 ≃ Fin 12 × Fin 2 :=
  Equiv.ofBijective eFun1 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun1_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj1 : ∀ i : Fin 24,
    eFun1 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 1)).symm i) =
      prodPerm 12 (finRotate 2) (eFun1 i) := of_decide_eq_true rfl

def eFun2 : Fin 24 → Fin 12 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 0), (7, 0), (6, 1), (7, 1), (8, 0), (8, 1), (9, 0), (10, 0), (9, 1), (10, 1), (11, 0), (11, 1)]
def eInvArr2 : Fin 24 → Fin 24 := ![0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11, 12, 14, 13, 15, 16, 17, 18, 20, 19, 21, 22, 23]
def eInvFun2 (x : Fin 12 × Fin 2) : Fin 24 :=
  eInvArr2 (finCongr (by norm_num : 12 * 2 = 24) (finProdFinEquiv x))
lemma eFun2_left : ∀ x : Fin 24, eInvFun2 (eFun2 x) = x := of_decide_eq_true rfl
lemma eFun2_injective : Function.Injective eFun2 := by
  intro x y h
  have hx := eFun2_left x
  have hy := eFun2_left y
  have := congrArg eInvFun2 h
  simpa [hx, hy] using this
noncomputable def eEquiv2 : Fin 24 ≃ Fin 12 × Fin 2 :=
  Equiv.ofBijective eFun2 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun2_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj2 : ∀ i : Fin 24,
    eFun2 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 2)).symm i) =
      prodPerm 12 (finRotate 2) (eFun2 i) := of_decide_eq_true rfl

def eFun3 : Fin 24 → Fin 12 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 1), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (8, 1), (10, 0), (4, 1), (11, 0), (9, 1), (1, 1), (6, 1), (10, 1), (2, 1), (11, 1), (7, 1), (0, 1), (5, 1)]
def eInvArr3 : Fin 24 → Fin 24 := ![0, 22, 1, 16, 2, 19, 3, 5, 4, 13, 6, 23, 7, 17, 8, 21, 9, 11, 10, 15, 12, 18, 14, 20]
def eInvFun3 (x : Fin 12 × Fin 2) : Fin 24 :=
  eInvArr3 (finCongr (by norm_num : 12 * 2 = 24) (finProdFinEquiv x))
lemma eFun3_left : ∀ x : Fin 24, eInvFun3 (eFun3 x) = x := of_decide_eq_true rfl
lemma eFun3_injective : Function.Injective eFun3 := by
  intro x y h
  have hx := eFun3_left x
  have hy := eFun3_left y
  have := congrArg eInvFun3 h
  simpa [hx, hy] using this
noncomputable def eEquiv3 : Fin 24 ≃ Fin 12 × Fin 2 :=
  Equiv.ofBijective eFun3 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun3_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj3 : ∀ i : Fin 24,
    eFun3 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 3)).symm i) =
      prodPerm 12 (finRotate 2) (eFun3 i) := of_decide_eq_true rfl

def eFun4 : Fin 24 → Fin 12 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (1, 1), (0, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (8, 1), (9, 1), (6, 1), (7, 1), (11, 1), (10, 1)]
def eInvArr4 : Fin 24 → Fin 24 := ![0, 7, 1, 6, 2, 10, 3, 11, 4, 8, 5, 9, 12, 20, 13, 21, 14, 18, 15, 19, 16, 23, 17, 22]
def eInvFun4 (x : Fin 12 × Fin 2) : Fin 24 :=
  eInvArr4 (finCongr (by norm_num : 12 * 2 = 24) (finProdFinEquiv x))
lemma eFun4_left : ∀ x : Fin 24, eInvFun4 (eFun4 x) = x := of_decide_eq_true rfl
lemma eFun4_injective : Function.Injective eFun4 := by
  intro x y h
  have hx := eFun4_left x
  have hy := eFun4_left y
  have := congrArg eInvFun4 h
  simpa [hx, hy] using this
noncomputable def eEquiv4 : Fin 24 ≃ Fin 12 × Fin 2 :=
  Equiv.ofBijective eFun4 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun4_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj4 : ∀ i : Fin 24,
    eFun4 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 4)).symm i) =
      prodPerm 12 (finRotate 2) (eFun4 i) := of_decide_eq_true rfl

def eFun5 : Fin 24 → Fin 8 × (Fin 1 ⊕ Fin 2) := ![(0, Sum.inr (0 : Fin 2)), (1, Sum.inr (0 : Fin 2)), (2, Sum.inr (0 : Fin 2)), (0, Sum.inl (0 : Fin 1)), (3, Sum.inr (0 : Fin 2)), (1, Sum.inl (0 : Fin 1)), (4, Sum.inr (0 : Fin 2)), (5, Sum.inr (0 : Fin 2)), (6, Sum.inr (0 : Fin 2)), (2, Sum.inl (0 : Fin 1)), (7, Sum.inr (0 : Fin 2)), (3, Sum.inl (0 : Fin 1)), (4, Sum.inl (0 : Fin 1)), (2, Sum.inr (1 : Fin 2)), (5, Sum.inl (0 : Fin 1)), (6, Sum.inr (1 : Fin 2)), (0, Sum.inr (1 : Fin 2)), (4, Sum.inr (1 : Fin 2)), (6, Sum.inl (0 : Fin 1)), (3, Sum.inr (1 : Fin 2)), (7, Sum.inl (0 : Fin 1)), (7, Sum.inr (1 : Fin 2)), (1, Sum.inr (1 : Fin 2)), (5, Sum.inr (1 : Fin 2))]
def eInvArr5 : Fin 24 → Fin 24 := ![3, 0, 16, 5, 1, 22, 9, 2, 13, 11, 4, 19, 12, 6, 17, 14, 7, 23, 18, 8, 15, 20, 10, 21]
def eInvFun5 (x : Fin 8 × (Fin 1 ⊕ Fin 2)) : Fin 24 :=
  eInvArr5 (finCongr (by norm_num : 8 * 3 = 24)
    (finProdFinEquiv (x.1, finSumFinEquiv x.2)))
lemma eFun5_left : ∀ x : Fin 24, eInvFun5 (eFun5 x) = x := of_decide_eq_true rfl
lemma eFun5_injective : Function.Injective eFun5 := by
  intro x y h
  have hx := eFun5_left x
  have hy := eFun5_left y
  have := congrArg eInvFun5 h
  simpa [hx, hy] using this
noncomputable def eEquiv5 : Fin 24 ≃ Fin 8 × (Fin 1 ⊕ Fin 2) :=
  Equiv.ofBijective eFun5 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun5_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin])
lemma eConj5 : ∀ i : Fin 24,
    eFun5 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 5)).symm i) =
      prodPerm 8 (sumPerm (finRotate 1) (finRotate 2)) (eFun5 i) := of_decide_eq_true rfl

def eFun6 : Fin 24 → Fin 8 × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (2, 2), (3, 2), (0, 2), (1, 2), (5, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 0), (7, 0), (7, 2), (6, 2), (6, 1), (7, 1)]
def eInvArr6 : Fin 24 → Fin 24 := ![0, 12, 8, 1, 13, 9, 2, 14, 6, 3, 15, 7, 4, 16, 11, 5, 17, 10, 18, 22, 21, 19, 23, 20]
def eInvFun6 (x : Fin 8 × Fin 3) : Fin 24 :=
  eInvArr6 (finCongr (by norm_num : 8 * 3 = 24) (finProdFinEquiv x))
lemma eFun6_left : ∀ x : Fin 24, eInvFun6 (eFun6 x) = x := of_decide_eq_true rfl
lemma eFun6_injective : Function.Injective eFun6 := by
  intro x y h
  have hx := eFun6_left x
  have hy := eFun6_left y
  have := congrArg eInvFun6 h
  simpa [hx, hy] using this
noncomputable def eEquiv6 : Fin 24 ≃ Fin 8 × Fin 3 :=
  Equiv.ofBijective eFun6 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun6_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj6 : ∀ i : Fin 24,
    eFun6 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 6)).symm i) =
      prodPerm 8 (finRotate 3) (eFun6 i) := of_decide_eq_true rfl

def eFun7 : Fin 24 → Fin 4 × Fin 6 := ![(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (1, 5), (2, 2), (3, 2), (0, 2), (1, 2), (1, 1), (3, 3), (0, 4), (1, 4), (2, 4), (3, 4), (3, 5), (1, 3), (2, 1), (0, 5), (0, 1), (2, 3), (2, 5), (0, 3)]
def eInvArr7 : Fin 24 → Fin 24 := ![0, 20, 8, 23, 12, 19, 1, 10, 9, 17, 13, 5, 2, 18, 6, 21, 14, 22, 3, 4, 7, 11, 15, 16]
def eInvFun7 (x : Fin 4 × Fin 6) : Fin 24 :=
  eInvArr7 (finCongr (by norm_num : 4 * 6 = 24) (finProdFinEquiv x))
lemma eFun7_left : ∀ x : Fin 24, eInvFun7 (eFun7 x) = x := of_decide_eq_true rfl
lemma eFun7_injective : Function.Injective eFun7 := by
  intro x y h
  have hx := eFun7_left x
  have hy := eFun7_left y
  have := congrArg eInvFun7 h
  simpa [hx, hy] using this
noncomputable def eEquiv7 : Fin 24 ≃ Fin 4 × Fin 6 :=
  Equiv.ofBijective eFun7 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun7_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj7 : ∀ i : Fin 24,
    eFun7 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 7)).symm i) =
      prodPerm 4 (finRotate 6) (eFun7 i) := of_decide_eq_true rfl

def eFun8 : Fin 24 → Fin 6 × Fin 4 := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (4, 3), (5, 3), (1, 3), (0, 3), (3, 3), (2, 3), (3, 2), (2, 2), (5, 2), (4, 2), (0, 2), (1, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]
def eInvArr8 : Fin 24 → Fin 24 := ![0, 18, 16, 9, 1, 19, 17, 8, 2, 20, 13, 11, 3, 21, 12, 10, 4, 22, 15, 6, 5, 23, 14, 7]
def eInvFun8 (x : Fin 6 × Fin 4) : Fin 24 :=
  eInvArr8 (finCongr (by norm_num : 6 * 4 = 24) (finProdFinEquiv x))
lemma eFun8_left : ∀ x : Fin 24, eInvFun8 (eFun8 x) = x := of_decide_eq_true rfl
lemma eFun8_injective : Function.Injective eFun8 := by
  intro x y h
  have hx := eFun8_left x
  have hy := eFun8_left y
  have := congrArg eInvFun8 h
  simpa [hx, hy] using this
noncomputable def eEquiv8 : Fin 24 ≃ Fin 6 × Fin 4 :=
  Equiv.ofBijective eFun8 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun8_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj8 : ∀ i : Fin 24,
    eFun8 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 8)).symm i) =
      prodPerm 6 (finRotate 4) (eFun8 i) := of_decide_eq_true rfl

def eFun9 : Fin 24 → Fin 6 × Fin 4 := ![(0, 0), (1, 0), (2, 0), (2, 3), (3, 0), (0, 3), (3, 1), (4, 0), (1, 1), (4, 1), (5, 0), (5, 1), (2, 1), (2, 2), (0, 1), (3, 2), (0, 2), (1, 2), (4, 3), (1, 3), (5, 3), (5, 2), (3, 3), (4, 2)]
def eInvArr9 : Fin 24 → Fin 24 := ![0, 14, 16, 5, 1, 8, 17, 19, 2, 12, 13, 3, 4, 6, 15, 22, 7, 9, 23, 18, 10, 11, 21, 20]
def eInvFun9 (x : Fin 6 × Fin 4) : Fin 24 :=
  eInvArr9 (finCongr (by norm_num : 6 * 4 = 24) (finProdFinEquiv x))
lemma eFun9_left : ∀ x : Fin 24, eInvFun9 (eFun9 x) = x := of_decide_eq_true rfl
lemma eFun9_injective : Function.Injective eFun9 := by
  intro x y h
  have hx := eFun9_left x
  have hy := eFun9_left y
  have := congrArg eInvFun9 h
  simpa [hx, hy] using this
noncomputable def eEquiv9 : Fin 24 ≃ Fin 6 × Fin 4 :=
  Equiv.ofBijective eFun9 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨eFun9_injective, ?_⟩
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
lemma eConj9 : ∀ i : Fin 24,
    eFun9 ((Zpd.FZPDM2.OrbitDeg4M9.g4IdxComp (repG 9)).symm i) =
      prodPerm 6 (finRotate 4) (eFun9 i) := of_decide_eq_true rfl


lemma conj_table_aux (j : Fin 24) (b : Bool) :
    gOf (conjJ j b) (conjB j b) * repG (typeIdx j b) *
      (gOf (conjJ j b) (conjB j b))⁻¹ = gOf j b := by
  fin_cases j <;> cases b <;> ext x <;> fin_cases x <;> rfl


lemma quotDim_rep_0 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 0))
      (s4Coeff F) (sgnF F (repG 0).1) c (permLM_s4_eigen (repG 0)))) =
      if c = sgnF F (repG 0).1 then
        24 - 1 + (if ((1 : ℕ) : F) = 0 then 1 else 0)
      else 24 * (if c ^ 1 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 0).1
  let y : Fin 24 × Fin 1 → F := reindexBetween (F := F) (eEquiv0) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 0)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 0)) (s4Coeff F) =
      sgnF F (repG 0).1 • s4Coeff F
    exact permLM_s4_eigen (repG 0)
  have h0 : subMap (g4IdxEquiv (repG 0)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 0)) (sgnF F (repG 0).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 0)
  have hy_sub : subMap (prodPerm 24 (finRotate 1)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv0) (g4IdxEquiv (repG 0))
      (prodPerm 24 (finRotate 1)) eConj0 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 24 (finRotate 1)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv0).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 1 = 1 := by
    unfold μ
    have hm : muSign 0 = 1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 24 0 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 0)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 24 (finRotate 1)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv0) (g4IdxEquiv (repG 0))
      (prodPerm 24 (finRotate 1)) eConj0 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 0)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 24 (finRotate 1)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv0) (g4IdxEquiv (repG 0))
      (prodPerm 24 (finRotate 1)) eConj0 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 0))
      (prodPerm 24 (finRotate 1)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_1 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 1))
      (s4Coeff F) (sgnF F (repG 1).1) c (permLM_s4_eigen (repG 1)))) =
      if c = sgnF F (repG 1).1 then
        12 - 1 + (if ((2 : ℕ) : F) = 0 then 1 else 0)
      else 12 * (if c ^ 2 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 1).1
  let y : Fin 12 × Fin 2 → F := reindexBetween (F := F) (eEquiv1) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 1)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 1)) (s4Coeff F) =
      sgnF F (repG 1).1 • s4Coeff F
    exact permLM_s4_eigen (repG 1)
  have h0 : subMap (g4IdxEquiv (repG 1)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 1)) (sgnF F (repG 1).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 1)
  have hy_sub : subMap (prodPerm 12 (finRotate 2)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv1) (g4IdxEquiv (repG 1))
      (prodPerm 12 (finRotate 2)) eConj1 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 12 (finRotate 2)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv1).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 2 = 1 := by
    unfold μ
    have hm : muSign 1 = 1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 12 1 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 1)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 12 (finRotate 2)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv1) (g4IdxEquiv (repG 1))
      (prodPerm 12 (finRotate 2)) eConj1 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 1)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 12 (finRotate 2)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv1) (g4IdxEquiv (repG 1))
      (prodPerm 12 (finRotate 2)) eConj1 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 1))
      (prodPerm 12 (finRotate 2)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_2 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 2))
      (s4Coeff F) (sgnF F (repG 2).1) c (permLM_s4_eigen (repG 2)))) =
      if c = sgnF F (repG 2).1 then
        12 - 1 + (if ((2 : ℕ) : F) = 0 then 1 else 0)
      else 12 * (if c ^ 2 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 2).1
  let y : Fin 12 × Fin 2 → F := reindexBetween (F := F) (eEquiv2) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 2)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 2)) (s4Coeff F) =
      sgnF F (repG 2).1 • s4Coeff F
    exact permLM_s4_eigen (repG 2)
  have h0 : subMap (g4IdxEquiv (repG 2)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 2)) (sgnF F (repG 2).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 2)
  have hy_sub : subMap (prodPerm 12 (finRotate 2)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv2) (g4IdxEquiv (repG 2))
      (prodPerm 12 (finRotate 2)) eConj2 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 12 (finRotate 2)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv2).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 2 = 1 := by
    unfold μ
    have hm : muSign 2 = -1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 12 1 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 2)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 12 (finRotate 2)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv2) (g4IdxEquiv (repG 2))
      (prodPerm 12 (finRotate 2)) eConj2 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 2)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 12 (finRotate 2)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv2) (g4IdxEquiv (repG 2))
      (prodPerm 12 (finRotate 2)) eConj2 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 2))
      (prodPerm 12 (finRotate 2)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_3 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 3))
      (s4Coeff F) (sgnF F (repG 3).1) c (permLM_s4_eigen (repG 3)))) =
      if c = sgnF F (repG 3).1 then
        12 - 1 + (if ((2 : ℕ) : F) = 0 then 1 else 0)
      else 12 * (if c ^ 2 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 3).1
  let y : Fin 12 × Fin 2 → F := reindexBetween (F := F) (eEquiv3) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 3)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 3)) (s4Coeff F) =
      sgnF F (repG 3).1 • s4Coeff F
    exact permLM_s4_eigen (repG 3)
  have h0 : subMap (g4IdxEquiv (repG 3)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 3)) (sgnF F (repG 3).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 3)
  have hy_sub : subMap (prodPerm 12 (finRotate 2)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv3) (g4IdxEquiv (repG 3))
      (prodPerm 12 (finRotate 2)) eConj3 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 12 (finRotate 2)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv3).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 2 = 1 := by
    unfold μ
    have hm : muSign 3 = -1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 12 1 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 3)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 12 (finRotate 2)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv3) (g4IdxEquiv (repG 3))
      (prodPerm 12 (finRotate 2)) eConj3 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 3)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 12 (finRotate 2)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv3) (g4IdxEquiv (repG 3))
      (prodPerm 12 (finRotate 2)) eConj3 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 3))
      (prodPerm 12 (finRotate 2)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_4 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 4))
      (s4Coeff F) (sgnF F (repG 4).1) c (permLM_s4_eigen (repG 4)))) =
      if c = sgnF F (repG 4).1 then
        12 - 1 + (if ((2 : ℕ) : F) = 0 then 1 else 0)
      else 12 * (if c ^ 2 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 4).1
  let y : Fin 12 × Fin 2 → F := reindexBetween (F := F) (eEquiv4) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 4)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 4)) (s4Coeff F) =
      sgnF F (repG 4).1 • s4Coeff F
    exact permLM_s4_eigen (repG 4)
  have h0 : subMap (g4IdxEquiv (repG 4)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 4)) (sgnF F (repG 4).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 4)
  have hy_sub : subMap (prodPerm 12 (finRotate 2)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv4) (g4IdxEquiv (repG 4))
      (prodPerm 12 (finRotate 2)) eConj4 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 12 (finRotate 2)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv4).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 2 = 1 := by
    unfold μ
    have hm : muSign 4 = 1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 12 1 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 4)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 12 (finRotate 2)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv4) (g4IdxEquiv (repG 4))
      (prodPerm 12 (finRotate 2)) eConj4 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 4)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 12 (finRotate 2)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv4) (g4IdxEquiv (repG 4))
      (prodPerm 12 (finRotate 2)) eConj4 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 4))
      (prodPerm 12 (finRotate 2)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_6 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 6))
      (s4Coeff F) (sgnF F (repG 6).1) c (permLM_s4_eigen (repG 6)))) =
      if c = sgnF F (repG 6).1 then
        8 - 1 + (if ((3 : ℕ) : F) = 0 then 1 else 0)
      else 8 * (if c ^ 3 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 6).1
  let y : Fin 8 × Fin 3 → F := reindexBetween (F := F) (eEquiv6) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 6)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 6)) (s4Coeff F) =
      sgnF F (repG 6).1 • s4Coeff F
    exact permLM_s4_eigen (repG 6)
  have h0 : subMap (g4IdxEquiv (repG 6)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 6)) (sgnF F (repG 6).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 6)
  have hy_sub : subMap (prodPerm 8 (finRotate 3)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv6) (g4IdxEquiv (repG 6))
      (prodPerm 8 (finRotate 3)) eConj6 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 8 (finRotate 3)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv6).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 3 = 1 := by
    unfold μ
    have hm : muSign 6 = 1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 8 2 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 6)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 8 (finRotate 3)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv6) (g4IdxEquiv (repG 6))
      (prodPerm 8 (finRotate 3)) eConj6 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 6)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 8 (finRotate 3)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv6) (g4IdxEquiv (repG 6))
      (prodPerm 8 (finRotate 3)) eConj6 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 6))
      (prodPerm 8 (finRotate 3)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_7 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 7))
      (s4Coeff F) (sgnF F (repG 7).1) c (permLM_s4_eigen (repG 7)))) =
      if c = sgnF F (repG 7).1 then
        4 - 1 + (if ((6 : ℕ) : F) = 0 then 1 else 0)
      else 4 * (if c ^ 6 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 7).1
  let y : Fin 4 × Fin 6 → F := reindexBetween (F := F) (eEquiv7) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 7)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 7)) (s4Coeff F) =
      sgnF F (repG 7).1 • s4Coeff F
    exact permLM_s4_eigen (repG 7)
  have h0 : subMap (g4IdxEquiv (repG 7)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 7)) (sgnF F (repG 7).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 7)
  have hy_sub : subMap (prodPerm 4 (finRotate 6)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv7) (g4IdxEquiv (repG 7))
      (prodPerm 4 (finRotate 6)) eConj7 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 4 (finRotate 6)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv7).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 6 = 1 := by
    unfold μ
    have hm : muSign 7 = 1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 4 5 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 7)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 4 (finRotate 6)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv7) (g4IdxEquiv (repG 7))
      (prodPerm 4 (finRotate 6)) eConj7 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 7)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 4 (finRotate 6)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv7) (g4IdxEquiv (repG 7))
      (prodPerm 4 (finRotate 6)) eConj7 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 7))
      (prodPerm 4 (finRotate 6)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_8 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 8))
      (s4Coeff F) (sgnF F (repG 8).1) c (permLM_s4_eigen (repG 8)))) =
      if c = sgnF F (repG 8).1 then
        6 - 1 + (if ((4 : ℕ) : F) = 0 then 1 else 0)
      else 6 * (if c ^ 4 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 8).1
  let y : Fin 6 × Fin 4 → F := reindexBetween (F := F) (eEquiv8) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 8)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 8)) (s4Coeff F) =
      sgnF F (repG 8).1 • s4Coeff F
    exact permLM_s4_eigen (repG 8)
  have h0 : subMap (g4IdxEquiv (repG 8)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 8)) (sgnF F (repG 8).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 8)
  have hy_sub : subMap (prodPerm 6 (finRotate 4)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv8) (g4IdxEquiv (repG 8))
      (prodPerm 6 (finRotate 4)) eConj8 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 6 (finRotate 4)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv8).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 4 = 1 := by
    unfold μ
    have hm : muSign 8 = -1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 6 3 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 8)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 6 (finRotate 4)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv8) (g4IdxEquiv (repG 8))
      (prodPerm 6 (finRotate 4)) eConj8 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 8)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 6 (finRotate 4)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv8) (g4IdxEquiv (repG 8))
      (prodPerm 6 (finRotate 4)) eConj8 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 8))
      (prodPerm 6 (finRotate 4)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_9 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 9))
      (s4Coeff F) (sgnF F (repG 9).1) c (permLM_s4_eigen (repG 9)))) =
      if c = sgnF F (repG 9).1 then
        6 - 1 + (if ((4 : ℕ) : F) = 0 then 1 else 0)
      else 6 * (if c ^ 4 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 9).1
  let y : Fin 6 × Fin 4 → F := reindexBetween (F := F) (eEquiv9) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 9)) (s4Coeff F) = μ • s4Coeff F := by
    change permLM (g4IdxEquiv (repG 9)) (s4Coeff F) =
      sgnF F (repG 9).1 • s4Coeff F
    exact permLM_s4_eigen (repG 9)
  have h0 : subMap (g4IdxEquiv (repG 9)) μ (s4Coeff F) = 0 := by
    change subMap (g4IdxEquiv (repG 9)) (sgnF F (repG 9).1) (s4Coeff F) = 0
    exact subMap_s4_eigen (repG 9)
  have hy_sub : subMap (prodPerm 6 (finRotate 4)) μ y = 0 := by
    have h := reindex_subMap_between (eEquiv9) (g4IdxEquiv (repG 9))
      (prodPerm 6 (finRotate 4)) eConj9 μ (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 6 (finRotate 4)) y = μ • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv9).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, 0) (congrFun hzero _)
  have hμpow : μ ^ 4 = 1 := by
    unfold μ
    have hm : muSign 9 = -1 := rfl
    rw [sgnF_rep, hm]
    norm_num
  have htrans := finrank_ker_quotMap_prodUniform 6 3 (by norm_num) y μ hy_ne hy_eig hμpow hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 9)) c)) =
      Module.finrank F (LinearMap.ker (subMap (prodPerm 6 (finRotate 4)) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv9) (g4IdxEquiv (repG 9))
      (prodPerm 6 (finRotate 4)) eConj9 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 9)) μ) ↔
      y ∈ LinearMap.range (subMap (prodPerm 6 (finRotate 4)) μ) := by
    exact range_subMap_conj_between_iff (eEquiv9) (g4IdxEquiv (repG 9))
      (prodPerm 6 (finRotate 4)) eConj9 μ (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 9))
      (prodPerm 6 (finRotate 4)) (s4Coeff F) y μ μ s4Coeff_ne_zero hy_ne
      hμrep hy_eig rfl c (hD c) hrange
  rw [hEq, htrans]


lemma quotDim_rep_5 (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG 5))
      (s4Coeff F) (sgnF F (repG 5).1) c (permLM_s4_eigen (repG 5)))) =
      if c = 1 then 15 else 8 * (if c ^ 2 = 1 then 1 else 0) := by
  let μ : F := sgnF F (repG 5).1
  have hμval : μ = 1 := by
    unfold μ
    rw [sgnF_rep (F := F)]
    rfl
  let y : Fin 8 × (Fin 1 ⊕ Fin 2) → F := reindexBetween (F := F) (eEquiv5) (s4Coeff F)
  have hμrep : permLM (g4IdxEquiv (repG 5)) (s4Coeff F) = (1 : F) • s4Coeff F := by
    have h := permLM_s4_eigen (F := F) (repG 5)
    rw [show sgnF F (repG 5).1 = (1 : F) from hμval] at h
    exact h
  have h0 : subMap (g4IdxEquiv (repG 5)) 1 (s4Coeff F) = 0 := by
    rw [subMap_apply, hμrep, sub_self]
  have hy_sub : subMap (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) (1 : F) y = 0 := by
    have h := reindex_subMap_between (eEquiv5) (g4IdxEquiv (repG 5))
      (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) eConj5 1 (s4Coeff F)
    rw [h0, map_zero] at h
    exact h.symm
  have hy_eig : permLM (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) y = (1 : F) • y := by
    have h := hy_sub
    rw [subMap_apply] at h
    exact sub_eq_zero.mp h
  have hy_entry : ∀ x, y x ≠ 0 := by
    intro x
    change s4Coeff F ((eEquiv5).symm x) ≠ 0
    exact s4Coeff_entry_ne_zero _
  have hy_ne : y ≠ 0 := by
    intro hzero
    exact hy_entry (⟨0, by norm_num⟩, Sum.inl 0) (congrFun hzero _)
  have htrans := finrank_ker_quotMap_prodMixed 8 (by norm_num) y hy_ne hy_eig hy_entry c
  have hD : ∀ c : F, Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (repG 5)) c)) =
      Module.finrank F (LinearMap.ker (subMap
        (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) c)) := by
    intro c
    exact finrank_ker_subMap_conj_between (eEquiv5) (g4IdxEquiv (repG 5))
      (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) eConj5 c
  have hrange : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (repG 5)) (1 : F)) ↔
      y ∈ LinearMap.range
        (subMap (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) (1 : F)) := by
    exact range_subMap_conj_between_iff (eEquiv5) (g4IdxEquiv (repG 5))
      (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) eConj5 1 (s4Coeff F)
  have hEq := quotDim_eq_of_transfer (g4IdxEquiv (repG 5))
      (prodPerm 8 (sumPerm (finRotate 1) (finRotate 2))) (s4Coeff F) y (1 : F) (1 : F)
      s4Coeff_ne_zero hy_ne hμrep hy_eig rfl c (hD c) hrange
  have hQ : quotMap (g4IdxEquiv (repG 5)) (s4Coeff F)
      (sgnF F (repG 5).1) c (permLM_s4_eigen (repG 5)) =
      quotMap (g4IdxEquiv (repG 5)) (s4Coeff F) (1 : F) c hμrep := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (lineSub (s4Coeff F)) x
    rw [Submodule.mkQ_apply, quotMap_apply, quotMap_apply]
  rw [hQ, hEq, htrans]


/-! ## Group-conjugacy transfer for all 48 group elements -/

lemma g4IdxEquiv_inv (k : G4Paper) :
    (g4IdxEquiv k)⁻¹ = g4IdxEquiv k⁻¹ := by
  have h := g4IdxEquiv_mul k⁻¹ k
  rw [inv_mul_cancel, g4IdxEquiv_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm).symm

lemma reindexBetween_tauInv_s4 (k : G4Paper) :
    reindexBetween (F := F) (g4IdxEquiv k⁻¹) (s4Coeff F) =
      sgnF F k.1 • s4Coeff F := by
  funext i
  change s4Coeff F ((g4IdxEquiv k⁻¹).symm i) = sgnF F k.1 * s4Coeff F i
  have hmul : (g4IdxEquiv k⁻¹) * (g4IdxEquiv k) = 1 := by
    have h := g4IdxEquiv_mul k k⁻¹
    rw [mul_inv_cancel, g4IdxEquiv_one] at h
    exact h.symm
  have happ : (g4IdxEquiv k⁻¹) (g4IdxEquiv k i) = i := by
    have h := congrArg (fun e : Equiv.Perm (Fin 24) => e i) hmul
    simpa [Equiv.Perm.mul_apply] using h
  have hsymm : (g4IdxEquiv k⁻¹).symm i = g4IdxEquiv k i := by
    have h := congrArg (g4IdxEquiv k⁻¹).symm happ
    simpa using h.symm
  rw [hsymm]
  have h := congrFun (s4Coeff_actG4 (F := F) k) i
  change actG4 k (s4Coeff F) i = (sgnF F k.1 • s4Coeff F) i at h
  change s4Coeff F (g4IdxEquiv k i) = sgnF F k.1 * s4Coeff F i
  exact h

lemma sgnF_conj_eq (k rep : G4Paper) :
    sgnF F (k * rep * k⁻¹).1 = sgnF F rep.1 := by
  change sgnF F (k.1 * rep.1 * k.1⁻¹) = sgnF F rep.1
  rw [sgnF_mul, sgnF_mul, sgnF_inv]
  calc (sgnF F k.1 * sgnF F rep.1) * sgnF F k.1 =
      sgnF F rep.1 * (sgnF F k.1 * sgnF F k.1) := by ring
    _ = sgnF F rep.1 := by rw [sgnF_sq, mul_one]

lemma g4IdxEquiv_hconj_of_conj (k rep g : G4Paper) (hk : k * rep * k⁻¹ = g) :
    ∀ i, g4IdxEquiv k⁻¹ (g4IdxEquiv rep i) =
      g4IdxEquiv g (g4IdxEquiv k⁻¹ i) := by
  have hτ : g4IdxEquiv g =
      (g4IdxEquiv k⁻¹) * (g4IdxEquiv rep) * (g4IdxEquiv k) := by
    rw [← hk, g4IdxEquiv_mul (k * rep) k⁻¹, g4IdxEquiv_mul k rep,
      mul_assoc]
  have hinv : (g4IdxEquiv k)⁻¹ = g4IdxEquiv k⁻¹ := g4IdxEquiv_inv k
  have hmul : (g4IdxEquiv k⁻¹) * (g4IdxEquiv rep) =
      (g4IdxEquiv g) * (g4IdxEquiv k⁻¹) := by
    calc
      (g4IdxEquiv k⁻¹) * (g4IdxEquiv rep) =
          ((g4IdxEquiv k⁻¹) * (g4IdxEquiv rep) * (g4IdxEquiv k)) *
            (g4IdxEquiv k)⁻¹ := by group
      _ = (g4IdxEquiv g) * (g4IdxEquiv k)⁻¹ := by rw [← hτ]
      _ = (g4IdxEquiv g) * (g4IdxEquiv k⁻¹) := by rw [hinv]
  intro i
  have h := congrArg (fun e : Equiv.Perm (Fin 24) => e i) hmul
  simpa [Equiv.Perm.mul_apply] using h

lemma fullKer_g_eq_rep (j : Fin 24) (b : Bool) (c : F) :
    Module.finrank F (LinearMap.ker (subMap (g4IdxEquiv (gOf j b)) c)) =
      Module.finrank F (LinearMap.ker
        (subMap (g4IdxEquiv (repG (typeIdx j b))) c)) := by
  let k : G4Paper := gOf (conjJ j b) (conjB j b)
  let rep : G4Paper := repG (typeIdx j b)
  have hk : k * rep * k⁻¹ = gOf j b := conj_table_aux j b
  have hconj := g4IdxEquiv_hconj_of_conj k rep (gOf j b) hk
  have h := finrank_ker_subMap_conj (g4IdxEquiv k⁻¹)
    (g4IdxEquiv rep) (g4IdxEquiv (gOf j b)) hconj c
  exact h.symm

lemma mu_eq_g_rep (j : Fin 24) (b : Bool) :
    sgnF F (gOf j b).1 = sgnF F (repG (typeIdx j b)).1 := by
  let k : G4Paper := gOf (conjJ j b) (conjB j b)
  let rep : G4Paper := repG (typeIdx j b)
  have hk : k * rep * k⁻¹ = gOf j b := conj_table_aux j b
  have hs := sgnF_conj_eq (F := F) k rep
  change sgnF F (gOf j b).1 = sgnF F rep.1
  rw [← hk]
  exact hs

lemma range_g_iff_rep (j : Fin 24) (b : Bool) :
    s4Coeff F ∈ LinearMap.range
        (subMap (g4IdxEquiv (gOf j b)) (sgnF F (gOf j b).1)) ↔
      s4Coeff F ∈ LinearMap.range
        (subMap (g4IdxEquiv (repG (typeIdx j b))) (sgnF F (repG (typeIdx j b)).1)) := by
  let k : G4Paper := gOf (conjJ j b) (conjB j b)
  let rep : G4Paper := repG (typeIdx j b)
  let μ : F := sgnF F (gOf j b).1
  have hk : k * rep * k⁻¹ = gOf j b := conj_table_aux j b
  have hconj := g4IdxEquiv_hconj_of_conj k rep (gOf j b) hk
  have hμeq : μ = sgnF F rep.1 := by
    dsimp only [μ, rep]
    rw [← hk]
    exact sgnF_conj_eq (F := F) k (repG (typeIdx j b))
  have hrange := range_subMap_conj_between_iff (g4IdxEquiv k⁻¹)
    (g4IdxEquiv rep) (g4IdxEquiv (gOf j b)) hconj μ (s4Coeff F)
  have hre := reindexBetween_tauInv_s4 (F := F) k
  have hscal : reindexBetween (F := F) (g4IdxEquiv k⁻¹) (s4Coeff F) ∈
      LinearMap.range (subMap (g4IdxEquiv (gOf j b)) μ) ↔
      s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (gOf j b)) μ) := by
    rw [hre]
    exact range_smul_iff (subMap (g4IdxEquiv (gOf j b)) μ) (sgnF_ne_zero (F := F) k.1) _
  have h1 : s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv (gOf j b)) μ) ↔
      s4Coeff F ∈ LinearMap.range (subMap (g4IdxEquiv rep) μ) := by
    rw [← hscal]
    exact hrange.symm
  rw [show sgnF F (gOf j b).1 = μ from rfl,
    show sgnF F (repG (typeIdx j b)).1 = μ from hμeq.symm]
  exact h1

lemma quotDim_g_eq_rep (j : Fin 24) (b : Bool) (c : F) :
    Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (gOf j b))
      (s4Coeff F) (sgnF F (gOf j b).1) c (permLM_s4_eigen (gOf j b)))) =
      Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv (repG (typeIdx j b)))
        (s4Coeff F) (sgnF F (repG (typeIdx j b)).1) c
        (permLM_s4_eigen (repG (typeIdx j b))))) := by
  exact quotDim_eq_of_transfer (g4IdxEquiv (gOf j b))
    (g4IdxEquiv (repG (typeIdx j b))) (s4Coeff F) (s4Coeff F)
    (sgnF F (gOf j b).1) (sgnF F (repG (typeIdx j b)).1)
    s4Coeff_ne_zero s4Coeff_ne_zero (permLM_s4_eigen (gOf j b))
    (permLM_s4_eigen (repG (typeIdx j b))) (mu_eq_g_rep j b) c
    (fullKer_g_eq_rep j b c) (range_g_iff_rep j b)

/-! ## Bridge from `fixedCardComp` to quotient-kernel dimension -/

lemma N4_coord_zero (v : Zpd.FZPDM2.OrbitDeg4M9.N4 F) : v.1 0 = 0 := v.2

noncomputable def Wsub (g : G4Paper) (c : F) : Submodule F (P4c F) :=
  (Zpd.FZPDM2.OrbitDeg4M9.N4 F) ⊓
    (lineSub (s4Coeff F)).comap (subMap (g4IdxEquiv g) c)

lemma mem_Wsub_iff (g : G4Paper) (c : F) (w : P4c F) :
    w ∈ Wsub g c ↔
      w 0 = 0 ∧ subMap (g4IdxEquiv g) c w ∈ lineSub (s4Coeff F) := by
  simp only [Wsub, Submodule.mem_inf, Zpd.FZPDM2.OrbitDeg4M9.N4,
    LinearMap.mem_ker, Zpd.FZPDM2.OrbitDeg4M9.eval0LM, Submodule.mem_comap]
  rfl

noncomputable def WsubKerEquiv (g : G4Paper) (μ c : F)
    (hμ : permLM (g4IdxEquiv g) (s4Coeff F) = μ • s4Coeff F) :
    Wsub g c ≃ₗ[F] LinearMap.ker
      (quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ) := by
  classical
  let L := lineSub (s4Coeff F)
  let φ : Wsub g c →ₗ[F] LinearMap.ker (quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ) :=
  { toFun := fun w => ⟨L.mkQ w.1, by
      change quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ
        (Submodule.Quotient.mk w.1) = 0
      rw [quotMap_apply]
      exact (Submodule.Quotient.mk_eq_zero L).mpr ((mem_Wsub_iff g c w.1).mp w.2).2⟩
    map_add' := fun v w => by
      apply Subtype.ext
      change L.mkQ (v.1 + w.1) = L.mkQ v.1 + L.mkQ w.1
      exact map_add _ _ _
    map_smul' := fun a v => by
      apply Subtype.ext
      change L.mkQ (a • v.1) = a • L.mkQ v.1
      exact map_smul _ _ _ }
  have hφinj : Function.Injective φ := by
    intro v w hvw
    apply Subtype.ext
    have hq : L.mkQ v.1 = L.mkQ w.1 := congrArg Subtype.val hvw
    have hdiff : v.1 - w.1 ∈ L := by
      have hm : L.mkQ (v.1 - w.1) = 0 := by
        rw [map_sub, hq, sub_self]
      exact (Submodule.Quotient.mk_eq_zero L).mp (by
        simpa [Submodule.mkQ_apply] using hm)
    dsimp only [L, lineSub] at hdiff
    rw [Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨a, ha⟩
    have hv0 : v.1 0 = 0 := ((mem_Wsub_iff g c v.1).mp v.2).1
    have hw0 : w.1 0 = 0 := ((mem_Wsub_iff g c w.1).mp w.2).1
    have hcoord : 0 = a * (s4Coeff F 0) := by
      have := congrFun ha 0
      rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hv0, hw0, sub_zero] at this
      exact this.symm
    rw [Zpd.FZPDM2.OrbitDeg4M9.s4Coeff_zero] at hcoord
    have ha0 : a = 0 := by simpa using hcoord.symm
    have hzero : v.1 - w.1 = 0 := by rw [← ha, ha0, zero_smul]
    exact sub_eq_zero.mp hzero
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective L y.1
    have hy0 : quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ (L.mkQ v) = 0 := by
      rw [hv]; exact y.2
    change quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ
      (Submodule.Quotient.mk v) = 0 at hy0
    rw [quotMap_apply] at hy0
    have hTv : subMap (g4IdxEquiv g) c v ∈ L :=
      (Submodule.Quotient.mk_eq_zero L).mp hy0
    let w : P4c F := Zpd.FZPDM2.OrbitDeg4M9.norm4 v
    have hw0 : w 0 = 0 := Zpd.FZPDM2.OrbitDeg4M9.norm4_zero_coord v
    have hTlin : subMap (g4IdxEquiv g) c w =
        subMap (g4IdxEquiv g) c v - v 0 • subMap (g4IdxEquiv g) c (s4Coeff F) := by
      dsimp only [w, Zpd.FZPDM2.OrbitDeg4M9.norm4]
      rw [map_sub, map_smul]
    have hTs4 : subMap (g4IdxEquiv g) c (s4Coeff F) ∈ L := by
      rw [subMap_s (g4IdxEquiv g) (s4Coeff F) μ c hμ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hTw : subMap (g4IdxEquiv g) c w ∈ L := by
      rw [hTlin]
      exact Submodule.sub_mem _ hTv (Submodule.smul_mem _ _ hTs4)
    have hw : w ∈ Wsub g c := (mem_Wsub_iff g c w).mpr ⟨hw0, hTw⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    rw [← hv]
    change L.mkQ w = L.mkQ v
    dsimp only [w, Zpd.FZPDM2.OrbitDeg4M9.norm4]
    rw [map_sub]
    have hzero : L.mkQ (v 0 • s4Coeff F) = 0 := by
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [hzero, sub_zero]
  exact LinearEquiv.ofBijective φ ⟨hφinj, hφsurj⟩

lemma card_nonzero_ker_eq (V : Type*) [AddCommGroup V] [Module F V]
    [Finite V] [Fintype F] (T : V →ₗ[F] V) :
    Nat.card {v : LinearMap.ker T // v ≠ 0} =
      Nat.card F ^ Module.finrank F (LinearMap.ker T) - 1 := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (LinearMap.ker T) := Fintype.ofFinite _
  letI : Fintype {v : LinearMap.ker T // v ≠ 0} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hcompl := Fintype.card_subtype_compl
    (fun v : LinearMap.ker T => v = 0)
  have hone : Fintype.card {v : LinearMap.ker T // v = 0} = 1 := by
    rw [Fintype.card_subtype_eq]
  have hsub : Fintype.card {v : LinearMap.ker T // v ≠ 0} =
      Fintype.card (LinearMap.ker T) - 1 := by
    have h := hcompl
    rw [hone] at h
    simpa [ne_eq] using h
  have hK : Fintype.card (LinearMap.ker T) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker T) :=
    Module.card_eq_pow_finrank
  rw [hsub, hK, Nat.card_eq_fintype_card]


noncomputable def fixedCompEquivWsub (u : Fˣ) (g : G4Paper) :
    Zpd.FZPDM2.OrbitDeg4M9.FixedComp F (u, g) ≃
      {w : Wsub g (u : F)⁻¹ // w ≠ 0} := by
  classical
  refine
  { toFun := fun x => by
      let w : P4c F := x.1.1.1
      have hw0 : w 0 = 0 := x.1.1.2
      have hx : (u : F) • Zpd.FZPDM2.OrbitDeg4M9.actN4 g x.1.1 = x.1.1 := x.2
      have hfix := congrArg (fun z : Zpd.FZPDM2.OrbitDeg4M9.N4 F => z.1) hx
      change (u : F) • (Zpd.FZPDM2.OrbitDeg4M9.actN4 g x.1.1).1 = x.1.1 at hfix
      have hact : (Zpd.FZPDM2.OrbitDeg4M9.actN4 g x.1.1).1 = Zpd.FZPDM2.OrbitDeg4M9.norm4 (Zpd.FZPDM2.OrbitDeg4M9.actG4Comp g w) := rfl
      rw [hact] at hfix
      have hact_eq : Zpd.FZPDM2.OrbitDeg4M9.actG4Comp g w = actG4 g w := by
        rw [Zpd.FZPDM2.OrbitDeg4M9.actG4Comp_eq, ← actG4_eq_m9]
      rw [hact_eq] at hfix
      change (u : F) • Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w) = w at hfix
      have hnorm : Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w) = (u : F)⁻¹ • w := by
        have h := congrArg (fun z : P4c F => (u : F)⁻¹ • z) hfix
        rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero u), one_smul] at h
        exact h
      have hmem : actG4 g w - (u : F)⁻¹ • w ∈ lineSub (s4Coeff F) := by
        have hydro : actG4 g w - (u : F)⁻¹ • w =
            (actG4 g w 0) • s4Coeff F := by
          have hn := hnorm
          unfold Zpd.FZPDM2.OrbitDeg4M9.norm4 at hn
          rw [← hn]
          abel
        rw [hydro]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hsubmap : subMap (g4IdxEquiv g) (u : F)⁻¹ w ∈ lineSub (s4Coeff F) := by
        rw [subMap_apply, ← actG4_eq_permLM]
        exact hmem
      have hwW : w ∈ Wsub g (u : F)⁻¹ :=
        (mem_Wsub_iff g (u : F)⁻¹ w).mpr ⟨hw0, hsubmap⟩
      have hwne : (⟨w, hwW⟩ : Wsub g (u : F)⁻¹) ≠ 0 := by
        intro h0
        have hw0v : w = 0 := congrArg Subtype.val h0
        apply x.1.2
        apply Subtype.ext
        exact hw0v
      exact ⟨⟨w, hwW⟩, hwne⟩
    invFun := fun z => by
      let w : P4c F := z.1.1
      have hwW := z.1.2
      have hw0 : w 0 = 0 := ((mem_Wsub_iff g (u : F)⁻¹ w).mp hwW).1
      have hTmem := ((mem_Wsub_iff g (u : F)⁻¹ w).mp hwW).2
      let wN : Zpd.FZPDM2.OrbitDeg4M9.N4 F := ⟨w, by show w 0 = 0; exact hw0⟩
      have hwNne : wN ≠ 0 := by
        intro h0
        apply z.2
        apply Subtype.ext
        change w = 0
        exact congrArg Subtype.val h0
      let xv : Zpd.FZPDM2.OrbitDeg4M9.X4 F := ⟨wN, hwNne⟩
      have hfix : (u : F) • Zpd.FZPDM2.OrbitDeg4M9.actN4 g wN = wN := by
        apply Subtype.ext
        change (u : F) • (Zpd.FZPDM2.OrbitDeg4M9.actN4 g wN).1 = w
        change (u : F) • Zpd.FZPDM2.OrbitDeg4M9.norm4 (Zpd.FZPDM2.OrbitDeg4M9.actG4Comp g w) = w
        rw [Zpd.FZPDM2.OrbitDeg4M9.actG4Comp_eq, ← actG4_eq_m9]
        have hy_sub : actG4 g w - (u : F)⁻¹ • w ∈ lineSub (s4Coeff F) := by
          have h := hTmem
          rw [subMap_apply, ← actG4_eq_permLM] at h
          exact h
        have hnormzero : Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w - (u : F)⁻¹ • w) = 0 :=
          (Zpd.FZPDM2.OrbitDeg4M9.norm4_eq_zero_iff _).mpr hy_sub
        have hlin : Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w - (u : F)⁻¹ • w) =
            Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w) - Zpd.FZPDM2.OrbitDeg4M9.norm4 ((u : F)⁻¹ • w) := by
          ext i
          simp only [Zpd.FZPDM2.OrbitDeg4M9.norm4, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin] at hnormzero
        have hnormw : Zpd.FZPDM2.OrbitDeg4M9.norm4 ((u : F)⁻¹ • w) = (u : F)⁻¹ • w := by
          rw [Zpd.FZPDM2.OrbitDeg4M9.norm4_smul, Zpd.FZPDM2.OrbitDeg4M9.norm4_of_mem wN]
        rw [hnormw] at hnormzero
        have hny : Zpd.FZPDM2.OrbitDeg4M9.norm4 (actG4 g w) = (u : F)⁻¹ • w :=
          sub_eq_zero.mp hnormzero
        rw [hny, smul_smul]
        rw [show (u : F) * (u : F)⁻¹ = 1 from mul_inv_cancel₀ (Units.ne_zero u), one_smul]
      refine ⟨xv, ?_⟩
      change (u : F) • Zpd.FZPDM2.OrbitDeg4M9.actN4 g xv.1 = xv.1
      exact hfix
    left_inv := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rfl
    right_inv := fun z => by
      apply Subtype.ext
      apply Subtype.ext
      rfl }

lemma fixedCardComp_eq_pow_quotDim (u : Fˣ) (g : G4Paper)
    [Fintype F] [DecidableEq F] :
    Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp F (u, g) =
      Fintype.card F ^ (Module.finrank F (LinearMap.ker (quotMap (g4IdxEquiv g)
        (s4Coeff F) (sgnF F g.1) (u : F)⁻¹ (permLM_s4_eigen g)))) - 1 := by
  classical
  let μ : F := sgnF F g.1
  let c : F := (u : F)⁻¹
  have hμ : permLM (g4IdxEquiv g) (s4Coeff F) = μ • s4Coeff F := permLM_s4_eigen g
  have hμ' : permLM (g4IdxEquiv g) (s4Coeff F) = sgnF F g.1 • s4Coeff F :=
    permLM_s4_eigen g
  have hc : c = (u : F)⁻¹ := rfl
  change Fintype.card (Zpd.FZPDM2.OrbitDeg4M9.FixedComp F (u, g)) =
    Fintype.card F ^ (Module.finrank F (LinearMap.ker
      (quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ))) - 1
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Zpd.FZPDM2.OrbitDeg4M9.FixedComp F (u, g)) = _
  rw [Nat.card_congr (fixedCompEquivWsub (F := F) u g)]
  let E := WsubKerEquiv (F := F) g μ c hμ
  have hcard2 : Nat.card {w : Wsub g c // w ≠ 0} =
      Nat.card {v : LinearMap.ker (quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ)
        // v ≠ 0} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv E.toEquiv ?_
    intro w
    constructor
    · intro hw h0
      apply hw
      apply E.injective
      rw [map_zero]
      exact h0
    · intro hE hw
      apply hE
      rw [hw]
      exact map_zero E
  rw [hcard2]
  rw [card_nonzero_ker_eq (F := F) (P4c F ⧸ lineSub (s4Coeff F))
    (quotMap (g4IdxEquiv g) (s4Coeff F) μ c hμ)]
  rw [Nat.card_eq_fintype_card (α := F)]

end Zpd.FzpdM2.OrbitDeg4
