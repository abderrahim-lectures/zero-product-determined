import Research.Zpd.PaperNullstellensatzM2TwoCycleLocal
import Research.Zpd.PaperNullstellensatzM2CycleLensMinimalPair

/-!
# Exact permutation and scalar integration for single-cycle local words

This candidate module identifies the ordered identity/full/lens words with
explicit permutations, without using `List.formPerm`.  It then combines the
P138 matrix classification with the P135 exact cycle-lens distance theorem.
The main results are arbitrary-length zero-locus scalar synchronization and
minimal unequal-scalar pair exclusion, including a source-range standard
vertex corollary.  Fixed-label tails and the degenerate two-by-two ported
construction are deliberately outside the statements.
-/

open scoped BigOperators
open Equiv
open Classical

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- The permutation whose value word is `fullLabels`; no `formPerm` is used. -/
def localFullCycle (n : ℕ) : Equiv.Perm (Fin n) := (finRotate n).symm

/-- Label one, represented without a dependent cast. -/
def oneLabel (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

/-- The one-point shortening of `localFullCycle` at label zero. -/
def localLensCycle {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap (zeroLabel n hn) (localFullCycle n (zeroLabel n hn)) * localFullCycle n

lemma localFullCycle_isCycle {n : ℕ} (hn : 2 ≤ n) :
    (localFullCycle n).IsCycle := by
  exact (isCycle_finRotate_of_le hn).inv

lemma identityLabels_eq_ofFn {n : ℕ} (hn : 2 ≤ n) :
    identityLabels n hn = List.ofFn (1 : Equiv.Perm (Fin n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold identityLabels earlyLabels terminalLabel
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

lemma fullLabels_eq_ofFn {n : ℕ} (hn : 2 ≤ n) :
    fullLabels n hn = List.ofFn (localFullCycle n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold fullLabels localFullCycle
  rw [List.ofFn_succ]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  apply Fin.ext
  have hne : i.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero i
  have hval := coe_finRotate_symm_of_ne_zero hne
  change i.val = ((finRotate (k + 2)).symm i.succ).val
  rw [Fin.val_succ, Nat.add_sub_cancel] at hval
  exact hval.symm

lemma localFullCycle_zero {n : ℕ} (hn : 2 ≤ n) :
    localFullCycle n (zeroLabel n hn) = terminalLabel n hn := by
  change (finRotate n).symm (zeroLabel n hn) = terminalLabel n hn
  apply (finRotate n).symm_apply_eq.mpr
  have hrot : finRotate n (terminalLabel n hn) = zeroLabel n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact finRotate_last'
  exact hrot.symm

lemma localFullCycle_one {n : ℕ} (hn : 2 ≤ n) :
    localFullCycle n (oneLabel n hn) = zeroLabel n hn := by
  change (finRotate n).symm (oneLabel n hn) = zeroLabel n hn
  apply (finRotate n).symm_apply_eq.mpr
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change (1 : Fin (k + 2)) = finRotate (k + 2) 0
  exact finRotate_apply_zero.symm

lemma localFullCycle_terminal {n : ℕ} (hn : 2 ≤ n) :
    localFullCycle n (terminalLabel n hn) = ⟨n - 2, by omega⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  apply Fin.ext
  have hne : terminalLabel n hn ≠ zeroLabel n hn := by
    intro hzero
    have hval := congrArg Fin.val hzero
    change n - 1 = 0 at hval
    have hcontra : n - 1 ≠ 0 := by omega
    exact hcontra hval
  have hval := coe_finRotate_symm_of_ne_zero hne
  change (localFullCycle n (terminalLabel n hn)).val = n - 2
  change ((finRotate n).symm (terminalLabel n hn)).val = n - 2
  change ((finRotate n).symm (terminalLabel n hn)).val = n - 1 - 1 at hval
  have harith : n - 1 - 1 = n - 2 := by omega
  rw [harith] at hval
  exact hval

lemma val_add_one_lt {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) : i.val + 1 < n := by
  have hi := i.isLt
  have hbound : i.val + 1 < n := by omega
  exact hbound

lemma val_add_two_lt {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) : i.val + 2 < n := by
  have hi := i.isLt
  have hbound : i.val + 2 < n := by omega
  exact hbound

lemma localFullCycle_tail {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) :
    localFullCycle n ⟨i.val + 2, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  apply Fin.ext
  have hne : (⟨i.val + 2, by omega⟩ : Fin n) ≠ zeroLabel n hn := by
    intro hzero
    have hval := congrArg Fin.val hzero
    change i.val + 2 = 0 at hval
    have hcontra : i.val + 2 ≠ 0 := by omega
    exact hcontra hval
  have hval := coe_finRotate_symm_of_ne_zero hne
  change (localFullCycle n ⟨i.val + 2, by omega⟩).val = i.val + 1
  change ((finRotate n).symm ⟨i.val + 2, by omega⟩).val = i.val + 1
  rw [show (⟨i.val + 2, by omega⟩ : Fin n).val = i.val + 2 from rfl] at hval
  have harith : i.val + 2 - 1 = i.val + 1 := by omega
  rw [harith] at hval
  exact hval

lemma localLensCycle_zero {n : ℕ} (hn : 2 ≤ n) :
    localLensCycle hn (zeroLabel n hn) = zeroLabel n hn := by
  unfold localLensCycle
  rw [Equiv.Perm.mul_apply, localFullCycle_zero hn, Equiv.swap_apply_right]

lemma localLensCycle_one {n : ℕ} (hn : 2 ≤ n) :
    localLensCycle hn (oneLabel n hn) = terminalLabel n hn := by
  unfold localLensCycle
  rw [Equiv.Perm.mul_apply, localFullCycle_one hn, Equiv.swap_apply_left,
    localFullCycle_zero hn]

lemma localLensCycle_tail {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) :
    localLensCycle (n := n) (show 2 ≤ n from hn)
        (⟨i.val + 2, @val_add_two_lt n hn i⟩ : Fin n) =
      (⟨i.val + 1, @val_add_one_lt n hn i⟩ : Fin n) := by
  unfold localLensCycle
  rw [Equiv.Perm.mul_apply, localFullCycle_tail hn]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro hzero
    have hval := congrArg Fin.val hzero
    change i.val + 1 = 0 at hval
    have hcontra : i.val + 1 ≠ 0 := by omega
    exact hcontra hval
  · rw [localFullCycle_zero hn]
    intro hterminal
    have hval := congrArg Fin.val hterminal
    change i.val + 1 = n - 1 at hval
    have hi := i.isLt
    have hcontra : i.val + 1 ≠ n - 1 := by omega
    exact hcontra hval

lemma localLensCycle_ne_full {n : ℕ} (hn : 3 ≤ n) :
    localLensCycle (show 2 ≤ n by omega) ≠ localFullCycle n := by
  intro heq
  have hzero := congrArg (fun p : Equiv.Perm (Fin n) => p (zeroLabel n (by omega))) heq
  rw [localLensCycle_zero (show 2 ≤ n by omega),
    localFullCycle_zero (show 2 ≤ n by omega)] at hzero
  have hval := congrArg Fin.val hzero
  change 0 = n - 1 at hval
  have hcontra : 0 ≠ n - 1 := by omega
  exact hcontra hval

lemma localLensCycle_ne_one {n : ℕ} (hn : 3 ≤ n) :
    localLensCycle (show 2 ≤ n by omega) ≠ 1 := by
  intro heq
  have hone := congrArg (fun p : Equiv.Perm (Fin n) => p (oneLabel n (by omega))) heq
  rw [localLensCycle_one (show 2 ≤ n by omega)] at hone
  have hval := congrArg Fin.val hone
  change n - 1 = 1 at hval
  have hcontra : n - 1 ≠ 1 := by omega
  exact hcontra hval

lemma localLensCycle_shortened {n : ℕ} (hn : 3 ≤ n) :
    JoinDistance.ShortenedCycle (localFullCycle n)
      (localLensCycle (show 2 ≤ n by omega)) := by
  refine ⟨zeroLabel n (by omega), ?_, ?_, rfl⟩
  · rw [localFullCycle_zero (show 2 ≤ n by omega)]
    intro hzero
    have hval := congrArg Fin.val hzero
    change n - 1 = 0 at hval
    have hcontra : n - 1 ≠ 0 := by omega
    exact hcontra hval
  · rw [localFullCycle_zero (show 2 ≤ n by omega),
      localFullCycle_terminal (show 2 ≤ n by omega)]
    intro hzero
    have hval := congrArg Fin.val hzero
    change n - 2 = 0 at hval
    have hcontra : n - 2 ≠ 0 := by omega
    exact hcontra hval

lemma localLensCycle_choice {n : ℕ} (hn : 3 ≤ n) :
    JoinDistance.CycleLensChoice (localFullCycle n)
      (localLensCycle (show 2 ≤ n by omega)) := by
  exact Or.inr (Or.inr (localLensCycle_shortened hn))

lemma lensLabels_eq_ofFn {n : ℕ} (hn : 3 ≤ n) :
    lensLabels n (by omega) = List.ofFn (localLensCycle (by omega : 2 ≤ n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold lensLabels
  conv_rhs => rw [List.ofFn_succ]
  have hhead := localLensCycle_zero (n := k + 3) (by omega)
  change localLensCycle (by omega) 0 = zeroLabel (k + 3) (by omega) at hhead
  rw [hhead]
  congr 1
  conv_rhs => rw [List.ofFn_succ]
  have hsecond := localLensCycle_one (n := k + 3) (by omega)
  change localLensCycle (by omega) (oneLabel (k + 3) (by omega)) =
    terminalLabel (k + 3) (by omega) at hsecond
  rw [show localLensCycle (by omega) (0 : Fin (k + 2)).succ =
    terminalLabel (k + 3) (by omega) from hsecond]
  congr 1
  unfold tailLabels
  apply List.ofFn_inj.mpr
  funext i
  exact (localLensCycle_tail (by omega) i).symm

lemma ne_zero_terminal_of_injOn {d n : ℕ} (v : ℕ → Fin d) (hn : 2 ≤ n)
    (hv : Set.InjOn v (Set.Iic (n / 2))) : v 0 ≠ v (n / 2) := by
  have hq0 : 0 ≠ n / 2 := by omega
  intro heq
  have hindex := hv (Nat.zero_le _) (Nat.le_refl _) heq
  exact hq0 hindex

/-- Identity evaluation at the permutation level. -/
theorem wordEvalPm_singleCycle_local_id {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    wordEvalPm F n d 1 (singleCycle n v γ) = mu F d (v 0) (v (n / 2)) := by
  rw [wordEvalPm_singleCycle_eq_listProd, ← identityLabels_eq_ofFn hn]
  exact identityLabels_eval v γ hn hv

/-- Full-cycle evaluation at the permutation level. -/
theorem wordEvalPm_singleCycle_local_full {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (hn : 2 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    wordEvalPm F n d (localFullCycle n) (singleCycle n v γ) =
      γ • mu F d (v 0) (v (n / 2)) := by
  rw [wordEvalPm_singleCycle_eq_listProd, ← fullLabels_eq_ofFn hn]
  exact fullLabels_eval v γ hn hv

/-- Strict-lens evaluation at the permutation level. -/
theorem wordEvalPm_singleCycle_local_lens {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (hn : 3 ≤ n) (hv : v 0 ≠ v (n / 2)) :
    wordEvalPm F n d (localLensCycle (show 2 ≤ n by omega)) (singleCycle n v γ) =
      γ • mu F d (v 0) (v (n / 2)) := by
  rw [wordEvalPm_singleCycle_eq_listProd, ← lensLabels_eq_ofFn hn]
  exact lensLabels_eval v γ hn hv

/-- Permutation-level form of the complete nonzero-word classification. -/
theorem wordEvalPm_singleCycle_eq_zero_of_ne_local {d n : ℕ}
    (v : ℕ → Fin d) (γ : F) (hn : 3 ≤ n)
    (hv : Set.InjOn v (Set.Iic (n / 2))) (σ : Equiv.Perm (Fin n))
    (hid : σ ≠ 1) (hfull : σ ≠ localFullCycle n)
    (hlens : σ ≠ localLensCycle (show 2 ≤ n by omega)) :
    wordEvalPm F n d σ (singleCycle n v γ) = 0 := by
  apply wordEvalPm_singleCycle_eq_zero_of_ne v γ (show 2 ≤ n by omega) hv σ
  · intro hword
    apply hid
    apply Equiv.ext
    have hfun : (σ : Fin n → Fin n) = (1 : Equiv.Perm (Fin n)) :=
      List.ofFn_injective (hword.trans (identityLabels_eq_ofFn (show 2 ≤ n by omega)))
    exact congrFun hfun
  · intro hword
    apply hfull
    apply Equiv.ext
    have hfun : (σ : Fin n → Fin n) = localFullCycle n :=
      List.ofFn_injective (hword.trans (fullLabels_eq_ofFn (show 2 ≤ n by omega)))
    exact congrFun hfun
  · intro hword
    apply hlens
    apply Equiv.ext
    have hfun : (σ : Fin n → Fin n) = localLensCycle (show 2 ≤ n by omega) :=
      List.ofFn_injective (hword.trans (lensLabels_eq_ofFn hn))
    exact congrFun hfun

/-- With the strict-lens coefficient zero, the whole single-cycle gadget has
only its identity and full-cycle contributions. -/
theorem evalPm_singleCycle_eq_local_endpoints {d n : ℕ}
    (v : ℕ → Fin d) (γ : F) (hn : 3 ≤ n)
    (hv : Set.InjOn v (Set.Iic (n / 2)))
    (δ : Equiv.Perm (Fin n) → F)
    (hη : δ (localLensCycle (show 2 ≤ n by omega)) = 0) :
    evalPm F n d δ (singleCycle n v γ) =
      (δ 1 + δ (localFullCycle n) * γ) • mu F d (v 0) (v (n / 2)) := by
  have hv0 : v 0 ≠ v (n / 2) := ne_zero_terminal_of_injOn v (by omega) hv
  have hidfull : (1 : Equiv.Perm (Fin n)) ≠ localFullCycle n :=
    (localFullCycle_isCycle (show 2 ≤ n by omega)).ne_one.symm
  have hsub : ({1, localFullCycle n} : Finset (Equiv.Perm (Fin n))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, localFullCycle n} : Finset (Equiv.Perm (Fin n))),
          δ σ • wordEvalPm F n d σ (singleCycle n v γ)) =
        ∑ σ : Equiv.Perm (Fin n), δ σ • wordEvalPm F n d σ (singleCycle n v γ) :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 {localFullCycle n})
      have hσfull : σ ≠ localFullCycle n := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hσlens : σ = localLensCycle (show 2 ≤ n by omega)
      · subst σ
        rw [hη, zero_smul]
      · rw [wordEvalPm_singleCycle_eq_zero_of_ne_local v γ hn hv σ
          hσid hσfull hσlens, smul_zero])
  rw [evalPm, ← hsum, Finset.sum_pair hidfull,
    wordEvalPm_singleCycle_local_id v γ (by omega) hv0,
    wordEvalPm_singleCycle_local_full v γ (by omega) hv0,
    smul_smul, ← add_smul]

/-- Zero-locus inclusion synchronizes the two endpoint scalars of an
arbitrary-length single-cycle gadget once the strict-lens coefficient is zero. -/
theorem lam_eq_id_localFullCycle_of_zeroLocus_singleCycle {d n : ℕ}
    (v : ℕ → Fin d) (hn : 3 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (α β lam : Equiv.Perm (Fin n) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (localFullCycle n) ≠ 0)
    (hαlens : α (localLensCycle (show 2 ≤ n by omega)) = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F n d α ⊆ ZPm F n d β) :
    lam 1 = lam (localFullCycle n) := by
  let γ : F := -(α 1 / α (localFullCycle n))
  have hscalarα : α 1 + α (localFullCycle n) * γ = 0 := by
    dsimp only [γ]
    field_simp [hαfull]
    ring
  have hαzero : evalPm F n d α (singleCycle n v γ) = 0 := by
    rw [evalPm_singleCycle_eq_local_endpoints v γ hn hv α hαlens,
      hscalarα, zero_smul]
  have hβzero : evalPm F n d β (singleCycle n v γ) = 0 := hZ hαzero
  have hβlens : β (localLensCycle (show 2 ≤ n by omega)) = 0 := by
    rw [hβ, hαlens, mul_zero]
  rw [evalPm_singleCycle_eq_local_endpoints v γ hn hv β hβlens] at hβzero
  have hscalarβ : β 1 + β (localFullCycle n) * γ = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (localFullCycle n)] at hscalarβ
  have hfactor : (lam 1 - lam (localFullCycle n)) *
      (α (localFullCycle n) * γ) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α (localFullCycle n) * γ ≠ 0 := by
    intro hzero
    have hsum : α 1 = 0 := by
      rw [hzero, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam (localFullCycle n) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-- The exact `CycleLensMinimalPair` interface, specialized to the explicit
single-cycle permutation and its strict lens. -/
theorem eq_zero_of_minimal_scalar_pair_localLens {n : ℕ} (hn : 3 ≤ n)
    (α lam : Equiv.Perm (Fin n) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (localFullCycle n) ≠ 0)
    (hst : lam 1 ≠ lam (localFullCycle n))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (localFullCycle n) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹)) :
    α (localLensCycle (show 2 ≤ n by omega)) = 0 := by
  let c : Equiv.Perm (Fin n) := localFullCycle n
  let η : Equiv.Perm (Fin n) := localLensCycle (show 2 ≤ n by omega)
  let L : List (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := [(c, η)]
  have hfst : (L.map Prod.fst).prod = c := by
    dsimp only [L]
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hsnd : (L.map Prod.snd).prod = η := by
    dsimp only [L]
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hcycle : ∀ p ∈ L, p.1.IsCycle := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_singleton] at hp
    subst p
    exact localFullCycle_isCycle (show 2 ≤ n by omega)
  have hchoice : ∀ p ∈ L, JoinDistance.CycleLensChoice p.1 p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_singleton] at hp
    subst p
    exact localLensCycle_choice hn
  have hdisjoint : L.Pairwise fun p q => Equiv.Perm.Disjoint p.1 q.1 := by
    dsimp only [L]
    exact List.pairwise_singleton _ _
  have hδfull : α (L.map Prod.fst).prod ≠ 0 := by
    rw [hfst]
    exact hαfull
  have hstL : lam 1 ≠ lam (L.map Prod.fst).prod := by
    rw [hfst]
    exact hst
  have hminL : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (L.map Prod.fst).prod ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
    intro π₁ π₂ hπ₁ hπ₂ hlam
    rw [hfst]
    exact hmin π₁ π₂ hπ₁ hπ₂ hlam
  have hnonfull : (L.map Prod.snd).prod ≠ (L.map Prod.fst).prod := by
    rw [hfst, hsnd]
    exact localLensCycle_ne_full hn
  have hnonid : (L.map Prod.snd).prod ≠ 1 := by
    rw [hsnd]
    exact localLensCycle_ne_one hn
  have hzero := JoinDistance.eq_zero_of_minimal_scalar_pair_of_cycleLens
    hcycle hchoice hdisjoint α lam hαid hδfull hstL hminL hnonfull hnonid
  rw [hsnd] at hzero
  exact hzero

/-- A closest unequal-scalar identity/full-cycle pair is impossible for the
arbitrary-length single-cycle gadget, using canonical transposition distance. -/
theorem false_of_minimal_scalar_pair_singleCycle_exactDistance {d n : ℕ}
    (v : ℕ → Fin d) (hn : 3 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (α β lam : Equiv.Perm (Fin n) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (localFullCycle n) ≠ 0)
    (hst : lam 1 ≠ lam (localFullCycle n))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (localFullCycle n) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F n d α ⊆ ZPm F n d β) : False := by
  have hαlens : α (localLensCycle (show 2 ≤ n by omega)) = 0 :=
    eq_zero_of_minimal_scalar_pair_localLens hn α lam hαid hαfull hst hmin
  have hsame : lam 1 = lam (localFullCycle n) :=
    lam_eq_id_localFullCycle_of_zeroLocus_singleCycle v hn hv α β lam
      hαid hαfull hαlens hβ hZ
  exact hst hsame

/-- Source-range standard-vertex form of the arbitrary-length single-cycle
minimal-pair exclusion. -/
theorem false_of_minimal_scalar_pair_standardSingleCycle_exactDistance {n d : ℕ}
    (hn : 3 ≤ n) (hm : n < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin n) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (localFullCycle n) ≠ 0)
    (hst : lam 1 ≠ lam (localFullCycle n))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin n), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (localFullCycle n) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F n d α ⊆ ZPm F n d β) : False := by
  have hd : 0 < d := by omega
  have hq : n / 2 < d := by omega
  exact false_of_minimal_scalar_pair_singleCycle_exactDistance
    (vertex hd) hn (vertex_injOn hd hq) α β lam hαid hαfull hst hmin hβ hZ

end

end Zpd.PaperM2.TwoCycleJoin
