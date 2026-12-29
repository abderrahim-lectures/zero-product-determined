import Research.Zpd.PaperNullstellensatzM2NondegenerateConnectivity

/- The explicit terminal `done` markers keep arithmetic out of closing positions. -/
set_option linter.unusedTactic false

/-!
# Nonzero ratio-color bounds for nondegenerate partition pairs

Nondegeneracy excludes zero from the finite set of pointwise coefficient
ratios.  Over a finite field this sharpens the existing ratio-color support
bound by replacing the field cardinality with the number of nonzero scalars.
As an exact endpoint application, a non-proportional seventeen-word depth-four
pair requires at least eighteen field elements rather than seventeen.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateRatioBound

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GenericNondegenerate
open Zpd.PaperM2.GlobalRatioAssembly

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Nondegeneracy bounds the number of occurring ratio colors by the number
of nonzero elements of a finite field. -/
theorem card_ratioColors_le_fintypeCard_sub_one [Fintype F]
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair α β d) :
    (ratioColors α β).card ≤ Fintype.card F - 1 := by
  have hzero : 0 ∉ ratioColors α β :=
    zero_notMem_ratioColors_of_nondegeneratePartitionPair_source
      hd hm hsource h
  have hsub : ratioColors α β ⊆ Finset.univ.erase 0 := by
    intro x hx
    apply Finset.mem_erase.mpr
    constructor
    · intro hxzero
      subst x
      exact hzero hx
    · exact Finset.mem_univ x
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at hcard
  exact hcard

/-- The arbitrary-depth ratio-fiber support bound with the nonzero-scalar
count.  No noncancellation or support hypothesis is added. -/
theorem support_card_le_sub_pow_mul_fintypeCard_sub_one [Fintype F] {t : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    (h : NondegeneratePartitionPair α β d) (hK : LowMarginKernel α t)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    (wordSupport α).card ≤
      ((wordSupport α).card - 2 ^ t) * (Fintype.card F - 1) := by
  have hcount := support_card_le_sub_pow_mul_ratioColors
    hd hsource ht h.1 hK hnot
  have hcolor := card_ratioColors_le_fintypeCard_sub_one
    hd hm hsource h
  have hmul := Nat.mul_le_mul_left ((wordSupport α).card - 2 ^ t) hcolor
  exact hcount.trans hmul

/-- Strictly violating the sharpened finite-field support bound forces global
proportionality of a nondegenerate low-margin pair. -/
theorem exists_smul_of_nondegenerate_of_ratio_bound [Fintype F] {t : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    (h : NondegeneratePartitionPair α β d) (hK : LowMarginKernel α t)
    (hbound : ((wordSupport α).card - 2 ^ t) * (Fintype.card F - 1) <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hle := support_card_le_sub_pow_mul_fintypeCard_sub_one
    hd hm hsource ht h hK hnot
  exact (Nat.not_le_of_gt hbound) hle

/-- A non-proportional seventeen-word depth-four nondegenerate pair requires
at least eighteen scalars.  This sharpens the canonical seventeen-scalar lower
bound by using the absence of the zero ratio color. -/
theorem eighteen_le_fintypeCard_of_nondegenerate_support_card_eq_seventeen
    [Fintype F] {α β : Equiv.Perm (Fin 10) → F}
    (h : NondegeneratePartitionPair α β 7) (hK : LowMarginKernel α 4)
    (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card = 17) : 18 ≤ Fintype.card F := by
  have hle := support_card_le_sub_pow_mul_fintypeCard_sub_one
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) h hK hnot
  have hpow : 2 ^ 4 = 16 := of_decide_eq_true rfl
  rw [hpow, hcard] at hle
  have hfinal : 18 ≤ Fintype.card F := by omega; done
  exact hfinal

/-- The seventeen-word depth-four case for a nondegenerate pair is closed over
every finite field with at most seventeen elements. -/
theorem exists_smul_of_nondegenerate_support_card_eq_seventeen_of_fintypeCard_le_seventeen
    [Fintype F] (hF : Fintype.card F ≤ 17)
    {α β : Equiv.Perm (Fin 10) → F}
    (h : NondegeneratePartitionPair α β 7) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport α).card = 17) : ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hlarge := eighteen_le_fintypeCard_of_nondegenerate_support_card_eq_seventeen
    h hK hnot hcard
  have hfinal : False := by omega; done
  exact hfinal

end Zpd.PaperM2.NondegenerateRatioBound
