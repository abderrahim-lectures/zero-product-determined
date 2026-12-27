import Research.Zpd.FzpdM2F2CensusActionM10

open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FZPDM2.F2CensusM10

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits
open Zpd.FZPDM2.OrbitDeg3

/-! Zero and triangular-pivot checks for families of coded triples. -/

def zeroCheckN {N : Nat} (c : Fin 6 → Bool) (z0 z1 z2 : Fin N → Nat) : Bool :=
  Zpd.FZPDM2.Bits4.allFin N fun i =>
    Zpd.FZPDM2.LieBoundary.bitMatEq
      (evalBit3 c (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i)) zeroBit

def triCheckN {N : Nat} (z0 z1 z2 : Fin N → Nat) (piv : Fin N → Fin 64) : Bool :=
  Zpd.FZPDM2.Bits4.allFin N fun i => Zpd.FZPDM2.Bits4.allFin N fun j =>
    if j.val < i.val then
      Zpd.FZPDM2.LieBoundary.boolEq
        (Zpd.FZPDM2.LieBoundary.coordBitNatQ (piv j) (z0 i) (z1 i) (z2 i)) false
    else if j.val = i.val then
      Zpd.FZPDM2.LieBoundary.coordBitNatQ (piv i) (z0 i) (z1 i) (z2 i)
    else true

lemma evalBit3_eq_zero_of_zeroCheckN {N : Nat} {c : Fin 6 → Bool}
    {z0 z1 z2 : Fin N → Nat} (h : zeroCheckN c z0 z1 z2 = true) (i : Fin N) :
    evalBit3 c (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = zeroBit :=
  Zpd.FZPDM2.LieBoundary.bitMatEq_true (Zpd.FZPDM2.Bits4.allFin_spec h i)

lemma triangular_of_triCheckN {N : Nat} {z0 z1 z2 : Fin N → Nat}
    {piv : Fin N → Fin 64} (h : triCheckN z0 z1 z2 piv = true) :
    (∀ i, coordBit3 (piv i) (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = true) ∧
    (∀ i j, j < i → coordBit3 (piv j)
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = false) := by
  constructor
  · intro i
    have hi := Zpd.FZPDM2.Bits4.allFin_spec
      (Zpd.FZPDM2.Bits4.allFin_spec h i) i
    simpa only [lt_irrefl, if_false, if_true,
      Zpd.FZPDM2.ExtensionCert.coordBit3_ZOfN_eq_nat] using hi
  · intro i j hji
    have hij := Zpd.FZPDM2.Bits4.allFin_spec
      (Zpd.FZPDM2.Bits4.allFin_spec h i) j
    have hji' : j.val < i.val := hji
    rw [if_pos hji'] at hij
    have hb := Zpd.FZPDM2.LieBoundary.boolEq_true hij
    rwa [Zpd.FZPDM2.ExtensionCert.coordBit3_ZOfN_eq_nat]

/-- Positive rank certificate from `N` triangular zero triples. -/
theorem certifiedPositiveTri {F : Type*} [Field F] [CharP F 2] {N : Nat}
    (c : Fin 6 → Bool) (z0 z1 z2 : Fin N → Nat) (piv : Fin N → Fin 64)
    (hzero : ∀ i : Fin N, evalBit3 c
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = zeroBit)
    (htri : ∀ i j : Fin N, j < i → coordBit3 (piv j)
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = false)
    (hdiag : ∀ i : Fin N, coordBit3 (piv i)
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i) = true)
    (hN : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) c))) + N = 64) :
    Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) c) := by
  let α : Zpd.FzpdM2.P3c F := coeffOfBits (F := F) c
  let f : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Zpd.M2 F) (Zpd.M2 F) :=
    Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)
  have hzero3 : ∀ i : Fin N, f (fun k => matBits (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i k)) = 0 := by
    intro i
    rw [Zpd.FZPDM2.toML3_apply]
    have hz := eval3_coeffOfBits (F := F) c (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i)
    have hz0 := hzero i
    rw [hz0] at hz
    rw [matBits_zeroBit] at hz
    exact hz
  have hv_mem : ∀ i : Fin N,
      Zpd.FZPDM2.evalAt (F := F)
        (fun k => matBits (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i k)) ∈ Zpd.FZPDM2.Ef f := by
    intro i
    exact Zpd.FZPDM2.mem_Ef_of_zero f (hzero3 i)
  have hli := Zpd.FZPDM2.LieBoundary.linearIndependent_evAt_of_triangular_bit (F := F)
    (Z := Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2) (piv := piv) hdiag htri
  have hfin_ge : N ≤ Module.finrank F (Zpd.FZPDM2.Ef f) := by
    have hspan_le : Submodule.span F (Set.range fun i : Fin N =>
        Zpd.FZPDM2.evalAt (F := F)
          (fun k => matBits (Zpd.FZPDM2.ExtensionCert.ZOfN z0 z1 z2 i k))) ≤ Zpd.FZPDM2.Ef f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv_mem i
    have hmono := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli] at hmono
    simpa using hmono
  have hfin_le : Module.finrank F (Zpd.FZPDM2.Ef f) ≤ N := by
    have hsum := Zpd.FZPDM2.finrank_Ef_add_ZFunc f
    have hm := Zpd.FZPDM2.finrank_multilinearMap_M2 (F := F) 3
    have hmono : Module.finrank F (Zpd.FZPDM2.Uf f) ≤
        Module.finrank F (Zpd.FZPDM2.ZFunc f) :=
      Submodule.finrank_mono (Zpd.FZPDM2.Uf_le_ZFunc f)
    have hrf := Zpd.FZPDM2.finrank_Uf_eq_rf f
    have h64 : Module.finrank F (Zpd.FZPDM2.Ef f) + Zpd.FZPDM2.rf f ≤ 64 := by
      have h := Nat.add_le_add_left hmono (Module.finrank F (Zpd.FZPDM2.Ef f))
      rw [hrf] at h
      have hpow : (4 : ℕ) ^ 3 = 64 := by norm_num
      rw [hpow] at hsum
      exact le_trans h (le_of_eq hsum)
    have hrfN : N + Zpd.FZPDM2.rf f = 64 := by
      rw [Nat.add_comm]
      exact hN
    have h64' : Module.finrank F (Zpd.FZPDM2.Ef f) + Zpd.FZPDM2.rf f ≤
        N + Zpd.FZPDM2.rf f := by
      rw [hrfN]
      exact h64
    exact Nat.le_of_add_le_add_right h64'
  have hfin_eq : Module.finrank F (Zpd.FZPDM2.Ef f) = N :=
    le_antisymm hfin_le hfin_ge
  have hcrit : Zpd.IsFZPD 3 f ↔
      Module.finrank F (Zpd.FZPDM2.Ef f) = 4 ^ 3 - Zpd.FZPDM2.rf f :=
    Zpd.FZPDM2.isFZPD_iff_finrank_Ef_eq f
  have hNsub : N = 4 ^ 3 - Zpd.FZPDM2.rf f := by
    rw [show (4 : ℕ) ^ 3 = 64 by norm_num]
    rw [Nat.add_comm] at hN
    exact Nat.eq_sub_of_add_eq hN
  change Zpd.IsFZPD 3 f
  exact hcrit.mpr (by rw [hfin_eq, hNsub])

/-! Exhaustive checks of the two paper zero-preserving witnesses. -/

/-- Conjunction over all `16³` coded matrix triples. -/
def allCodes3 (p : Fin 16 → Fin 16 → Fin 16 → Bool) : Bool :=
  Zpd.FZPDM2.Bits4.allFin 16 fun a => Zpd.FZPDM2.Bits4.allFin 16 fun b =>
    Zpd.FZPDM2.Bits4.allFin 16 fun c => p a b c

lemma allCodes3_spec {p : Fin 16 → Fin 16 → Fin 16 → Bool}
    (h : allCodes3 p = true) (a b c : Fin 16) : p a b c = true :=
  Zpd.FZPDM2.Bits4.allFin_spec
    (Zpd.FZPDM2.Bits4.allFin_spec (Zpd.FZPDM2.Bits4.allFin_spec h a) b) c

/-- On every zero of `c`, the coordinate mask `D` must evaluate to false. -/
def witnessCheck (c : Fin 6 → Bool) (D : Nat) : Bool :=
  allCodes3 fun a b d =>
    if Zpd.FZPDM2.LieBoundary.bitMatEq
        (evalBit3 c (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val)) zeroBit then
      Zpd.FZPDM2.LieBoundary.boolEq
        (Zpd.FZPDM2.ExtensionCert.pairMask D a.val b.val d.val) false
    else true



end Zpd.FZPDM2.F2CensusM10
