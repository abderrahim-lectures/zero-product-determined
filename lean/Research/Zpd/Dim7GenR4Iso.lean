import Research.Zpd.Dim7GenR4Structure
import Research.Zpd.Dim7GenNonnilTools

set_option maxHeartbeats 1600000


/-!
# The `r = 4` Peirce cases: isomorphisms to `R4i`, `R4p`, and the degenerate `R3a`
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

section PeirceLI

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- Linearly independent families in `S`, `X`, `Y`, and `C` assemble into a
linearly independent family for the Peirce sum, in the order `S,X,Y,C`. -/
lemma linearIndependent_peirce_C4 (he : e * e = e) (hne : e ≠ 0)
    (x y : AlgCarrier A)
    (hxX : x ∈ ZpdPeirce.X (K := K) e) (hyY : y ∈ ZpdPeirce.Y (K := K) e)
    (hxne : x ≠ 0) (hyne : y ≠ 0)
    (c : Fin 4 → ZpdPeirce.C (K := K) e)
    (hc : LinearIndependent K c) :
    LinearIndependent K
      ![e, x, y, (c 0 : AlgCarrier A), (c 1 : AlgCarrier A),
        (c 2 : AlgCarrier A), (c 3 : AlgCarrier A)] := by
  let wc : Fin 7 → AlgCarrier A :=
    ![e, x, y, (c 0 : AlgCarrier A), (c 1 : AlgCarrier A),
      (c 2 : AlgCarrier A), (c 3 : AlgCarrier A)]
  change LinearIndependent K wc
  have hwc0 : wc 0 = e := rfl
  have hwc1 : wc 1 = x := rfl
  have hwc2 : wc 2 = y := rfl
  have hwc3 : wc 3 = (c 0 : AlgCarrier A) := rfl
  have hwc4 : wc 4 = (c 1 : AlgCarrier A) := rfl
  have hwc5 : wc 5 = (c 2 : AlgCarrier A) := rfl
  have hwc6 : wc 6 = (c 3 : AlgCarrier A) := rfl
  have hweS : e ∈ ZpdPeirce.S (K := K) e :=
    (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hc0C : (c 0 : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e := (c 0).2
  have hc1C : (c 1 : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e := (c 1).2
  have hc2C : (c 2 : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e := (c 2).2
  have hc3C : (c 3 : AlgCarrier A) ∈ ZpdPeirce.C (K := K) e := (c 3).2
  have hpS0 : ZpdPeirce.pS (K := K) e (wc 0) = e := by
    rw [hwc0]; exact ZpdPeirce.pS_of_mem_S he hweS
  have hpS1 : ZpdPeirce.pS (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pS_eq_zero_of_mem_X he hxX
  have hpS2 : ZpdPeirce.pS (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pS_eq_zero_of_mem_Y he hyY
  have hpS3 : ZpdPeirce.pS (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pS_eq_zero_of_mem_C he hc0C
  have hpS4 : ZpdPeirce.pS (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pS_eq_zero_of_mem_C he hc1C
  have hpS5 : ZpdPeirce.pS (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pS_eq_zero_of_mem_C he hc2C
  have hpS6 : ZpdPeirce.pS (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pS_eq_zero_of_mem_C he hc3C
  have hpX0 : ZpdPeirce.pX (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pX_eq_zero_of_mem_S he hweS
  have hpX1 : ZpdPeirce.pX (K := K) e (wc 1) = x := by
    rw [hwc1]; exact ZpdPeirce.pX_of_mem_X he hxX
  have hpX2 : ZpdPeirce.pX (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pX_eq_zero_of_mem_Y he hyY
  have hpX3 : ZpdPeirce.pX (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pX_eq_zero_of_mem_C he hc0C
  have hpX4 : ZpdPeirce.pX (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pX_eq_zero_of_mem_C he hc1C
  have hpX5 : ZpdPeirce.pX (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pX_eq_zero_of_mem_C he hc2C
  have hpX6 : ZpdPeirce.pX (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pX_eq_zero_of_mem_C he hc3C
  have hpY0 : ZpdPeirce.pY (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pY_eq_zero_of_mem_S he hweS
  have hpY1 : ZpdPeirce.pY (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pY_eq_zero_of_mem_X he hxX
  have hpY2 : ZpdPeirce.pY (K := K) e (wc 2) = y := by
    rw [hwc2]; exact ZpdPeirce.pY_of_mem_Y he hyY
  have hpY3 : ZpdPeirce.pY (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pY_eq_zero_of_mem_C he hc0C
  have hpY4 : ZpdPeirce.pY (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pY_eq_zero_of_mem_C he hc1C
  have hpY5 : ZpdPeirce.pY (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pY_eq_zero_of_mem_C he hc2C
  have hpY6 : ZpdPeirce.pY (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pY_eq_zero_of_mem_C he hc3C
  have hpC0 : ZpdPeirce.pC (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pC_eq_zero_of_mem_S he hweS
  have hpC1 : ZpdPeirce.pC (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pC_eq_zero_of_mem_X he hxX
  have hpC2 : ZpdPeirce.pC (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pC_eq_zero_of_mem_Y he hyY
  have hpC3 : ZpdPeirce.pC (K := K) e (wc 3) = (c 0 : AlgCarrier A) := by
    rw [hwc3]; exact ZpdPeirce.pC_of_mem_C he hc0C
  have hpC4 : ZpdPeirce.pC (K := K) e (wc 4) = (c 1 : AlgCarrier A) := by
    rw [hwc4]; exact ZpdPeirce.pC_of_mem_C he hc1C
  have hpC5 : ZpdPeirce.pC (K := K) e (wc 5) = (c 2 : AlgCarrier A) := by
    rw [hwc5]; exact ZpdPeirce.pC_of_mem_C he hc2C
  have hpC6 : ZpdPeirce.pC (K := K) e (wc 6) = (c 3 : AlgCarrier A) := by
    rw [hwc6]; exact ZpdPeirce.pC_of_mem_C he hc3C
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hpS := congrArg (ZpdPeirce.pS (K := K) e) ha
  have hpS' : ∑ i : Fin 7, a i • ZpdPeirce.pS (K := K) e (wc i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hpS
  have hsum0 : ∑ i : Fin 7, a i • ZpdPeirce.pS (K := K) e (wc i) = a 0 • e := by
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.reduceFinMk, hpS0]
    · intro i _ hi
      fin_cases i
      · exact absurd rfl hi
      · simp only [Fin.reduceFinMk, hpS1, smul_zero]
      · simp only [Fin.reduceFinMk, hpS2, smul_zero]
      · simp only [Fin.reduceFinMk, hpS3, smul_zero]
      · simp only [Fin.reduceFinMk, hpS4, smul_zero]
      · simp only [Fin.reduceFinMk, hpS5, smul_zero]
      · simp only [Fin.reduceFinMk, hpS6, smul_zero]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin 7)) h0
  have hpS0zero : a 0 • e = 0 := by
    rw [← hsum0]; exact hpS'
  have ha0 : a 0 = 0 := by
    rcases smul_eq_zero.mp hpS0zero with h | he0
    · exact h
    · exact absurd he0 hne
  have hpX := congrArg (ZpdPeirce.pX (K := K) e) ha
  have hpX' : ∑ i : Fin 7, a i • ZpdPeirce.pX (K := K) e (wc i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hpX
  have hsum1 : ∑ i : Fin 7, a i • ZpdPeirce.pX (K := K) e (wc i) = a 1 • x := by
    rw [Finset.sum_eq_single 1]
    · simp only [Fin.reduceFinMk, hpX1]
    · intro i _ hi
      fin_cases i
      · simp only [Fin.reduceFinMk, hpX0, smul_zero]
      · exact absurd rfl hi
      · simp only [Fin.reduceFinMk, hpX2, smul_zero]
      · simp only [Fin.reduceFinMk, hpX3, smul_zero]
      · simp only [Fin.reduceFinMk, hpX4, smul_zero]
      · simp only [Fin.reduceFinMk, hpX5, smul_zero]
      · simp only [Fin.reduceFinMk, hpX6, smul_zero]
    · intro h0; exact absurd (Finset.mem_univ (1 : Fin 7)) h0
  have hpX1zero : a 1 • x = 0 := by
    rw [← hsum1]; exact hpX'
  have ha1 : a 1 = 0 := by
    rcases smul_eq_zero.mp hpX1zero with h | hx0
    · exact h
    · exact absurd hx0 hxne
  have hpY := congrArg (ZpdPeirce.pY (K := K) e) ha
  have hpY' : ∑ i : Fin 7, a i • ZpdPeirce.pY (K := K) e (wc i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hpY
  have hsum2 : ∑ i : Fin 7, a i • ZpdPeirce.pY (K := K) e (wc i) = a 2 • y := by
    rw [Finset.sum_eq_single 2]
    · simp only [Fin.reduceFinMk, hpY2]
    · intro i _ hi
      fin_cases i
      · simp only [Fin.reduceFinMk, hpY0, smul_zero]
      · simp only [Fin.reduceFinMk, hpY1, smul_zero]
      · exact absurd rfl hi
      · simp only [Fin.reduceFinMk, hpY3, smul_zero]
      · simp only [Fin.reduceFinMk, hpY4, smul_zero]
      · simp only [Fin.reduceFinMk, hpY5, smul_zero]
      · simp only [Fin.reduceFinMk, hpY6, smul_zero]
    · intro h0; exact absurd (Finset.mem_univ (2 : Fin 7)) h0
  have hpY2zero : a 2 • y = 0 := by
    rw [← hsum2]; exact hpY'
  have ha2 : a 2 = 0 := by
    rcases smul_eq_zero.mp hpY2zero with h | hy0
    · exact h
    · exact absurd hy0 hyne
  have hpC := congrArg (ZpdPeirce.pC (K := K) e) ha
  have hpC' : ∑ i : Fin 7, a i • ZpdPeirce.pC (K := K) e (wc i) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using hpC
  have h4 : ∑ i ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
      a i • ZpdPeirce.pC (K := K) e (wc i) =
      a 3 • (c 0 : AlgCarrier A) + a 4 • (c 1 : AlgCarrier A) +
        a 5 • (c 2 : AlgCarrier A) + a 6 • (c 3 : AlgCarrier A) := by
    rw [Finset.sum_insert (by norm_num : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7)))]
    rw [Finset.sum_insert (by norm_num : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7)))]
    rw [Finset.sum_insert (by norm_num : (5 : Fin 7) ∉ ({6} : Finset (Fin 7)))]
    rw [Finset.sum_singleton]
    simp only [Fin.reduceFinMk, hpC3, hpC4, hpC5, hpC6]
    abel
  have hsum4zero : a 3 • (c 0 : AlgCarrier A) + a 4 • (c 1 : AlgCarrier A) +
      a 5 • (c 2 : AlgCarrier A) + a 6 • (c 3 : AlgCarrier A) = 0 := by
    have hsumt : ∑ i : Fin 7, a i • ZpdPeirce.pC (K := K) e (wc i) =
        ∑ i ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
          a i • ZpdPeirce.pC (K := K) e (wc i) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        have hi3 : i ≠ 3 := by intro h; exact hi (Or.inl h)
        have hi4 : i ≠ 4 := by
          intro h; exact hi (Or.inr (Or.inl h))
        have hi5 : i ≠ 5 := by
          intro h; exact hi (Or.inr (Or.inr (Or.inl h)))
        have hi6 : i ≠ 6 := by
          intro h; exact hi (Or.inr (Or.inr (Or.inr h)))
        fin_cases i
        · simp only [Fin.reduceFinMk, hpC0, smul_zero]
        · simp only [Fin.reduceFinMk, hpC1, smul_zero]
        · simp only [Fin.reduceFinMk, hpC2, smul_zero]
        · exact absurd rfl hi3
        · exact absurd rfl hi4
        · exact absurd rfl hi5
        · exact absurd rfl hi6
    rw [h4] at hsumt
    rw [← hsumt]
    exact hpC'
  let coeff : Fin 4 → K := ![a 3, a 4, a 5, a 6]
  have hCcomb : ∑ k : Fin 4, coeff k • c k = 0 := by
    apply Subtype.ext
    have hcarrier : ∑ k : Fin 4, coeff k • (c k : AlgCarrier A) = 0 := by
      have hsum : ∑ k : Fin 4, coeff k • (c k : AlgCarrier A) =
          a 3 • (c 0 : AlgCarrier A) + a 4 • (c 1 : AlgCarrier A) +
            a 5 • (c 2 : AlgCarrier A) + a 6 • (c 3 : AlgCarrier A) := by
        rw [Fin.sum_univ_four]
        rfl
      rw [hsum]
      exact hsum4zero
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      using hcarrier
  have hcoeffC := Fintype.linearIndependent_iff.mp hc coeff hCcomb
  intro i
  fin_cases i
  · simpa using ha0
  · simpa using ha1
  · simpa using ha2
  · simpa [coeff] using hcoeffC 0
  · simpa [coeff] using hcoeffC 1
  · simpa [coeff] using hcoeffC 2
  · simpa [coeff] using hcoeffC 3

end PeirceLI


section R4IBranch

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- If the rank-one form on `C` has independent left/right kernels, then
the `r = 4` algebra is `R4i`. -/
lemma isIso_R4i_of_rankOne (he : e * e = e) (hne : e ≠ 0)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4)
    (hC2dim : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 1)
    (hXl : ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e)
    (hYr : ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e)
    (p q : ZpdPeirce.C (K := K) e →ₗ[K] K) (z : ZpdPeirce.C (K := K) e)
    (hpne : p ≠ 0) (hqne : q ≠ 0)
    (hkerp : LinearMap.ker p = LCsub (K := K) A e)
    (hkerq : LinearMap.ker q = RCsub (K := K) A e)
    (hz_ne : z ≠ 0)
    (hformula : ∀ c d : ZpdPeirce.C (K := K) e,
      (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * q d) • (z : AlgCarrier A))
    (hpz : p z = 0) (hqz : q z = 0)
    (hLR : LCsub (K := K) A e ≠ RCsub (K := K) A e)
    (x0 y0 w : AlgCarrier A)
    (hxX : x0 ∈ ZpdPeirce.X (K := K) e) (hxne : x0 ≠ 0)
    (hyY : y0 ∈ ZpdPeirce.Y (K := K) e) (hyne : y0 ≠ 0)
    (hw_eq : w = y0 * x0) (hwne : w ≠ 0)
    (hwLC : w ∈ ZpdPeirce.LC (K := K) e)
    (hwRC : w ∈ ZpdPeirce.RC (K := K) e)
    (hw_notC2 : w ∉ ZpdPeirce.C2 (K := K) e) :
    IsIso A (R4i (K := K)) := by
  let C := ZpdPeirce.C (K := K) e
  have hLC_fin : Module.finrank K (LCsub (K := K) A e) = 3 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K) (V₁ := C) hpne
    rw [hkerp, hr] at h
    have h2 : Module.finrank K (LCsub (K := K) A e) + 1 = 3 + 1 := by
      simpa using h
    exact Nat.succ.inj h2
  have hRC_fin : Module.finrank K (RCsub (K := K) A e) = 3 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K) (V₁ := C) hqne
    rw [hkerq, hr] at h
    have h2 : Module.finrank K (RCsub (K := K) A e) + 1 = 3 + 1 := by
      simpa using h
    exact Nat.succ.inj h2
  have hnot_le_RC_LC : ¬ RCsub (K := K) A e ≤ LCsub (K := K) A e := by
    intro hle
    have heq : RCsub (K := K) A e = LCsub (K := K) A e :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hRC_fin, hLC_fin])
    exact hLR heq.symm
  have hex1 : ∃ c : C, c ∈ RCsub (K := K) A e ∧ c ∉ LCsub (K := K) A e := by
    by_contra h
    apply hnot_le_RC_LC
    intro c hc
    by_contra hcL
    exact h ⟨c, hc, hcL⟩
  obtain ⟨c1raw, hc1rawRC, hc1raw_notL⟩ := hex1
  have hnot_le_LC_RC : ¬ LCsub (K := K) A e ≤ RCsub (K := K) A e := by
    intro hle
    have heq : LCsub (K := K) A e = RCsub (K := K) A e :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hLC_fin, hRC_fin])
    exact hLR heq
  have hex2 : ∃ c : C, c ∈ LCsub (K := K) A e ∧ c ∉ RCsub (K := K) A e := by
    by_contra h
    apply hnot_le_LC_RC
    intro c hc
    by_contra hcR
    exact h ⟨c, hc, hcR⟩
  obtain ⟨c2raw, hc2rawLC, hc2raw_notR⟩ := hex2
  have hp_c1raw : p c1raw ≠ 0 := by
    intro h0
    apply hc1raw_notL
    rw [← hkerp]
    exact LinearMap.mem_ker.mpr h0
  have hq_c2raw : q c2raw ≠ 0 := by
    intro h0
    apply hc2raw_notR
    rw [← hkerq]
    exact LinearMap.mem_ker.mpr h0
  let c1 : C := (p c1raw)⁻¹ • c1raw
  let c2 : C := (q c2raw)⁻¹ • c2raw
  have hc1RC : c1 ∈ RCsub (K := K) A e := (RCsub (K := K) A e).smul_mem _ hc1rawRC
  have hc2LC : c2 ∈ LCsub (K := K) A e := (LCsub (K := K) A e).smul_mem _ hc2rawLC
  have hp_c1 : p c1 = 1 := by
    change p ((p c1raw)⁻¹ • c1raw) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp_c1raw]
  have hq_c1 : q c1 = 0 := by
    have hker : c1 ∈ LinearMap.ker q := by
      rw [hkerq]
      exact hc1RC
    exact LinearMap.mem_ker.mp hker
  have hp_c2 : p c2 = 0 := by
    have hker : c2 ∈ LinearMap.ker p := by
      rw [hkerp]
      exact hc2LC
    exact LinearMap.mem_ker.mp hker
  have hq_c2 : q c2 = 1 := by
    change q ((q c2raw)⁻¹ • c2raw) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hq_c2raw]
  have hwCmem : w ∈ C := by
    rw [hw_eq]
    exact ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he hyY hxX
  let wC : C := ⟨w, hwCmem⟩
  have hp_w : p wC = 0 := by
    have hmem : wC ∈ LinearMap.ker p := by
      rw [hkerp]
      exact (mem_LCsub (K := K) A e).mpr hwLC
    exact LinearMap.mem_ker.mp hmem
  have hq_w : q wC = 0 := by
    have hmem : wC ∈ LinearMap.ker q := by
      rw [hkerq]
      exact (mem_RCsub (K := K) A e).mpr hwRC
    exact LinearMap.mem_ker.mp hmem
  -- `z` spans `C²`
  have hspan_z : Submodule.span K {(z : AlgCarrier A)} = ZpdPeirce.C2 (K := K) e := by
    have hzC2 : (z : AlgCarrier A) ∈ ZpdPeirce.C2 (K := K) e := by
      obtain ⟨u0, hu0⟩ := exists_apply_eq_one_of_ne_zero p hpne
      obtain ⟨v0, hv0⟩ := exists_apply_eq_one_of_ne_zero q hqne
      have hmem : (u0 : AlgCarrier A) * (v0 : AlgCarrier A) ∈
          ZpdPeirce.C2 (K := K) e :=
        ZpdPeirce.mul_mem_mulSpan (U := ZpdPeirce.C (K := K) e)
          (V := ZpdPeirce.C (K := K) e) u0.2 v0.2
      have hprod := hformula u0 v0
      rw [hu0, hv0] at hprod
      have hz_eq : (z : AlgCarrier A) = (u0 : AlgCarrier A) * (v0 : AlgCarrier A) := by
        simpa only [one_mul, one_smul] using hprod.symm
      rw [hz_eq]
      exact hmem
    have hle1 : Submodule.span K {(z : AlgCarrier A)} ≤ ZpdPeirce.C2 (K := K) e := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hzC2
    have hle2 : ZpdPeirce.C2 (K := K) e ≤ Submodule.span K {(z : AlgCarrier A)} := by
      rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
      apply Submodule.span_le.mpr
      rintro x ⟨c, hc, d, hd, rfl⟩
      let cC : C := ⟨c, hc⟩
      let dC : C := ⟨d, hd⟩
      have hprod : (cC : AlgCarrier A) * (dC : AlgCarrier A) =
          (p cC * q dC) • (z : AlgCarrier A) := hformula cC dC
      have hprod' : c * d = (p cC * q dC) • (z : AlgCarrier A) := hprod
      rw [hprod']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    exact le_antisymm hle1 hle2
  have hzA_ne : (z : AlgCarrier A) ≠ 0 := by
    intro h
    exact hz_ne (Subtype.ext h)
  have hw_not_span : w ∉ Submodule.span K {(z : AlgCarrier A)} := by
    rw [hspan_z]
    exact hw_notC2
  -- linear independence of the four vectors in `C`
  let cC : Fin 4 → C := ![c1, c2, wC, z]
  have hcC0 : cC 0 = c1 := rfl
  have hcC1 : cC 1 = c2 := rfl
  have hcC2 : cC 2 = wC := rfl
  have hcC3 : cC 3 = z := rfl
  have hc_li : LinearIndependent K cC := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hpa_sum : ∑ k : Fin 4, a k • p (cC k) = 0 := by
      have hcongr := congrArg p ha
      simpa only [map_sum, map_smul, map_zero] using hcongr
    rw [Fin.sum_univ_four] at hpa_sum
    simp only [hcC0, hcC1, hcC2, hcC3, hp_c1, hp_c2, hp_w, hpz,
      smul_zero, add_zero, smul_eq_mul, mul_one, mul_zero] at hpa_sum
    have ha0 : a 0 = 0 := hpa_sum
    have hqa_sum : ∑ k : Fin 4, a k • q (cC k) = 0 := by
      have hcongr := congrArg q ha
      simpa only [map_sum, map_smul, map_zero] using hcongr
    rw [Fin.sum_univ_four] at hqa_sum
    simp only [hcC0, hcC1, hcC2, hcC3, hq_c1, hq_c2, hq_w, hqz,
      smul_zero, add_zero, zero_add, smul_eq_mul, mul_one, mul_zero] at hqa_sum
    have ha1 : a 1 = 0 := by simpa using hqa_sum
    have haA : ∑ k : Fin 4, a k • (cC k : AlgCarrier A) = 0 := by
      have hcongr := congrArg (fun x : C => (x : AlgCarrier A)) ha
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hcongr
    rw [Fin.sum_univ_four] at haA
    simp only [hcC0, hcC1, hcC2, hcC3, ha0, ha1, zero_smul, zero_add] at haA
    have ha2 : a 2 = 0 := by
      by_contra h2ne
      have hw_mem : w ∈ Submodule.span K {(z : AlgCarrier A)} := by
        have haA' : a 2 • (wC : AlgCarrier A) + a 3 • (z : AlgCarrier A) = 0 := haA
        have h2 := congrArg (fun x : AlgCarrier A => (a 2)⁻¹ • x) haA'
        have h2' : w + ((a 2)⁻¹ * a 3) • (z : AlgCarrier A) = 0 := by
          simpa only [smul_add, smul_smul, inv_mul_cancel₀ h2ne, one_smul,
            smul_zero] using h2
        have hw_eq' : w = (-((a 2)⁻¹ * a 3)) • (z : AlgCarrier A) := by
          calc
            w = (w + ((a 2)⁻¹ * a 3) • (z : AlgCarrier A)) -
                ((a 2)⁻¹ * a 3) • (z : AlgCarrier A) := by abel
            _ = -(((a 2)⁻¹ * a 3) • (z : AlgCarrier A)) := by
              rw [h2']
              exact zero_sub _
            _ = (-((a 2)⁻¹ * a 3)) • (z : AlgCarrier A) := by rw [neg_smul]
        exact Submodule.mem_span_singleton.mpr ⟨-((a 2)⁻¹ * a 3), hw_eq'.symm⟩
      exact hw_not_span hw_mem
    have ha3 : a 3 = 0 := by
      have h2 := haA
      simp only [ha2, zero_smul, zero_add] at h2
      rcases smul_eq_zero.mp h2 with h | hz0
      · exact h
      · exact absurd hz0 hzA_ne
    intro k
    fin_cases k
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  have hli : LinearIndependent K
      ![e, x0, y0, (c1 : AlgCarrier A), (c2 : AlgCarrier A), w, (z : AlgCarrier A)] := by
    simpa [cC, wC] using linearIndependent_peirce_C4 A e he hne x0 y0 hxX hyY hxne hyne cC hc_li
  let w7 : Fin 7 → AlgCarrier A :=
    ![e, x0, y0, (c1 : AlgCarrier A), (c2 : AlgCarrier A), w, (z : AlgCarrier A)]
  have hw7_0 : w7 0 = e := rfl
  have hw7_1 : w7 1 = x0 := rfl
  have hw7_2 : w7 2 = y0 := rfl
  have hw7_3 : w7 3 = (c1 : AlgCarrier A) := rfl
  have hw7_4 : w7 4 = (c2 : AlgCarrier A) := rfl
  have hw7_5 : w7 5 = w := rfl
  have hw7_6 : w7 6 = (z : AlgCarrier A) := rfl
  have hweS : e ∈ ZpdPeirce.S (K := K) e := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hx0Xl : x0 ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact hxX
  have hy0Yr : y0 ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr]; exact hyY

  have h00 : A.mul (w7 0) (w7 0) = w7 0 := by
    change e * e = e
    exact he
  have h01 : A.mul (w7 0) (w7 1) = w7 1 := by
    change e * x0 = x0
    exact ((ZpdPeirce.mem_X_iff he x0).mp hxX).1
  have h02 : A.mul (w7 0) (w7 2) = (0 : AlgCarrier A) := by
    change e * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hweS hyY
  have h03 : A.mul (w7 0) (w7 3) = (0 : AlgCarrier A) := by
    change e * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (c1).2
  have h04 : A.mul (w7 0) (w7 4) = (0 : AlgCarrier A) := by
    change e * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (c2).2
  have h05 : A.mul (w7 0) (w7 5) = (0 : AlgCarrier A) := by
    change e * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (wC).2
  have h06 : A.mul (w7 0) (w7 6) = (0 : AlgCarrier A) := by
    change e * (z : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (z).2
  have h10 : A.mul (w7 1) (w7 0) = (0 : AlgCarrier A) := by
    change x0 * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hxX hweS
  have h11 : A.mul (w7 1) (w7 1) = (0 : AlgCarrier A) := by
    change x0 * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hxX hxX
  have h12 : A.mul (w7 1) (w7 2) = (0 : AlgCarrier A) := by
    change x0 * y0 = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.1 y0 hyY
  have h13 : A.mul (w7 1) (w7 3) = (0 : AlgCarrier A) := by
    change x0 * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c1 : AlgCarrier A) (c1).2
  have h14 : A.mul (w7 1) (w7 4) = (0 : AlgCarrier A) := by
    change x0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c2 : AlgCarrier A) (c2).2
  have h15 : A.mul (w7 1) (w7 5) = (0 : AlgCarrier A) := by
    change x0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (wC : AlgCarrier A) (wC).2
  have h16 : A.mul (w7 1) (w7 6) = (0 : AlgCarrier A) := by
    change x0 * (z : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (z : AlgCarrier A) (z).2
  have h20 : A.mul (w7 2) (w7 0) = w7 2 := by
    change y0 * e = y0
    exact ((ZpdPeirce.mem_Y_iff he y0).mp hyY).2
  have h21 : A.mul (w7 2) (w7 1) = w7 5 := by
    change y0 * x0 = (wC : AlgCarrier A)
    exact hw_eq.symm
  have h22 : A.mul (w7 2) (w7 2) = (0 : AlgCarrier A) := by
    change y0 * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hyY hyY
  have h23 : A.mul (w7 2) (w7 3) = (0 : AlgCarrier A) := by
    change y0 * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c1).2
  have h24 : A.mul (w7 2) (w7 4) = (0 : AlgCarrier A) := by
    change y0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c2).2
  have h25 : A.mul (w7 2) (w7 5) = (0 : AlgCarrier A) := by
    change y0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (wC).2
  have h26 : A.mul (w7 2) (w7 6) = (0 : AlgCarrier A) := by
    change y0 * (z : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (z).2
  have h30 : A.mul (w7 3) (w7 0) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (c1).2 hweS
  have h31 : A.mul (w7 3) (w7 1) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c1).2 hxX
  have h32 : A.mul (w7 3) (w7 2) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c1 : AlgCarrier A) (c1).2
  have h33 : A.mul (w7 3) (w7 3) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 c1, hp_c1, hq_c1]
    simp only [zero_mul, mul_zero, zero_smul]
  have h34 : A.mul (w7 3) (w7 4) = w7 6 := by
    change (c1 : AlgCarrier A) * (c2 : AlgCarrier A) = (z : AlgCarrier A)
    rw [hformula c1 c2, hp_c1, hq_c2]
    simp only [mul_one, one_smul]
  have h35 : A.mul (w7 3) (w7 5) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 wC, hp_c1, hq_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h36 : A.mul (w7 3) (w7 6) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (z : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 z, hp_c1, hqz]
    simp only [zero_mul, mul_zero, zero_smul]
  have h40 : A.mul (w7 4) (w7 0) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (c2).2 hweS
  have h41 : A.mul (w7 4) (w7 1) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c2).2 hxX
  have h42 : A.mul (w7 4) (w7 2) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c2 : AlgCarrier A) (c2).2
  have h43 : A.mul (w7 4) (w7 3) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 c1, hp_c2, hq_c1]
    simp only [zero_mul, mul_zero, zero_smul]
  have h44 : A.mul (w7 4) (w7 4) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 c2, hp_c2, hq_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h45 : A.mul (w7 4) (w7 5) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 wC, hp_c2, hq_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h46 : A.mul (w7 4) (w7 6) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (z : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 z, hp_c2, hqz]
    simp only [zero_mul, mul_zero, zero_smul]
  have h50 : A.mul (w7 5) (w7 0) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (wC).2 hweS
  have h51 : A.mul (w7 5) (w7 1) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (wC).2 hxX
  have h52 : A.mul (w7 5) (w7 2) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (wC : AlgCarrier A) (wC).2
  have h53 : A.mul (w7 5) (w7 3) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC c1, hp_w, hq_c1]
    simp only [zero_mul, mul_zero, zero_smul]
  have h54 : A.mul (w7 5) (w7 4) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC c2, hp_w, hq_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h55 : A.mul (w7 5) (w7 5) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC wC, hp_w, hq_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h56 : A.mul (w7 5) (w7 6) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (z : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC z, hp_w, hqz]
    simp only [zero_mul, mul_zero, zero_smul]
  have h60 : A.mul (w7 6) (w7 0) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (z).2 hweS
  have h61 : A.mul (w7 6) (w7 1) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (z).2 hxX
  have h62 : A.mul (w7 6) (w7 2) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (z : AlgCarrier A) (z).2
  have h63 : A.mul (w7 6) (w7 3) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z c1, hpz, hq_c1]
    simp only [zero_mul, mul_zero, zero_smul]
  have h64 : A.mul (w7 6) (w7 4) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z c2, hpz, hq_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h65 : A.mul (w7 6) (w7 5) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z wC, hpz, hq_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h66 : A.mul (w7 6) (w7 6) = (0 : AlgCarrier A) := by
    change (z : AlgCarrier A) * (z : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z z, hpz, hqz]
    simp only [zero_mul, mul_zero, zero_smul]

  have hprod : ∀ i j : Fin 7,
      A.mul (w7 i) (w7 j) = ∑ l : Fin 7, ((R4i (K := K)).n i j l : K) • w7 l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R4i, Alg7Gen.ofAlg7, Zpd.Dim7.R4i, Alg7.ofTable, nR4i, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h02, h03, h04, h05, h06, h10, h11, h12, h13, h14, h15, h16, h20, h21, h22, h23, h24, h25, h26, h30, h31, h32, h33, h34, h35, h36, h40, h41, h42, h43, h44, h45, h46, h50, h51, h52, h53, h54, h55, h56, h60, h61, h62, h63, h64, h65, h66] <;> rfl
  exact isIso_of_basis_table A (R4i (K := K)) w7 hli hprod

end R4IBranch



section FieldLinear

/-- If `a • x + y = 0` with `a ≠ 0`, then `x` is a scalar multiple of `y`. -/
lemma eq_smul_neg_of_smul_add_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    {a : K} {x y : V} (ha : a ≠ 0) (h : a • x + y = 0) :
    x = (-(a⁻¹)) • y := by
  have h2 : x + a⁻¹ • y = 0 := by
    have h' := congrArg (fun z : V => a⁻¹ • z) h
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] using h'
  calc
    x = (x + a⁻¹ • y) - a⁻¹ • y := by abel
    _ = -(a⁻¹ • y) := by rw [h2]; exact zero_sub _
    _ = (-(a⁻¹)) • y := by rw [neg_smul]

end FieldLinear

section R4PBranch

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- If the rank-one form on `C` has proportional left/right kernels and
vanishes on its generator, then the `r = 4` algebra is `R4p`. -/
lemma isIso_R4p_of_rankOne (he : e * e = e) (hne : e ≠ 0)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4)
    (hXl : ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e)
    (hYr : ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e)
    (p q : ZpdPeirce.C (K := K) e →ₗ[K] K) (z : ZpdPeirce.C (K := K) e)
    (hpne : p ≠ 0) (hqne : q ≠ 0)
    (hkerp : LinearMap.ker p = LCsub (K := K) A e)
    (hkerq : LinearMap.ker q = RCsub (K := K) A e)
    (hz_ne : z ≠ 0)
    (hformula : ∀ c d : ZpdPeirce.C (K := K) e,
      (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * q d) • (z : AlgCarrier A))
    (hpz : p z = 0) (hqz : q z = 0)
    (hLR_eq : LCsub (K := K) A e = RCsub (K := K) A e)
    (x0 y0 w : AlgCarrier A)
    (hxX : x0 ∈ ZpdPeirce.X (K := K) e) (hxne : x0 ≠ 0)
    (hyY : y0 ∈ ZpdPeirce.Y (K := K) e) (hyne : y0 ≠ 0)
    (hw_eq : w = y0 * x0) (hwne : w ≠ 0)
    (hwLC : w ∈ ZpdPeirce.LC (K := K) e)
    (hwRC : w ∈ ZpdPeirce.RC (K := K) e)
    (hw_notC2 : w ∉ ZpdPeirce.C2 (K := K) e) :
    IsIso A (R4p (K := K)) := by
  classical
  let C := ZpdPeirce.C (K := K) e
  have hLC_fin : Module.finrank K (LCsub (K := K) A e) = 3 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K) (V₁ := C) hpne
    rw [hkerp, hr] at h
    have h2 : Module.finrank K (LCsub (K := K) A e) + 1 = 3 + 1 := by
      simpa using h
    exact Nat.succ.inj h2
  have hLC_lt_top : LCsub (K := K) A e < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hval : Module.finrank K (LCsub (K := K) A e) = Module.finrank K C := by
      rw [htop, finrank_top]
    rw [hLC_fin, hr] at hval
    exact (by norm_num : (3 : ℕ) ≠ 4) hval
  obtain ⟨c1raw, -, hc1raw_notL⟩ := exists_mem_notMem_of_lt hLC_lt_top
  have hp_c1raw : p c1raw ≠ 0 := by
    intro h0
    apply hc1raw_notL
    rw [← hkerp]
    exact LinearMap.mem_ker.mpr h0
  let c1 : C := (p c1raw)⁻¹ • c1raw
  have hp_c1 : p c1 = 1 := by
    change p ((p c1raw)⁻¹ • c1raw) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp_c1raw]
  have hc1_notL : c1 ∉ LCsub (K := K) A e := by
    intro hmem
    apply hc1raw_notL
    have hmem' : (p c1raw) • c1 ∈ LCsub (K := K) A e :=
      (LCsub (K := K) A e).smul_mem _ hmem
    have hc1raw_eq : c1raw = (p c1raw) • c1 := by
      dsimp [c1]
      rw [smul_smul, mul_inv_cancel₀ hp_c1raw, one_smul]
    rw [hc1raw_eq]
    exact hmem'
  have hq_c1_ne : q c1 ≠ 0 := by
    intro h0
    apply hc1_notL
    rw [hLR_eq, ← hkerq]
    exact LinearMap.mem_ker.mpr h0
  let z' : C := ⟨(c1 : AlgCarrier A) * (c1 : AlgCarrier A),
    ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C he c1.2 c1.2⟩
  have hz'_eq : z' = q c1 • z := by
    apply Subtype.ext
    change (c1 : AlgCarrier A) * (c1 : AlgCarrier A) = (q c1 • z : C).val
    rw [hformula c1 c1, hp_c1, one_mul]
    rfl
  have hz'_ne : z' ≠ 0 := by
    intro hzero
    have hmem : q c1 • z = 0 := by rw [← hz'_eq]; exact hzero
    rcases smul_eq_zero.mp hmem with hq0 | hz0
    · exact hq_c1_ne hq0
    · exact hz_ne hz0
  have hp_z' : p z' = 0 := by
    rw [hz'_eq, map_smul, hpz, smul_zero]
  have hq_z' : q z' = 0 := by
    rw [hz'_eq, map_smul, hqz, smul_zero]
  have hwCmem : w ∈ C := by
    rw [hw_eq]
    exact ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he hyY hxX
  let wC : C := ⟨w, hwCmem⟩
  have hp_w : p wC = 0 := by
    have hmem : wC ∈ LinearMap.ker p := by
      rw [hkerp]
      exact (mem_LCsub (K := K) A e).mpr hwLC
    exact LinearMap.mem_ker.mp hmem
  have hq_w : q wC = 0 := by
    have hmem : wC ∈ LinearMap.ker q := by
      rw [hkerq]
      exact (mem_RCsub (K := K) A e).mpr hwRC
    exact LinearMap.mem_ker.mp hmem
  have hwC_LCsub : wC ∈ LCsub (K := K) A e := by
    rw [← hkerp]
    exact LinearMap.mem_ker.mpr hp_w
  have hz'_LCsub : z' ∈ LCsub (K := K) A e := by
    rw [← hkerp]
    exact LinearMap.mem_ker.mpr hp_z'
  have hspan_z' : Submodule.span K {(z' : AlgCarrier A)} =
      ZpdPeirce.C2 (K := K) e := by
    have hz'C2 : (z' : AlgCarrier A) ∈ ZpdPeirce.C2 (K := K) e :=
      ZpdPeirce.mul_mem_mulSpan (U := C) (V := C) c1.2 c1.2
    have hle1 : Submodule.span K {(z' : AlgCarrier A)} ≤ ZpdPeirce.C2 (K := K) e := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hz'C2
    have hz_of_z' : (z : AlgCarrier A) ∈ Submodule.span K {(z' : AlgCarrier A)} := by
      have hz_eq : (z : AlgCarrier A) = (q c1)⁻¹ • (z' : AlgCarrier A) := by
        rw [show (z' : AlgCarrier A) = q c1 • (z : AlgCarrier A) from
          congrArg Subtype.val hz'_eq]
        rw [smul_smul, inv_mul_cancel₀ hq_c1_ne, one_smul]
      rw [hz_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hle2 : ZpdPeirce.C2 (K := K) e ≤ Submodule.span K {(z' : AlgCarrier A)} := by
      rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
      apply Submodule.span_le.mpr
      rintro x ⟨c, hc, d, hd, rfl⟩
      let cC : C := ⟨c, hc⟩
      let dC : C := ⟨d, hd⟩
      have hprod : c * d = (p cC * q dC) • (z : AlgCarrier A) := hformula cC dC
      rw [hprod]
      exact Submodule.smul_mem _ _ hz_of_z'
    exact le_antisymm hle1 hle2
  have hz'A_ne : (z' : AlgCarrier A) ≠ 0 := by
    intro h
    exact hz'_ne (Subtype.ext h)
  have hw_not_span_z' : w ∉ Submodule.span K {(z' : AlgCarrier A)} := by
    rw [hspan_z']
    exact hw_notC2
  -- choose `c2 ∈ L_C` outside `span {w, z'}`
  have hle2 : Module.finrank K (Submodule.span K ({(wC : C), z'} : Set C)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := K) ({(wC : C), z'} : Finset C)
    have hcard : ({(wC : C), z'} : Finset C).card ≤ 2 := Finset.card_le_two
    have hset : ({(wC : C), z'} : Set C) = ((({(wC : C), z'} : Finset C) : Set C)) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hset]
    simpa only [Set.finrank] using le_trans h hcard
  have hnot_le_span : ¬ LCsub (K := K) A e ≤
      Submodule.span K ({(wC : C), z'} : Set C) := by
    intro hle
    have hm := Submodule.finrank_mono hle
    rw [hLC_fin] at hm
    linarith
  have hexc2 : ∃ c : C, c ∈ LCsub (K := K) A e ∧
      c ∉ Submodule.span K ({(wC : C), z'} : Set C) := by
    by_contra h
    apply hnot_le_span
    intro c hc
    by_contra hcspan
    exact h ⟨c, hc, hcspan⟩
  obtain ⟨c2, hc2LC, hc2_notspan⟩ := hexc2
  have hc2_LC_A : (c2 : AlgCarrier A) ∈ ZpdPeirce.LC (K := K) e :=
    (mem_LCsub (K := K) A e).mp hc2LC
  have hp_c2 : p c2 = 0 := by
    have hmem : c2 ∈ LinearMap.ker p := by
      rw [hkerp]; exact hc2LC
    exact LinearMap.mem_ker.mp hmem
  have hq_c2 : q c2 = 0 := by
    have hmem : c2 ∈ LinearMap.ker q := by
      rw [hkerq]; rw [← hLR_eq]; exact hc2LC
    exact LinearMap.mem_ker.mp hmem
  -- linear independence in `C`
  let cC : Fin 4 → C := ![c1, c2, wC, z']
  have hcC0 : cC 0 = c1 := rfl
  have hcC1 : cC 1 = c2 := rfl
  have hcC2 : cC 2 = wC := rfl
  have hcC3 : cC 3 = z' := rfl
  have hc_li : LinearIndependent K cC := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_four] at ha
    simp only [hcC0, hcC1, hcC2, hcC3] at ha
    have hrestLC : a 1 • c2 + (a 2 • wC + a 3 • z') ∈ LCsub (K := K) A e := by
      exact (LCsub (K := K) A e).add_mem
        ((LCsub (K := K) A e).smul_mem _ hc2LC)
        ((LCsub (K := K) A e).add_mem
          ((LCsub (K := K) A e).smul_mem _ hwC_LCsub)
          ((LCsub (K := K) A e).smul_mem _ hz'_LCsub))
    have ha0 : a 0 = 0 := by
      by_contra h0
      have hgroup : a 0 • c1 + (a 1 • c2 + (a 2 • wC + a 3 • z')) = 0 := by
        simpa only [add_assoc] using ha
      have hc1_eq : c1 = (-(a 0)⁻¹) • (a 1 • c2 + (a 2 • wC + a 3 • z')) :=
        eq_smul_neg_of_smul_add_eq_zero h0 hgroup
      have hc1_mem : c1 ∈ LCsub (K := K) A e := by
        rw [hc1_eq]
        exact (LCsub (K := K) A e).smul_mem _ hrestLC
      exact hc1_notL hc1_mem
    have hrest1 : a 1 • c2 + (a 2 • wC + a 3 • z') = 0 := by
      have h := ha
      simp only [add_assoc] at h
      rw [ha0, zero_smul, zero_add] at h
      exact h
    have ha1 : a 1 = 0 := by
      by_contra h1
      have hc2_eq : c2 = (-(a 1)⁻¹) • (a 2 • wC + a 3 • z') :=
        eq_smul_neg_of_smul_add_eq_zero h1 hrest1
      have hc2_span : c2 ∈ Submodule.span K ({(wC : C), z'} : Set C) := by
        rw [hc2_eq]
        have hwmem : wC ∈ Submodule.span K ({(wC : C), z'} : Set C) :=
          Submodule.subset_span (by simp : (wC : C) ∈ ({(wC : C), z'} : Set C))
        have hzmem : z' ∈ Submodule.span K ({(wC : C), z'} : Set C) :=
          Submodule.subset_span (by simp : z' ∈ ({(wC : C), z'} : Set C))
        exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hwmem) (Submodule.smul_mem _ _ hzmem))
      exact hc2_notspan hc2_span
    have hrest2 : a 2 • wC + a 3 • z' = 0 := by
      have h := hrest1
      rw [ha1, zero_smul, zero_add] at h
      exact h
    have ha2 : a 2 = 0 := by
      by_contra h2
      have hw_eqC : wC = (-(a 2)⁻¹) • (a 3 • z') :=
        eq_smul_neg_of_smul_add_eq_zero h2 hrest2
      have hw_memC : w ∈ Submodule.span K {(z' : AlgCarrier A)} := by
        have hwA : w = (-(a 2)⁻¹ * a 3) • (z' : AlgCarrier A) := by
          have hh := congrArg (fun x : C => (x : AlgCarrier A)) hw_eqC
          simpa only [Submodule.coe_smul, smul_smul] using hh
        exact Submodule.mem_span_singleton.mpr ⟨-(a 2)⁻¹ * a 3, hwA.symm⟩
      exact hw_not_span_z' hw_memC
    have ha3 : a 3 = 0 := by
      have h := hrest2
      rw [ha2, zero_smul, zero_add] at h
      rcases smul_eq_zero.mp h with h3 | hz0
      · exact h3
      · exact absurd hz0 hz'_ne
    intro k
    fin_cases k
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  have hli : LinearIndependent K
      ![e, x0, y0, (c1 : AlgCarrier A), (c2 : AlgCarrier A), w, (z' : AlgCarrier A)] := by
    simpa [cC, wC] using linearIndependent_peirce_C4 A e he hne x0 y0 hxX hyY hxne hyne cC hc_li
  let w7 : Fin 7 → AlgCarrier A :=
    ![e, x0, y0, (c1 : AlgCarrier A), (c2 : AlgCarrier A), w, (z' : AlgCarrier A)]
  have hw7_0 : w7 0 = e := rfl
  have hw7_1 : w7 1 = x0 := rfl
  have hw7_2 : w7 2 = y0 := rfl
  have hw7_3 : w7 3 = (c1 : AlgCarrier A) := rfl
  have hw7_4 : w7 4 = (c2 : AlgCarrier A) := rfl
  have hw7_5 : w7 5 = w := rfl
  have hw7_6 : w7 6 = (z' : AlgCarrier A) := rfl
  have hweS : e ∈ ZpdPeirce.S (K := K) e := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hx0Xl : x0 ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact hxX
  have hy0Yr : y0 ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr]; exact hyY

  have h00 : A.mul (w7 0) (w7 0) = w7 0 := by
    change e * e = e
    exact he
  have h01 : A.mul (w7 0) (w7 1) = w7 1 := by
    change e * x0 = x0
    exact ((ZpdPeirce.mem_X_iff he x0).mp hxX).1
  have h02 : A.mul (w7 0) (w7 2) = (0 : AlgCarrier A) := by
    change e * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hweS hyY
  have h03 : A.mul (w7 0) (w7 3) = (0 : AlgCarrier A) := by
    change e * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (c1).2
  have h04 : A.mul (w7 0) (w7 4) = (0 : AlgCarrier A) := by
    change e * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (c2).2
  have h05 : A.mul (w7 0) (w7 5) = (0 : AlgCarrier A) := by
    change e * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (wC).2
  have h06 : A.mul (w7 0) (w7 6) = (0 : AlgCarrier A) := by
    change e * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS (z').2
  have h10 : A.mul (w7 1) (w7 0) = (0 : AlgCarrier A) := by
    change x0 * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hxX hweS
  have h11 : A.mul (w7 1) (w7 1) = (0 : AlgCarrier A) := by
    change x0 * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hxX hxX
  have h12 : A.mul (w7 1) (w7 2) = (0 : AlgCarrier A) := by
    change x0 * y0 = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.1 y0 hyY
  have h13 : A.mul (w7 1) (w7 3) = (0 : AlgCarrier A) := by
    change x0 * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c1 : AlgCarrier A) (c1).2
  have h14 : A.mul (w7 1) (w7 4) = (0 : AlgCarrier A) := by
    change x0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c2 : AlgCarrier A) (c2).2
  have h15 : A.mul (w7 1) (w7 5) = (0 : AlgCarrier A) := by
    change x0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (wC : AlgCarrier A) (wC).2
  have h16 : A.mul (w7 1) (w7 6) = (0 : AlgCarrier A) := by
    change x0 * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (z' : AlgCarrier A) (z').2
  have h20 : A.mul (w7 2) (w7 0) = w7 2 := by
    change y0 * e = y0
    exact ((ZpdPeirce.mem_Y_iff he y0).mp hyY).2
  have h21 : A.mul (w7 2) (w7 1) = w7 5 := by
    change y0 * x0 = (wC : AlgCarrier A)
    exact hw_eq.symm
  have h22 : A.mul (w7 2) (w7 2) = (0 : AlgCarrier A) := by
    change y0 * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hyY hyY
  have h23 : A.mul (w7 2) (w7 3) = (0 : AlgCarrier A) := by
    change y0 * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c1).2
  have h24 : A.mul (w7 2) (w7 4) = (0 : AlgCarrier A) := by
    change y0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c2).2
  have h25 : A.mul (w7 2) (w7 5) = (0 : AlgCarrier A) := by
    change y0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (wC).2
  have h26 : A.mul (w7 2) (w7 6) = (0 : AlgCarrier A) := by
    change y0 * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (z').2
  have h30 : A.mul (w7 3) (w7 0) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (c1).2 hweS
  have h31 : A.mul (w7 3) (w7 1) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c1).2 hxX
  have h32 : A.mul (w7 3) (w7 2) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c1 : AlgCarrier A) (c1).2
  have h33 : A.mul (w7 3) (w7 3) = w7 6 := by
    change (c1 : AlgCarrier A) * (c1 : AlgCarrier A) = (z' : AlgCarrier A)
    rfl
  have h34 : A.mul (w7 3) (w7 4) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 c2, hp_c1, hq_c2]
    simp only [one_mul, zero_mul, zero_smul]
  have h35 : A.mul (w7 3) (w7 5) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 wC, hp_c1, hq_w]
    simp only [one_mul, zero_mul, zero_smul]
  have h36 : A.mul (w7 3) (w7 6) = (0 : AlgCarrier A) := by
    change (c1 : AlgCarrier A) * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c1 z', hp_c1, hq_z']
    simp only [one_mul, zero_mul, zero_smul]
  have h40 : A.mul (w7 4) (w7 0) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (c2).2 hweS
  have h41 : A.mul (w7 4) (w7 1) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c2).2 hxX
  have h42 : A.mul (w7 4) (w7 2) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c2 : AlgCarrier A) (c2).2
  have h43 : A.mul (w7 4) (w7 3) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 c1, hp_c2]
    simp only [zero_mul, zero_smul]
  have h44 : A.mul (w7 4) (w7 4) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 c2, hp_c2]
    simp only [zero_mul, zero_smul]
  have h45 : A.mul (w7 4) (w7 5) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 wC, hp_c2]
    simp only [zero_mul, zero_smul]
  have h46 : A.mul (w7 4) (w7 6) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula c2 z', hp_c2]
    simp only [zero_mul, zero_smul]
  have h50 : A.mul (w7 5) (w7 0) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (wC).2 hweS
  have h51 : A.mul (w7 5) (w7 1) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (wC).2 hxX
  have h52 : A.mul (w7 5) (w7 2) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (wC : AlgCarrier A) (wC).2
  have h53 : A.mul (w7 5) (w7 3) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC c1, hp_w]
    simp only [zero_mul, zero_smul]
  have h54 : A.mul (w7 5) (w7 4) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC c2, hp_w]
    simp only [zero_mul, zero_smul]
  have h55 : A.mul (w7 5) (w7 5) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC wC, hp_w]
    simp only [zero_mul, zero_smul]
  have h56 : A.mul (w7 5) (w7 6) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula wC z', hp_w]
    simp only [zero_mul, zero_smul]
  have h60 : A.mul (w7 6) (w7 0) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he (z').2 hweS
  have h61 : A.mul (w7 6) (w7 1) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (z').2 hxX
  have h62 : A.mul (w7 6) (w7 2) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (z' : AlgCarrier A) (z').2
  have h63 : A.mul (w7 6) (w7 3) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * (c1 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z' c1, hp_z']
    simp only [zero_mul, zero_smul]
  have h64 : A.mul (w7 6) (w7 4) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z' c2, hp_z']
    simp only [zero_mul, zero_smul]
  have h65 : A.mul (w7 6) (w7 5) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z' wC, hp_z']
    simp only [zero_mul, zero_smul]
  have h66 : A.mul (w7 6) (w7 6) = (0 : AlgCarrier A) := by
    change (z' : AlgCarrier A) * (z' : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula z' z', hp_z']
    simp only [zero_mul, zero_smul]

  have hprod : ∀ i j : Fin 7,
      A.mul (w7 i) (w7 j) = ∑ l : Fin 7, ((R4p (K := K)).n i j l : K) • w7 l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R4p, Alg7Gen.ofAlg7, Zpd.Dim7.R4p, Alg7.ofTable, nR4p, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h02, h03, h04, h05, h06, h10, h11, h12, h13, h14, h15, h16, h20, h21, h22, h23, h24, h25, h26, h30, h31, h32, h33, h34, h35, h36, h40, h41, h42, h43, h44, h45, h46, h50, h51, h52, h53, h54, h55, h56, h60, h61, h62, h63, h64, h65, h66] <;> rfl
  exact isIso_of_basis_table A (R4p (K := K)) w7 hli hprod

end R4PBranch


section R3aBranch

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- If the rank-one form on `C` does not vanish on its generator, then the
`r = 4` algebra is actually `R3a`. -/
lemma isIso_R3a_of_rankOne_nonzero (he : e * e = e) (hne : e ≠ 0)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4)
    (hXl : ZpdPeirce.Xl (K := K) e = ZpdPeirce.X (K := K) e)
    (hYr : ZpdPeirce.Yr (K := K) e = ZpdPeirce.Y (K := K) e)
    (p q : ZpdPeirce.C (K := K) e →ₗ[K] K) (z : ZpdPeirce.C (K := K) e)
    (hpne : p ≠ 0) (hqne : q ≠ 0)
    (hkerp : LinearMap.ker p = LCsub (K := K) A e)
    (hkerq : LinearMap.ker q = RCsub (K := K) A e)
    (hz_ne : z ≠ 0)
    (hformula : ∀ c d : ZpdPeirce.C (K := K) e,
      (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * q d) • (z : AlgCarrier A))
    (hrel : ∀ b : ZpdPeirce.C (K := K) e, p z * q b = q z * p b)
    (hcase : p z ≠ 0 ∨ q z ≠ 0)
    (x0 y0 w : AlgCarrier A)
    (hxX : x0 ∈ ZpdPeirce.X (K := K) e) (hxne : x0 ≠ 0)
    (hyY : y0 ∈ ZpdPeirce.Y (K := K) e) (hyne : y0 ≠ 0)
    (hw_eq : w = y0 * x0) (hwne : w ≠ 0)
    (hwLC : w ∈ ZpdPeirce.LC (K := K) e)
    (hwRC : w ∈ ZpdPeirce.RC (K := K) e)
    (hw_notC2 : w ∉ ZpdPeirce.C2 (K := K) e) :
    IsIso A (R3a (K := K)) := by
  classical
  let C := ZpdPeirce.C (K := K) e
  have hLC_fin : Module.finrank K (LCsub (K := K) A e) = 3 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := K) (V₁ := C) hpne
    rw [hkerp, hr] at h
    have h2 : Module.finrank K (LCsub (K := K) A e) + 1 = 3 + 1 := by
      simpa using h
    exact Nat.succ.inj h2
  have hpz_ne : p z ≠ 0 := by
    intro hp0
    rcases hcase with hp | hq
    · exact hp hp0
    · obtain ⟨b0, hb0⟩ := exists_apply_eq_one_of_ne_zero p hpne
      have h := hrel b0
      rw [hp0, zero_mul, hb0, mul_one] at h
      exact hq h.symm
  have hqz_ne : q z ≠ 0 := by
    intro hq0
    rcases hcase with hp | hq
    · obtain ⟨b0, hb0⟩ := exists_apply_eq_one_of_ne_zero q hqne
      have h := hrel b0
      rw [hb0, mul_one, hq0, zero_mul] at h
      exact hp h
    · exact hq hq0
  have hq_eq : ∀ b : C, q b = (q z / p z) * p b := by
    intro b
    have h := hrel b
    calc
      q b = (p z)⁻¹ * (p z * q b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpz_ne, one_mul]
      _ = (p z)⁻¹ * (q z * p b) := by rw [h]
      _ = (q z / p z) * p b := by rw [div_eq_inv_mul, mul_assoc]
  let z0 : C := (q z / p z) • z
  have hformula0 : ∀ c d : C,
      (c : AlgCarrier A) * (d : AlgCarrier A) = (p c * p d) • (z0 : AlgCarrier A) := by
    intro c d
    rw [hformula c d, hq_eq d]
    change (p c * ((q z / p z) * p d)) • (z : AlgCarrier A) =
      (p c * p d) • ((q z / p z) • (z : AlgCarrier A))
    rw [smul_smul]
    congr 1
    ring
  have hp_z0 : p z0 = q z := by
    change p ((q z / p z) • z) = q z
    rw [map_smul, smul_eq_mul]
    field_simp [hpz_ne]
  have hp_z0_ne : p z0 ≠ 0 := by rw [hp_z0]; exact hqz_ne
  let α := p z0
  let β := α⁻¹
  let hC : C := (β * β) • z0
  have hp_hC : p hC = β := by
    change p ((β * β) • z0) = β
    rw [map_smul, smul_eq_mul]
    dsimp [β, α] at hp_z0_ne ⊢
    rw [mul_assoc, inv_mul_cancel₀ hp_z0_ne, mul_one]
  have hhC_idem : (hC : AlgCarrier A) * (hC : AlgCarrier A) = (hC : AlgCarrier A) := by
    rw [hformula0 hC hC, hp_hC]
    rfl
  have hwCmem : w ∈ C := by
    rw [hw_eq]
    exact ZpdPeirce.mul_mem_C_of_mem_Y_of_mem_X he hyY hxX
  let wC : C := ⟨w, hwCmem⟩
  have hp_w : p wC = 0 := by
    have hmem : wC ∈ LinearMap.ker p := by
      rw [hkerp]
      exact (mem_LCsub (K := K) A e).mpr hwLC
    exact LinearMap.mem_ker.mp hmem
  have hwC_LCsub : wC ∈ LCsub (K := K) A e := by
    rw [← hkerp]
    exact LinearMap.mem_ker.mpr hp_w
  have hhC_notL : hC ∉ LCsub (K := K) A e := by
    intro hmem
    have hmem' : hC ∈ LinearMap.ker p := by rw [hkerp]; exact hmem
    have hp0 := LinearMap.mem_ker.mp hmem'
    have hβ0 : β = 0 := by rw [← hp_hC]; exact hp0
    exact inv_ne_zero hp_z0_ne hβ0
  have hwC_ne : wC ≠ 0 := by
    intro h0
    apply hwne
    exact congrArg Subtype.val h0
  have hspan_w_fin : Module.finrank K (Submodule.span K ({wC} : Set C)) ≤ 1 := by
    have h := finrank_span_finset_le_card (R := K) ({wC} : Finset C)
    have hcard : ({wC} : Finset C).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      exact hx.trans hy.symm
    have hset : ({wC} : Set C) = ((({wC} : Finset C) : Set C)) := by ext x; simp
    rw [hset]
    simpa only [Set.finrank] using le_trans h hcard
  have hnot_le_w : ¬ LCsub (K := K) A e ≤ Submodule.span K ({wC} : Set C) := by
    intro hle
    have hm := Submodule.finrank_mono hle
    rw [hLC_fin] at hm
    linarith
  have hexc2 : ∃ c : C, c ∈ LCsub (K := K) A e ∧
      c ∉ Submodule.span K ({wC} : Set C) := by
    by_contra h
    apply hnot_le_w
    intro c hc
    by_contra hcs
    exact h ⟨c, hc, hcs⟩
  obtain ⟨c2, hc2LC, hc2_notspan⟩ := hexc2
  have hle2 : Module.finrank K (Submodule.span K ({(wC : C), c2} : Set C)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := K) ({(wC : C), c2} : Finset C)
    have hcard : ({(wC : C), c2} : Finset C).card ≤ 2 := Finset.card_le_two
    have hset : ({(wC : C), c2} : Set C) = ((({(wC : C), c2} : Finset C) : Set C)) := by
      ext x; simp
    rw [hset]
    simpa only [Set.finrank] using le_trans h hcard
  have hnot_le_wc2 : ¬ LCsub (K := K) A e ≤
      Submodule.span K ({(wC : C), c2} : Set C) := by
    intro hle
    have hm := Submodule.finrank_mono hle
    rw [hLC_fin] at hm
    linarith
  have hexc3 : ∃ c : C, c ∈ LCsub (K := K) A e ∧
      c ∉ Submodule.span K ({(wC : C), c2} : Set C) := by
    by_contra h
    apply hnot_le_wc2
    intro c hc
    by_contra hcs
    exact h ⟨c, hc, hcs⟩
  obtain ⟨c3, hc3LC, hc3_notspan⟩ := hexc3
  have hp_c2 : p c2 = 0 := by
    have hmem : c2 ∈ LinearMap.ker p := by rw [hkerp]; exact hc2LC
    exact LinearMap.mem_ker.mp hmem
  have hp_c3 : p c3 = 0 := by
    have hmem : c3 ∈ LinearMap.ker p := by rw [hkerp]; exact hc3LC
    exact LinearMap.mem_ker.mp hmem
  let cC : Fin 4 → C := ![hC, wC, c2, c3]
  have hcC0 : cC 0 = hC := rfl
  have hcC1 : cC 1 = wC := rfl
  have hcC2 : cC 2 = c2 := rfl
  have hcC3 : cC 3 = c3 := rfl
  have hc_li : LinearIndependent K cC := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_four] at ha
    simp only [hcC0, hcC1, hcC2, hcC3] at ha
    have hrestLC : a 1 • wC + (a 2 • c2 + a 3 • c3) ∈ LCsub (K := K) A e := by
      exact (LCsub (K := K) A e).add_mem
        ((LCsub (K := K) A e).smul_mem _ hwC_LCsub)
        ((LCsub (K := K) A e).add_mem
          ((LCsub (K := K) A e).smul_mem _ hc2LC)
          ((LCsub (K := K) A e).smul_mem _ hc3LC))
    have ha0 : a 0 = 0 := by
      by_contra h0
      have hgroup : a 0 • hC + (a 1 • wC + (a 2 • c2 + a 3 • c3)) = 0 := by
        simpa only [add_assoc] using ha
      have hh_eq : hC = (-(a 0)⁻¹) • (a 1 • wC + (a 2 • c2 + a 3 • c3)) :=
        eq_smul_neg_of_smul_add_eq_zero h0 hgroup
      have hh_mem : hC ∈ LCsub (K := K) A e := by
        rw [hh_eq]
        exact (LCsub (K := K) A e).smul_mem _ hrestLC
      exact hhC_notL hh_mem
    have hrest1 : a 1 • wC + (a 2 • c2 + a 3 • c3) = 0 := by
      have h := ha
      simp only [add_assoc] at h
      rw [ha0, zero_smul, zero_add] at h
      exact h
    have hgroup3 : a 3 • c3 + (a 1 • wC + a 2 • c2) = 0 := by
      simpa only [add_comm, add_left_comm, add_assoc] using hrest1
    have ha3 : a 3 = 0 := by
      by_contra h3
      have hc3_eq : c3 = (-(a 3)⁻¹) • (a 1 • wC + a 2 • c2) :=
        eq_smul_neg_of_smul_add_eq_zero h3 hgroup3
      have hc3_span : c3 ∈ Submodule.span K ({(wC : C), c2} : Set C) := by
        rw [hc3_eq]
        have hwmem : wC ∈ Submodule.span K ({(wC : C), c2} : Set C) :=
          Submodule.subset_span (by simp : (wC : C) ∈ ({(wC : C), c2} : Set C))
        have hc2mem : c2 ∈ Submodule.span K ({(wC : C), c2} : Set C) :=
          Submodule.subset_span (by simp : c2 ∈ ({(wC : C), c2} : Set C))
        exact Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hwmem) (Submodule.smul_mem _ _ hc2mem))
      exact hc3_notspan hc3_span
    have hrest2 : a 1 • wC + a 2 • c2 = 0 := by
      have h := hrest1
      rw [ha3, zero_smul, add_zero] at h
      exact h
    have hgroup2 : a 2 • c2 + a 1 • wC = 0 := by
      simpa only [add_comm] using hrest2
    have ha2 : a 2 = 0 := by
      by_contra h2
      have hc2_eq : c2 = (-(a 2)⁻¹) • (a 1 • wC) :=
        eq_smul_neg_of_smul_add_eq_zero h2 hgroup2
      have hc2_span : c2 ∈ Submodule.span K ({wC} : Set C) := by
        rw [hc2_eq]
        have hwmem : wC ∈ Submodule.span K ({wC} : Set C) :=
          Submodule.subset_span (by simp : wC ∈ ({wC} : Set C))
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hwmem)
      exact hc2_notspan hc2_span
    have ha1 : a 1 = 0 := by
      have h := hrest2
      rw [ha2, zero_smul, add_zero] at h
      rcases smul_eq_zero.mp h with h1 | hw0
      · exact h1
      · exact absurd hw0 hwC_ne
    intro k
    fin_cases k
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  have hcanon_li : LinearIndependent K
      ![e, x0, y0, (hC : AlgCarrier A), (wC : AlgCarrier A),
        (c2 : AlgCarrier A), (c3 : AlgCarrier A)] := by
    simpa [cC] using linearIndependent_peirce_C4 A e he hne x0 y0 hxX hyY hxne hyne cC hc_li
  let canon : Fin 7 → AlgCarrier A :=
    ![e, x0, y0, (hC : AlgCarrier A), (wC : AlgCarrier A),
      (c2 : AlgCarrier A), (c3 : AlgCarrier A)]
  let σf : Fin 7 → Fin 7 := ![0, 3, 1, 2, 4, 5, 6]
  have hσ_inj : Function.Injective σf := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [σf, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.reduceFinMk,
        Fin.zero_eta, Fin.mk_one] at hab ⊢ <;> try rfl
    all_goals norm_num at hab
  let w7 : Fin 7 → AlgCarrier A :=
    ![e, (hC : AlgCarrier A), x0, y0, (wC : AlgCarrier A),
      (c2 : AlgCarrier A), (c3 : AlgCarrier A)]
  have hli : LinearIndependent K w7 := by
    have hcomp : LinearIndependent K (fun i => canon (σf i)) := hcanon_li.comp σf hσ_inj
    have heq : (fun i => canon (σf i)) = w7 := by
      funext i
      fin_cases i <;> rfl
    rw [← heq]
    exact hcomp
  have hw7_0 : w7 0 = e := rfl
  have hw7_1 : w7 1 = (hC : AlgCarrier A) := rfl
  have hw7_2 : w7 2 = x0 := rfl
  have hw7_3 : w7 3 = y0 := rfl
  have hw7_4 : w7 4 = w := rfl
  have hw7_5 : w7 5 = (c2 : AlgCarrier A) := rfl
  have hw7_6 : w7 6 = (c3 : AlgCarrier A) := rfl
  have hweS : e ∈ ZpdPeirce.S (K := K) e := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hx0Xl : x0 ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact hxX
  have hy0Yr : y0 ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr]; exact hyY

  have h00 : A.mul (w7 0) (w7 0) = w7 0 := by
    change e * e = e
    exact he
  have h01 : A.mul (w7 0) (w7 1) = (0 : AlgCarrier A) := by
    change e * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS hC.2
  have h02 : A.mul (w7 0) (w7 2) = w7 2 := by
    change e * x0 = x0
    exact ((ZpdPeirce.mem_X_iff he x0).mp hxX).1
  have h03 : A.mul (w7 0) (w7 3) = (0 : AlgCarrier A) := by
    change e * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hweS hyY
  have h04 : A.mul (w7 0) (w7 4) = (0 : AlgCarrier A) := by
    change e * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS wC.2
  have h05 : A.mul (w7 0) (w7 5) = (0 : AlgCarrier A) := by
    change e * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS c2.2
  have h06 : A.mul (w7 0) (w7 6) = (0 : AlgCarrier A) := by
    change e * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hweS c3.2
  have h10 : A.mul (w7 1) (w7 0) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hC.2 hweS
  have h11 : A.mul (w7 1) (w7 1) = w7 1 := by
    change (hC : AlgCarrier A) * (hC : AlgCarrier A) = (hC : AlgCarrier A)
    exact hhC_idem
  have h12 : A.mul (w7 1) (w7 2) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (hC).2 hxX
  have h13 : A.mul (w7 1) (w7 3) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (hC : AlgCarrier A) (hC).2
  have h14 : A.mul (w7 1) (w7 4) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 hC wC, hp_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h15 : A.mul (w7 1) (w7 5) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 hC c2, hp_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h16 : A.mul (w7 1) (w7 6) = (0 : AlgCarrier A) := by
    change (hC : AlgCarrier A) * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 hC c3, hp_c3]
    simp only [zero_mul, mul_zero, zero_smul]
  have h20 : A.mul (w7 2) (w7 0) = (0 : AlgCarrier A) := by
    change x0 * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hxX hweS
  have h21 : A.mul (w7 2) (w7 1) = (0 : AlgCarrier A) := by
    change x0 * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (hC : AlgCarrier A) (hC).2
  have h22 : A.mul (w7 2) (w7 2) = (0 : AlgCarrier A) := by
    change x0 * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hxX hxX
  have h23 : A.mul (w7 2) (w7 3) = (0 : AlgCarrier A) := by
    change x0 * y0 = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.1 y0 hyY
  have h24 : A.mul (w7 2) (w7 4) = (0 : AlgCarrier A) := by
    change x0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (wC : AlgCarrier A) (wC).2
  have h25 : A.mul (w7 2) (w7 5) = (0 : AlgCarrier A) := by
    change x0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c2 : AlgCarrier A) (c2).2
  have h26 : A.mul (w7 2) (w7 6) = (0 : AlgCarrier A) := by
    change x0 * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    exact (mem_Xl_imp A e hx0Xl).2.2 (c3 : AlgCarrier A) (c3).2
  have h30 : A.mul (w7 3) (w7 0) = w7 3 := by
    change y0 * e = y0
    exact ((ZpdPeirce.mem_Y_iff he y0).mp hyY).2
  have h31 : A.mul (w7 3) (w7 1) = (0 : AlgCarrier A) := by
    change y0 * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (hC).2
  have h32 : A.mul (w7 3) (w7 2) = w7 4 := by
    change y0 * x0 = (wC : AlgCarrier A)
    exact hw_eq.symm
  have h33 : A.mul (w7 3) (w7 3) = (0 : AlgCarrier A) := by
    change y0 * y0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hyY hyY
  have h34 : A.mul (w7 3) (w7 4) = (0 : AlgCarrier A) := by
    change y0 * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (wC).2
  have h35 : A.mul (w7 3) (w7 5) = (0 : AlgCarrier A) := by
    change y0 * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c2).2
  have h36 : A.mul (w7 3) (w7 6) = (0 : AlgCarrier A) := by
    change y0 * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hyY (c3).2
  have h40 : A.mul (w7 4) (w7 0) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he wC.2 hweS
  have h41 : A.mul (w7 4) (w7 1) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 wC hC, hp_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h42 : A.mul (w7 4) (w7 2) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (wC).2 hxX
  have h43 : A.mul (w7 4) (w7 3) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (wC : AlgCarrier A) (wC).2
  have h44 : A.mul (w7 4) (w7 4) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 wC wC, hp_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h45 : A.mul (w7 4) (w7 5) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 wC c2, hp_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h46 : A.mul (w7 4) (w7 6) = (0 : AlgCarrier A) := by
    change (wC : AlgCarrier A) * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 wC c3, hp_w]
    simp only [zero_mul, mul_zero, zero_smul]
  have h50 : A.mul (w7 5) (w7 0) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he c2.2 hweS
  have h51 : A.mul (w7 5) (w7 1) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c2 hC, hp_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h52 : A.mul (w7 5) (w7 2) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c2).2 hxX
  have h53 : A.mul (w7 5) (w7 3) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c2 : AlgCarrier A) (c2).2
  have h54 : A.mul (w7 5) (w7 4) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c2 wC, hp_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h55 : A.mul (w7 5) (w7 5) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c2 c2, hp_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h56 : A.mul (w7 5) (w7 6) = (0 : AlgCarrier A) := by
    change (c2 : AlgCarrier A) * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c2 c3, hp_c2]
    simp only [zero_mul, mul_zero, zero_smul]
  have h60 : A.mul (w7 6) (w7 0) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * e = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he c3.2 hweS
  have h61 : A.mul (w7 6) (w7 1) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * (hC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c3 hC, hp_c3]
    simp only [zero_mul, mul_zero, zero_smul]
  have h62 : A.mul (w7 6) (w7 2) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * x0 = (0 : AlgCarrier A)
    exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he (c3).2 hxX
  have h63 : A.mul (w7 6) (w7 3) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * y0 = (0 : AlgCarrier A)
    exact (mem_Yr_imp A e hy0Yr).2.2 (c3 : AlgCarrier A) (c3).2
  have h64 : A.mul (w7 6) (w7 4) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * (wC : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c3 wC, hp_c3]
    simp only [zero_mul, mul_zero, zero_smul]
  have h65 : A.mul (w7 6) (w7 5) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * (c2 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c3 c2, hp_c3]
    simp only [zero_mul, mul_zero, zero_smul]
  have h66 : A.mul (w7 6) (w7 6) = (0 : AlgCarrier A) := by
    change (c3 : AlgCarrier A) * (c3 : AlgCarrier A) = (0 : AlgCarrier A)
    rw [hformula0 c3 c3, hp_c3]
    simp only [zero_mul, mul_zero, zero_smul]

  have hprod : ∀ i j : Fin 7,
      A.mul (w7 i) (w7 j) = ∑ l : Fin 7, ((R3a (K := K)).n i j l : K) • w7 l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R3a, Alg7Gen.ofAlg7, Zpd.Dim7.R3a, Alg7.ofTable, nR3a, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h02, h03, h04, h05, h06, h10, h11, h12, h13, h14, h15, h16, h20, h21, h22, h23, h24, h25, h26, h30, h31, h32, h33, h34, h35, h36, h40, h41, h42, h43, h44, h45, h46, h50, h51, h52, h53, h54, h55, h56, h60, h61, h62, h63, h64, h65, h66] <;> rfl
  exact isIso_of_basis_table A (R3a (K := K)) w7 hli hprod

end R3aBranch


section R4Assembly

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- Complete classification in the `r = 4` Peirce case: any nonzero idempotent
with `dim C = 4` gives `R4i`, `R4p`, or (if the corner `C` is not nilpotent at
the generator, i.e. the original idempotent was not the lifted identity) `R3a`. -/
theorem r4_isIso_trichotomy (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass A) (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    IsIso A (R4i (K := K)) ∨ IsIso A (R4p (K := K)) ∨ IsIso A (R3a (K := K)) := by
  obtain ⟨hS1, hX1, hY1, hC2dim, hYXdim, hdisj, hLCdim, hRCdim,
    hXl, hYr, hCl, hCr⟩ := r4_peirce_structure A e he hne hA hr
  obtain ⟨x0, y0, w, hxX, hxne, hyY, hyne, hw_eq, hwne, hYXspan, hwLC, hwRC, hw_notC2⟩ :=
    r4_exists_line_generators A e he hne hA hr
  obtain ⟨p, q, z, hpne, hqne, hkerp, hkerq, hz_ne, hformula, hrel⟩ :=
    r4_exists_rankOne_data A e he hne hA hr
  by_cases hLR : LCsub (K := K) A e = RCsub (K := K) A e
  · by_cases hnil : p z = 0 ∧ q z = 0
    · apply Or.inr
      apply Or.inl
      exact isIso_R4p_of_rankOne A e he hne hr hXl hYr p q z hpne hqne
        hkerp hkerq hz_ne hformula hnil.1 hnil.2 hLR
        x0 y0 w hxX hxne hyY hyne hw_eq hwne hwLC hwRC hw_notC2
    · apply Or.inr
      apply Or.inr
      have hcase : p z ≠ 0 ∨ q z ≠ 0 := by
        by_cases hp0 : p z = 0
        · apply Or.inr
          intro hq0
          exact hnil ⟨hp0, hq0⟩
        · apply Or.inl
          exact hp0
      exact isIso_R3a_of_rankOne_nonzero A e he hne hr hXl hYr p q z
        hpne hqne hkerp hkerq hz_ne hformula hrel hcase
        x0 y0 w hxX hxne hyY hyne hw_eq hwne hwLC hwRC hw_notC2
  · apply Or.inl
    have hpz0 : p z = 0 := by
      by_contra hpz
      have hcoef_ne : q z / p z ≠ 0 := by
        intro hcoef
        apply hqne
        ext b
        have hpq_b : q b = (q z / p z) * p b := by
          have h := hrel b
          calc
            q b = (p z)⁻¹ * (p z * q b) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpz, one_mul]
            _ = (p z)⁻¹ * (q z * p b) := by rw [h]
            _ = (q z / p z) * p b := by rw [div_eq_inv_mul, mul_assoc]
        rw [hpq_b, hcoef, zero_mul]
        rfl
      have hker_eq : LinearMap.ker p = LinearMap.ker q := by
        ext b
        constructor
        · intro hb
          rw [LinearMap.mem_ker] at hb ⊢
          have hpq_b : q b = (q z / p z) * p b := by
            have h := hrel b
            calc
              q b = (p z)⁻¹ * (p z * q b) := by
                rw [← mul_assoc, inv_mul_cancel₀ hpz, one_mul]
              _ = (p z)⁻¹ * (q z * p b) := by rw [h]
              _ = (q z / p z) * p b := by rw [div_eq_inv_mul, mul_assoc]
          rw [hpq_b, hb, mul_zero]
        · intro hb
          rw [LinearMap.mem_ker] at hb ⊢
          have hpq_b : q b = (q z / p z) * p b := by
            have h := hrel b
            calc
              q b = (p z)⁻¹ * (p z * q b) := by
                rw [← mul_assoc, inv_mul_cancel₀ hpz, one_mul]
              _ = (p z)⁻¹ * (q z * p b) := by rw [h]
              _ = (q z / p z) * p b := by rw [div_eq_inv_mul, mul_assoc]
          rw [hpq_b] at hb
          exact (mul_eq_zero.mp hb).resolve_left hcoef_ne
      apply hLR
      rw [← hkerp, ← hkerq]
      exact hker_eq
    have hqz0 : q z = 0 := by
      obtain ⟨b0, hb0⟩ := exists_apply_eq_one_of_ne_zero p hpne
      have h := hrel b0
      rw [hpz0, zero_mul, hb0, mul_one] at h
      exact h.symm
    exact isIso_R4i_of_rankOne A e he hne hr hC2dim hXl hYr p q z
      hpne hqne hkerp hkerq hz_ne hformula hpz0 hqz0 hLR
      x0 y0 w hxX hxne hyY hyne hw_eq hwne hwLC hwRC hw_notC2

end R4Assembly

end ZpdGenNonnil
