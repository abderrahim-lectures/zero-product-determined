import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Primary decompositions of torsion elements

Elementwise decomposition of an element killed by a nonzero natural number
into finitely many `p`-primary pieces, each an integer multiple of the
element. This is the arithmetic input for the abstract tensor criterion.
-/

open scoped BigOperators

namespace Zpd.BalancedTensorRing

universe u

/-- Every element killed by a nonzero natural number decomposes into a finite
sum of components of prime-power order, each component an integer multiple of
the original element, indexed by distinct primes dividing the annihilator. -/
theorem exists_prime_primary_decomp {M : Type u} [AddCommGroup M] :
    ∀ (n : ℕ) (x : M), n ≠ 0 → n • x = 0 →
      ∃ (S : Finset ℕ) (c : ℕ → M),
        (∀ p ∈ S, Nat.Prime p) ∧
        (∀ p ∈ S, p ∣ n) ∧
        (∀ p ∈ S, ∃ e : ℕ, p ^ e • c p = 0) ∧
        (∀ p ∈ S, ∃ a : ℤ, c p = a • x) ∧
        x = ∑ p ∈ S, c p := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih x hn hx
  by_cases hn1 : n = 1
  · subst n
    refine ⟨∅, fun _ => (0 : M), ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · simp only [Finset.sum_empty]
      rw [one_smul] at hx
      exact hx
  · obtain ⟨p, hp, hpn⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hn1
    obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hm0 : m ≠ 0 := by
      intro hm
      apply hn
      rw [hnm, hm, mul_zero]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hepos : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | hpos
      · subst e
        have hnm' : n = m := by simpa only [pow_zero, one_mul] using hnm
        exact absurd (hnm' ▸ hpn) hpm
      · exact hpos
    have hpe : 1 < p ^ e := Nat.one_lt_pow (Nat.ne_of_gt hepos) hp.one_lt
    have hmlt : m < n := by
      rw [hnm]
      exact lt_mul_of_one_lt_left hmpos hpe
    have hcop0 : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have hcop : Nat.Coprime (p ^ e) m :=
      Nat.Coprime.pow_left e hcop0
    have hgcd : Nat.gcd (p ^ e) m = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    have hbez := Nat.gcd_eq_gcd_ab (p ^ e) m
    rw [hgcd] at hbez
    let r : ℤ := Nat.gcdA (p ^ e) m
    let s : ℤ := Nat.gcdB (p ^ e) m
    have hbez' : ((p ^ e : ℕ) : ℤ) * r + (m : ℤ) * s = 1 := by
      simpa only [r, s, Int.natCast_one] using hbez.symm
    let xp : M := ((m : ℤ) * s) • x
    let y : M := (((p ^ e : ℕ) : ℤ) * r) • x
    have hxy : xp + y = x := by
      have hcomm : (m : ℤ) * s + ((p ^ e : ℕ) : ℤ) * r = 1 := by
        rw [add_comm]
        exact hbez'
      calc
        xp + y = ((m : ℤ) * s + ((p ^ e : ℕ) : ℤ) * r) • x := by
          rw [add_zsmul]
        _ = (1 : ℤ) • x := by rw [hcomm]
        _ = x := one_zsmul x
    have hxp_kill : p ^ e • xp = 0 := by
      have hz : ((p ^ e : ℕ) : ℤ) • xp = 0 := by
        have hcast : ((p ^ e : ℕ) : ℤ) * (m : ℤ) = (n : ℤ) := by
          rw [← Int.natCast_mul]
          exact congrArg (fun t : ℕ => (t : ℤ)) hnm.symm
        calc
          ((p ^ e : ℕ) : ℤ) • xp
              = (((p ^ e : ℕ) : ℤ) * ((m : ℤ) * s)) • x := by
                unfold xp
                rw [← mul_smul]
          _ = ((((p ^ e : ℕ) : ℤ) * (m : ℤ)) * s) • x := by
                rw [mul_assoc]
          _ = ((n : ℤ) * s) • x := by rw [hcast]
          _ = (n : ℤ) • (s • x) := by rw [mul_smul]
          _ = 0 := by
                rw [← mul_smul, mul_comm (n : ℤ) s, mul_smul,
                  natCast_zsmul, hx, smul_zero]
      simpa only [natCast_zsmul] using hz
    have hy_kill : m • y = 0 := by
      have hz : (m : ℤ) • y = 0 := by
        have hcast : (m : ℤ) * ((p ^ e : ℕ) : ℤ) = (n : ℤ) := by
          rw [mul_comm, ← Int.natCast_mul]
          exact congrArg (fun t : ℕ => (t : ℤ)) hnm.symm
        calc
          (m : ℤ) • y
              = ((m : ℤ) * (((p ^ e : ℕ) : ℤ) * r)) • x := by
                unfold y
                rw [← mul_smul]
          _ = (((m : ℤ) * ((p ^ e : ℕ) : ℤ)) * r) • x := by
                rw [mul_assoc]
          _ = ((n : ℤ) * r) • x := by rw [hcast]
          _ = (n : ℤ) • (r • x) := by rw [mul_smul]
          _ = 0 := by
                rw [← mul_smul, mul_comm (n : ℤ) r, mul_smul,
                  natCast_zsmul, hx, smul_zero]
      simpa only [natCast_zsmul] using hz
    obtain ⟨Sy, cy, hSy_prime, hSy_dvd, hSy_kill, hSy_mul, hSy_sum⟩ :=
      ih m hmlt y hm0 hy_kill
    have hpnot : p ∉ Sy := by
      intro hpS
      exact hpm (hSy_dvd p hpS)
    let c : ℕ → M := fun q => if q = p then xp else cy q
    refine ⟨insert p Sy, c, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with hq | hqS
      · subst q
        exact hp
      · exact hSy_prime q hqS
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with hq | hqS
      · subst q
        exact hpn
      · rw [hnm]
        exact dvd_mul_of_dvd_right (hSy_dvd q hqS) (p ^ e)
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with hq | hqS
      · subst q
        refine ⟨e, ?_⟩
        have hcp : c p = xp := by
          simp only [c, if_pos rfl]
        rw [hcp]
        exact hxp_kill
      · have hqp : q ≠ p := by
          intro hqp
          exact hpnot (hqp ▸ hqS)
        have hcq : c q = cy q := by
          simp only [c, if_neg hqp]
        refine ⟨(hSy_kill q hqS).choose, ?_⟩
        rw [hcq]
        exact (hSy_kill q hqS).choose_spec
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with hq | hqS
      · subst q
        refine ⟨(m : ℤ) * s, ?_⟩
        simp only [c, if_pos rfl, xp]
      · have hqp : q ≠ p := by
          intro hqp
          exact hpnot (hqp ▸ hqS)
        have hcq : c q = cy q := by
          simp only [c, if_neg hqp]
        obtain ⟨a, ha⟩ := hSy_mul q hqS
        refine ⟨a * (((p ^ e : ℕ) : ℤ) * r), ?_⟩
        rw [hcq, ha]
        unfold y
        rw [← mul_smul]
    · calc
        x = xp + y := hxy.symm
        _ = c p + ∑ q ∈ Sy, cy q := by
              have hcp : c p = xp := by simp only [c, if_pos rfl]
              rw [hcp, hSy_sum]
        _ = (∑ q ∈ insert p Sy, c q) := by
              rw [Finset.sum_insert hpnot]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro q hq
              have hqp : q ≠ p := by
                intro hqp
                exact hpnot (hqp ▸ hq)
              simp only [c, if_neg hqp]

end Zpd.BalancedTensorRing
