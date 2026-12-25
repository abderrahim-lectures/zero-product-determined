/- Slice lemmas for the S1 plane bridge. -/
import Research.Zpd.AffineRankMonomialS1PlaneBridge

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Matrix

namespace ZpdAffineRank
namespace Monomial
namespace S1

lemma exists_dual_eq_one {k : Nat} (f : (Fin k → F2) →ₗ[F2] F2) (hf : f ≠ 0) :
    ∃ x : Fin k → F2, f x = 1 := by
  by_contra hno
  apply hf
  apply LinearMap.ext
  intro x
  rcases f2_eq_zero_or_one (f x) with hx | hx
  · exact hx
  · exact absurd ⟨x, hx⟩ hno

lemma finrank_ker_eq_one_of_dual {k : Nat} (f : (Fin k → F2) →ₗ[F2] F2)
    (hf : f ≠ 0) :
    Module.finrank F2 (LinearMap.ker f) + 1 = k := by
  have hsurj : Function.Surjective f := by
    intro a
    rcases f2_eq_zero_or_one a with rfl | rfl
    · exact ⟨0, by rw [map_zero]⟩
    · obtain ⟨x, hx⟩ := exists_dual_eq_one f hf
      exact ⟨x, hx⟩
  have hrange : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at h
  have h' : k = Module.finrank F2 (LinearMap.ker f) + 1 := by
    calc k = 1 + Module.finrank F2 (LinearMap.ker f) := h.symm
      _ = Module.finrank F2 (LinearMap.ker f) + 1 := Nat.add_comm 1 _
  exact h'.symm
noncomputable def pairDual {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2) :
    (Fin k → F2) →ₗ[F2] (Fin 2 → F2) :=
  LinearMap.pi (fun i : Fin 2 => if i = 0 then u else v)

lemma pairDual_apply_zero {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2) (x : Fin k → F2) :
    pairDual u v x 0 = u x := by
  change (if (0 : Fin 2) = 0 then u else v) x = u x
  rw [if_pos rfl]

lemma pairDual_apply_one {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2) (x : Fin k → F2) :
    pairDual u v x 1 = v x := by
  change (if (1 : Fin 2) = 0 then u else v) x = v x
  have h10 : (1 : Fin 2) ≠ 0 := fun h => Fin.zero_ne_one h.symm
  rw [if_neg h10]

lemma ker_pairDual {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2) :
    LinearMap.ker (pairDual u v) = LinearMap.ker u ⊓ LinearMap.ker v := by
  ext x
  constructor
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    change pairDual u v x 0 = 0 at h0
    change pairDual u v x 1 = 0 at h1
    rw [pairDual_apply_zero] at h0
    rw [pairDual_apply_one] at h1
    exact ⟨h0, h1⟩
  · intro hx
    rcases hx with ⟨h0, h1⟩
    funext i
    fin_cases i
    · change pairDual u v x 0 = 0
      rw [pairDual_apply_zero]; exact h0
    · change pairDual u v x 1 = 0
      rw [pairDual_apply_one]; exact h1

lemma exists_u1_v0 {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2)
    (hu : u ≠ 0) (huv : u ≠ v) :
    ∃ x : Fin k → F2, u x = 1 ∧ v x = 0 := by
  obtain ⟨a, ha⟩ := exists_dual_eq_one u hu
  by_cases hva : v a = 0
  · exact ⟨a, ha, hva⟩
  · have hva1 : v a = 1 := by
      rcases f2_eq_zero_or_one (v a) with h | h
      · exact absurd h hva
      · exact h
    have hex : ∃ d : Fin k → F2, u d ≠ v d := by
      by_contra hno
      apply huv
      apply LinearMap.ext
      intro x
      by_contra hx
      exact hno ⟨x, hx⟩
    obtain ⟨d, hd⟩ := hex
    rcases f2_eq_zero_or_one (u d) with hud | hud <;>
      rcases f2_eq_zero_or_one (v d) with hvd | hvd
    · exact absurd (hud.trans hvd.symm) hd
    · refine ⟨a + d, ?_, ?_⟩
      · rw [map_add, ha, hud, add_zero]
      · rw [map_add, hva1, hvd, f2_one_add_one]
    · exact ⟨d, hud, hvd⟩
    · exact absurd (hud.trans hvd.symm) hd

lemma exists_u0_v1 {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2)
    (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ x : Fin k → F2, u x = 0 ∧ v x = 1 := by
  obtain ⟨x, hx⟩ := exists_u1_v0 v u hv (fun h => huv h.symm)
  exact ⟨x, hx.2, hx.1⟩

lemma fun_fin2_eq {f g : Fin 2 → F2} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma pairDual_surjective {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Function.Surjective (pairDual u v) := by
  intro a
  have hu10 := exists_u1_v0 u v hu huv
  have hu01 := exists_u0_v1 u v hv huv
  rcases hu10 with ⟨x, hx0, hx1⟩
  rcases hu01 with ⟨y, hy0, hy1⟩
  rcases f2_eq_zero_or_one (a 0) with ha0 | ha0 <;>
    rcases f2_eq_zero_or_one (a 1) with ha1 | ha1
  · refine ⟨0, ?_⟩
    apply fun_fin2_eq
    · change pairDual u v (0 : Fin k → F2) (0 : Fin 2) = a 0
      rw [map_zero, Pi.zero_apply, ha0]
    · change pairDual u v (0 : Fin k → F2) (1 : Fin 2) = a 1
      rw [map_zero, Pi.zero_apply, ha1]
  · refine ⟨y, ?_⟩
    apply fun_fin2_eq
    · change pairDual u v y (0 : Fin 2) = a 0
      rw [pairDual_apply_zero, hy0, ha0]
    · change pairDual u v y (1 : Fin 2) = a 1
      rw [pairDual_apply_one, hy1, ha1]
  · refine ⟨x, ?_⟩
    apply fun_fin2_eq
    · change pairDual u v x (0 : Fin 2) = a 0
      rw [pairDual_apply_zero, hx0, ha0]
    · change pairDual u v x (1 : Fin 2) = a 1
      rw [pairDual_apply_one, hx1, ha1]
  · refine ⟨x + y, ?_⟩
    apply fun_fin2_eq
    · change pairDual u v (x + y) (0 : Fin 2) = a 0
      rw [map_add, Pi.add_apply, pairDual_apply_zero, pairDual_apply_zero,
        hx0, hy0, add_zero, ha0]
    · change pairDual u v (x + y) (1 : Fin 2) = a 1
      rw [map_add, Pi.add_apply, pairDual_apply_one, pairDual_apply_one,
        hx1, hy1, zero_add, ha1]

lemma finrank_ker_pairDual {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Module.finrank F2 ↥(LinearMap.ker u ⊓ LinearMap.ker v) + 2 = k := by
  have hsurj := pairDual_surjective u v hu hv huv
  have hrange : (pairDual u v).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker (pairDual u v)
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  rw [ker_pairDual] at h
  rw [Nat.add_comm]
  exact h

lemma finrank_ker_eq_two_of_range_two {k : Nat}
    (L : (Fin k → F2) →ₗ[F2] (Fin 5 → F2))
    (hL : Module.finrank F2 (LinearMap.range L) = 2) :
    Module.finrank F2 (LinearMap.ker L) + 2 = k := by
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hL, Module.finrank_fin_fun] at h
  rw [Nat.add_comm]
  exact h
lemma exists_u1_v1 {k : Nat} (u v : (Fin k → F2) →ₗ[F2] F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ x : Fin k → F2, u x = 1 ∧ v x = 1 := by
  have hsurj := pairDual_surjective u v hu hv huv
  let a : Fin 2 → F2 := fun _ => 1
  obtain ⟨x, hx⟩ := hsurj a
  have hx0 := congrFun hx (0 : Fin 2)
  have hx1 := congrFun hx (1 : Fin 2)
  change pairDual u v x (0 : Fin 2) = a 0 at hx0
  change pairDual u v x (1 : Fin 2) = a 1 at hx1
  rw [pairDual_apply_zero] at hx0
  rw [pairDual_apply_one] at hx1
  exact ⟨x, hx0, hx1⟩

lemma exists_slice_point {k : Nat}
    (u v : (Fin k → F2) →ₗ[F2] F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (L : (Fin k → F2) →ₗ[F2] (Fin 5 → F2))
    (hL : Module.finrank F2 (LinearMap.range L) = 2) :
    ∃ c : Fin k → F2, u c = 1 ∧ v c = 1 ∧ L c ≠ 0 := by
  by_contra hno
  have hall : ∀ c : Fin k → F2, u c = 1 → v c = 1 → L c = 0 := by
    intro c h1 h2
    by_contra hne
    exact hno ⟨c, h1, h2, hne⟩
  by_cases huv_eq : u = v
  · have hv_eq : v = u := huv_eq.symm
    obtain ⟨x0, hx0⟩ := exists_dual_eq_one u hu
    have hLx0 : L x0 = 0 := by
      apply hall x0 hx0
      rw [hv_eq]
      exact hx0
    have hker_le : LinearMap.ker u ≤ LinearMap.ker L := by
      intro z hz
      rw [LinearMap.mem_ker] at hz ⊢
      have huz : u (x0 + z) = 1 := by rw [map_add, hx0, hz, add_zero]
      have hvz : v (x0 + z) = 1 := by rw [hv_eq]; exact huz
      have hzero := hall (x0 + z) huz hvz
      rw [map_add, hLx0, zero_add] at hzero
      exact hzero
    have hfinle := Submodule.finrank_mono hker_le
    have h1 := finrank_ker_eq_one_of_dual u hu
    have h2 := finrank_ker_eq_two_of_range_two L hL
    have hleadd : Module.finrank F2 ↥(LinearMap.ker u) + 1 ≤
        Module.finrank F2 ↥(LinearMap.ker L) + 1 :=
      Nat.add_le_add_right hfinle 1
    have hlt : Module.finrank F2 ↥(LinearMap.ker L) + 1 <
        Module.finrank F2 ↥(LinearMap.ker L) + 2 :=
      Nat.lt_succ_self _
    have hcontra : k < k := by
      calc k = Module.finrank F2 ↥(LinearMap.ker u) + 1 := h1.symm
        _ ≤ Module.finrank F2 ↥(LinearMap.ker L) + 1 := hleadd
        _ < Module.finrank F2 ↥(LinearMap.ker L) + 2 := hlt
        _ = k := h2
    exact Nat.lt_irrefl k hcontra
  · have huv : u ≠ v := fun heq => huv_eq heq
    obtain ⟨x0, hx0u, hx0v⟩ := exists_u1_v1 u v hu hv huv
    have hLx0 : L x0 = 0 := hall x0 hx0u hx0v
    have hker_le : (LinearMap.ker u ⊓ LinearMap.ker v : Submodule F2 (Fin k → F2)) ≤
        LinearMap.ker L := by
      intro z hz
      rw [Submodule.mem_inf] at hz
      rw [LinearMap.mem_ker] at hz ⊢
      rcases hz with ⟨hzu, hzv⟩
      have huz : u (x0 + z) = 1 := by rw [map_add, hx0u, hzu, add_zero]
      have hvz : v (x0 + z) = 1 := by rw [map_add, hx0v, hzv, add_zero]
      have hzero := hall (x0 + z) huz hvz
      rw [map_add, hLx0, zero_add] at hzero
      exact hzero
    have hpairfin := finrank_ker_pairDual u v hu hv huv
    have hLfin := finrank_ker_eq_two_of_range_two L hL
    have hlefin := Submodule.finrank_mono hker_le
    have hadd : Module.finrank F2 ↥(LinearMap.ker u ⊓ LinearMap.ker v) + 2 =
        Module.finrank F2 ↥(LinearMap.ker L) + 2 := hpairfin.trans hLfin.symm
    have heqfin : Module.finrank F2 ↥(LinearMap.ker u ⊓ LinearMap.ker v) =
        Module.finrank F2 ↥(LinearMap.ker L) := Nat.add_right_cancel hadd
    have hinf_eq : (LinearMap.ker u ⊓ LinearMap.ker v : Submodule F2 (Fin k → F2)) =
        LinearMap.ker L := Submodule.eq_of_le_of_finrank_eq hker_le heqfin
    have hx0ker : x0 ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; exact hLx0
    rw [← hinf_eq] at hx0ker
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hx0ker
    have hzero : u x0 = 0 := hx0ker.1
    rw [hx0u] at hzero
    exact one_ne_zero hzero

end S1
end Monomial
end ZpdAffineRank
