import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2OrthSetup

namespace Zpd.FZPDM2.M8
open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
variable {F : Type*} [Field F]

/-- `![a, b, c] = trip3 a b c` for any type. -/
lemma vec3_eq_trip3' {X : Type*} (a b c : X) :
    (![a, b, c] : Fin 3 → X) = trip3 a b c := by
  funext i; fin_cases i <;> rfl

/-- The basis-indexed coefficient array of a trilinear form `ψ` on `sl₂(F)`. -/
noncomputable def psiCoeff
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (i j k : Fin 3) : F :=
  ψ (trip3 (eb i) (eb j) (eb k))

/-- Expansion of a trilinear form in the basis `eb0, eb1, eb2`. -/
lemma psi_expand_trip3 (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (x y z : Sl2 F) :
    ψ (trip3 x y z) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        psiCoeff ψ i j k * coords x i * coords y j * coords z k := by
  -- slot-wise expansion of `x, y, z`
  let G : Fin 3 → Fin 3 → Sl2 F := fun s k =>
    match s with
    | 0 => coords x k • eb k
    | 1 => coords y k • eb k
    | _ => coords z k • eb k
  have hx : x = ∑ k : Fin 3, G 0 k := by
    rw [Fin.sum_univ_three]
    simp only [G, eb_zero, eb_one, eb_two]
    exact (eq_linComb_coords h2 x).symm
  have hy : y = ∑ k : Fin 3, G 1 k := by
    rw [Fin.sum_univ_three]
    simp only [G, eb_zero, eb_one, eb_two]
    exact (eq_linComb_coords h2 y).symm
  have hz : z = ∑ k : Fin 3, G 2 k := by
    rw [Fin.sum_univ_three]
    simp only [G, eb_zero, eb_one, eb_two]
    exact (eq_linComb_coords h2 z).symm
  have hvec : trip3 x y z = fun s : Fin 3 => ∑ k : Fin 3, G s k := by
    funext s
    fin_cases s <;> simp only [trip3_zero, trip3_one, trip3_two, G]
    · exact hx
    · exact hy
    · exact hz
  rw [hvec, MultilinearMap.map_sum]
  -- reindex the sum over `r : Fin 3 → Fin 3` by triples `(i, (j, k))`
  let e : (Fin 3 → Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3 :=
    { toFun := fun r => ((r 0, r 1), r 2)
      invFun := fun t => ![t.1.1, t.1.2, t.2]
      left_inv := by intro r; funext s; fin_cases s <;> rfl
      right_inv := by intro t; rcases t with ⟨⟨i, j⟩, k⟩; rfl }
  rw [← Equiv.sum_comp e.symm
    (fun r : Fin 3 → Fin 3 => ψ (fun s => G s (r s)))]
  rw [← Fintype.sum_prod_type
    (f := fun p : Fin 3 × Fin 3 => ∑ k : Fin 3,
      psiCoeff ψ p.1 p.2 k * coords x p.1 * coords y p.2 * coords z k)]
  rw [← Fintype.sum_prod_type
    (f := fun p : (Fin 3 × Fin 3) × Fin 3 =>
      psiCoeff ψ p.1.1 p.1.2 p.2 * coords x p.1.1 * coords y p.1.2 * coords z p.2)]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i, j⟩, k⟩ _
  -- the term at `(i,j,k)`
  have he : e.symm ((i, j), k) = ![i, j, k] := rfl
  rw [he]
  have hgs : (fun s : Fin 3 => G s (![i, j, k] s))
      = fun s : Fin 3 =>
        (match s with | 0 => coords x i | 1 => coords y j | _ => coords z k) •
          eb (![i, j, k] s) := by
    funext s; fin_cases s <;> rfl
  rw [hgs, MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply, Fin.prod_univ_three, psiCoeff]
  have hfun : (fun s : Fin 3 => eb (![i, j, k] s)) =
      (trip3 (eb i) (eb j) (eb k) : Fin 3 → Sl2 F) := by
    funext s; fin_cases s <;> rfl
  rw [hfun]
  ring

/-- Expansion of a trilinear form at a vector triple. -/
lemma psi_expand (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (x y z : Sl2 F) :
    ψ ![x, y, z] =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        psiCoeff ψ i j k * coords x i * coords y j * coords z k := by
  rw [vec3_eq_trip3']
  exact psi_expand_trip3 h2 ψ x y z

end Zpd.FZPDM2.M8
