import Research.Zpd.FzpdM2SwarmSymmetry

/-!
# `f`-ZPD is invariant under simultaneous invertible conjugation

For `P Q = 1` and `Q P = 1`, the map `x ↦ P * x * Q` is an
invertible linear output transformation.  Simultaneous conjugation of the
inputs preserves the zero locus of every multilinear evaluation.  Hence a
zero-preserving functional can be used unchanged; only the final functional
in an `f`-ZPD factorization has to be conjugated.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.Conjugation

open Zpd Zpd.FzpdM2 Zpd.FZPDM2.M8

variable {F : Type*} [Field F] {m : ℕ}

/-- Evaluation of a coefficient form after simultaneous two-sided
conjugation of every input and of its output. -/
noncomputable def conjInput (P Q : M2 F) (f : Equiv.Perm (Fin m) → F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F) :=
  (evalMap f).compLinearMap (fun _ => conjLin P Q)

/-- The conjugated evaluation is the output conjugate of the original one. -/
lemma conjInput_apply (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    conjInput P Q f x = P * evalMap f x * Q := by
  exact evalMap_conjTuple P Q hPQ hQP f x

/-- Simultaneous invertible conjugation preserves and reflects zeros. -/
lemma conjInput_eq_zero_iff (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Equiv.Perm (Fin m) → F) (x : Fin m → M2 F) :
    conjInput P Q f x = 0 ↔ evalMap f x = 0 := by
  exact evalMap_conjTuple_eq_zero_iff P Q hPQ hQP f x

/-- Invertible simultaneous conjugation preserves `f`-ZPD.  A
zero-preserving functional is fed to the original factorization unchanged;
the resulting final functional is conjugated on the other side. -/
theorem isFZPD_conjInput (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {f : Equiv.Perm (Fin m) → F} (hf : IsFZPDGen f) :
    Zpd.IsFZPD (K := F) (A := M2 F) m (conjInput P Q f) := by
  intro φ hφ
  obtain ⟨τ, hτ⟩ := hf φ (by
    intro x hx
    apply hφ x
    exact (conjInput_eq_zero_iff P Q hPQ hQP f x).mpr hx)
  refine ⟨τ.comp (conjLin Q P), fun x => ?_⟩
  change φ x = τ (conjLin Q P (conjInput P Q f x))
  rw [conjInput_apply P Q hPQ hQP]
  change φ x = τ (conjLin Q P (conjLin P Q (evalMap f x)))
  rw [conjLin_conjLin P Q hPQ hQP]
  exact hτ x

/-- The conjugated and original `f`-ZPD properties are equivalent. -/
theorem isFZPD_conjInput_iff (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Equiv.Perm (Fin m) → F) :
    Zpd.IsFZPD (K := F) (A := M2 F) m (conjInput P Q f) ↔ IsFZPDGen f := by
  constructor
  · intro hg φ hφ
    obtain ⟨τ, hτ⟩ := hg φ (by
      intro x hx
      apply hφ x
      exact (conjInput_eq_zero_iff P Q hPQ hQP f x).mp hx)
    refine ⟨τ.comp (conjLin P Q), fun x => ?_⟩
    change φ x = τ (conjLin P Q (evalMap f x))
    change φ x = τ (P * evalMap f x * Q)
    rw [← conjInput_apply P Q hPQ hQP]
    exact hτ x
  · exact isFZPD_conjInput P Q hPQ hQP

/-- Negativity is likewise invariant under simultaneous conjugation. -/
theorem not_isFZPD_conjInput_iff (P Q : M2 F) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Equiv.Perm (Fin m) → F) :
    (¬ Zpd.IsFZPD (K := F) (A := M2 F) m (conjInput P Q f)) ↔
      ¬ IsFZPDGen f := by
  exact not_congr (isFZPD_conjInput_iff P Q hPQ hQP f)

#print axioms Zpd.FZPDM2.Conjugation.conjInput
#print axioms Zpd.FZPDM2.Conjugation.conjInput_apply
#print axioms Zpd.FZPDM2.Conjugation.conjInput_eq_zero_iff
#print axioms Zpd.FZPDM2.Conjugation.isFZPD_conjInput
#print axioms Zpd.FZPDM2.Conjugation.isFZPD_conjInput_iff
#print axioms Zpd.FZPDM2.Conjugation.not_isFZPD_conjInput_iff

end Zpd.FZPDM2.Conjugation
