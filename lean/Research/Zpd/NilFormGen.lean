/-!
# Form transport for the generic nilpotent models

This file transports the trilinear form equivalences to the `K`-valued
`Alg7Gen` encoding, completing the generic nilpotent classification bridge.
-/

import Research.Zpd.NilBridgeGen
import Research.Zpd.Dim7NilFormTransport

set_option maxHeartbeats 4000000


namespace ZpdNilFormGen

open Zpd.Dim7
open ZpdDim7Nil
open ZpdNilBridgeGen

variable {K : Type*} [Field K]

lemma isNilModel_of_formEquiv {A : Alg7Gen K}
    {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (hA : ZpdNilBridgeGen.IsNilModel A T) (h : FormEquiv T T') :
    ZpdNilBridgeGen.IsNilModel A T' := by
  obtain ⟨g, c, hc, hg⟩ := h
  obtain ⟨e, he⟩ := hA
  refine ⟨e.trans (ZpdNilForm.formN7Equiv g hc), ?_⟩
  intro x y
  change ZpdNilForm.formN7Equiv g hc (e (A.mul x y)) =
    nilMul T' (ZpdNilForm.formN7Equiv g hc (e x))
      (ZpdNilForm.formN7Equiv g hc (e y))
  rw [he]
  exact ZpdNilForm.formN7Equiv_nilMul g hc hg (e x) (e y)

theorem isIso_disjunction_of_isNilModel_pure {A : Alg7Gen K}
    {m n l : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hA : ZpdNilBridgeGen.IsNilModel A (pure3 m n l)) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) ∨ Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)) := by
  rcases pure_tensor_classification hm hn hl with h | h | h | h | h
  · exact Or.inl (isIso_of_isNilModel_formAll
      (isNilModel_of_formEquiv hA h.2))
  · exact Or.inr (Or.inl (isIso_of_isNilModel_formMN
      (isNilModel_of_formEquiv hA h.2)))
  · exact Or.inr (Or.inr (Or.inl (isIso_of_isNilModel_formML
      (isNilModel_of_formEquiv hA h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isIso_of_isNilModel_formNL
      (isNilModel_of_formEquiv hA h.2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isIso_of_isNilModel_formDist
      (isNilModel_of_formEquiv hA h.2)))))

end ZpdNilFormGen

