/-!
# Trilinear models for `Alg7Gen`

This file defines the nilpotent trilinear model `IsNilModel` for the `K`-valued
`Alg7Gen` encoding and proves the basic closure lemmas used by the generic
nilpotent classification.
-/

import Research.Zpd.Dim7NilBridge
import Research.Zpd.Dim7GenModels

set_option maxHeartbeats 4000000


namespace ZpdNilBridgeGen

open Zpd.Dim7
open ZpdDim7Nil

variable {K : Type*} [Field K]

/-- A `K`-valued table presented by the trilinear multiplication `nilMul T`. -/
def IsNilModel (A : Alg7Gen K)
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) : Prop :=
  ∃ e : V7 K ≃ₗ[K] N7 K,
    ∀ x y : V7 K, e (A.mul x y) = nilMul T (e x) (e y)

lemma isIso_of_isNilModel {A B : Alg7Gen K}
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hA : IsNilModel A T)
    (hB : ∀ x y : N7 K,
      ZpdNilBridge.n7Equiv (nilMul T x y) =
        B.mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)) :
    Zpd.Dim7Gen.IsIso A B := by
  obtain ⟨e, he⟩ := hA
  refine ⟨e.trans ZpdNilBridge.n7Equiv, ?_⟩
  intro x y
  change ZpdNilBridge.n7Equiv (e (A.mul x y)) =
    B.mul (ZpdNilBridge.n7Equiv (e x)) (ZpdNilBridge.n7Equiv (e y))
  rw [he]
  exact hB (e x) (e y)

lemma n7Equiv_nilMul_formAll (x y : N7 K) :
    ZpdNilBridge.n7Equiv (nilMul (formAll (K := K)) x y) =
      (Zpd.Dim7Gen.mNall (K := K)).mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y) := by
  change ZpdNilBridge.n7Equiv (nilMul (formAll (K := K)) x y) =
    (Alg7Gen.ofAlg7 (Nall (K := K))).mul
      (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)
  rw [Alg7Gen.ofAlg7_mul]
  exact ZpdNilBridge.n7Equiv_nilMul_formAll x y

lemma n7Equiv_nilMul_formMN (x y : N7 K) :
    ZpdNilBridge.n7Equiv (nilMul (formMN (K := K)) x y) =
      (Zpd.Dim7Gen.mNmn (K := K)).mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y) := by
  change ZpdNilBridge.n7Equiv (nilMul (formMN (K := K)) x y) =
    (Alg7Gen.ofAlg7 (Nmn (K := K))).mul
      (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)
  rw [Alg7Gen.ofAlg7_mul]
  exact ZpdNilBridge.n7Equiv_nilMul_formMN x y

lemma n7Equiv_nilMul_formML (x y : N7 K) :
    ZpdNilBridge.n7Equiv (nilMul (formML (K := K)) x y) =
      (Zpd.Dim7Gen.mNml (K := K)).mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y) := by
  change ZpdNilBridge.n7Equiv (nilMul (formML (K := K)) x y) =
    (Alg7Gen.ofAlg7 (Nml (K := K))).mul
      (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)
  rw [Alg7Gen.ofAlg7_mul]
  exact ZpdNilBridge.n7Equiv_nilMul_formML x y

lemma n7Equiv_nilMul_formNL (x y : N7 K) :
    ZpdNilBridge.n7Equiv (nilMul (formNL (K := K)) x y) =
      (Zpd.Dim7Gen.mNnl (K := K)).mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y) := by
  change ZpdNilBridge.n7Equiv (nilMul (formNL (K := K)) x y) =
    (Alg7Gen.ofAlg7 (Nnl (K := K))).mul
      (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)
  rw [Alg7Gen.ofAlg7_mul]
  exact ZpdNilBridge.n7Equiv_nilMul_formNL x y

lemma n7Equiv_nilMul_formDist (x y : N7 K) :
    ZpdNilBridge.n7Equiv (nilMul (formDist (K := K)) x y) =
      (Zpd.Dim7Gen.mNdist (K := K)).mul (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y) := by
  change ZpdNilBridge.n7Equiv (nilMul (formDist (K := K)) x y) =
    (Alg7Gen.ofAlg7 (Ndist (K := K))).mul
      (ZpdNilBridge.n7Equiv x) (ZpdNilBridge.n7Equiv y)
  rw [Alg7Gen.ofAlg7_mul]
  exact ZpdNilBridge.n7Equiv_nilMul_formDist x y

theorem isIso_of_isNilModel_formAll {A : Alg7Gen K}
    (h : IsNilModel A (formAll (K := K))) : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNall (K := K)) :=
  isIso_of_isNilModel formAll h n7Equiv_nilMul_formAll

theorem isIso_of_isNilModel_formMN {A : Alg7Gen K}
    (h : IsNilModel A (formMN (K := K))) : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNmn (K := K)) :=
  isIso_of_isNilModel formMN h n7Equiv_nilMul_formMN

theorem isIso_of_isNilModel_formML {A : Alg7Gen K}
    (h : IsNilModel A (formML (K := K))) : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNml (K := K)) :=
  isIso_of_isNilModel formML h n7Equiv_nilMul_formML

theorem isIso_of_isNilModel_formNL {A : Alg7Gen K}
    (h : IsNilModel A (formNL (K := K))) : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNnl (K := K)) :=
  isIso_of_isNilModel formNL h n7Equiv_nilMul_formNL

theorem isIso_of_isNilModel_formDist {A : Alg7Gen K}
    (h : IsNilModel A (formDist (K := K))) : Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mNdist (K := K)) :=
  isIso_of_isNilModel formDist h n7Equiv_nilMul_formDist

end ZpdNilBridgeGen

