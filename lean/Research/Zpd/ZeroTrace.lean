import Research.Zpd.ZeroTraceLocal1
import Research.Zpd.ZeroTraceLocal2
import Research.Zpd.ZeroTraceLocal3
import Research.Zpd.ZeroTraceLocal4
import Research.Zpd.ZeroTraceLocal5
import Research.Zpd.ZeroTraceLocal6
import Research.Zpd.ZeroTraceLocal7
import Research.Zpd.ZeroTraceLocal8
import Research.Zpd.ZeroTraceLocal9
import Research.Zpd.ZeroTraceLocal10
import Research.Zpd.ZeroTraceLocal11
import Research.Zpd.ZeroTraceLocal12
import Research.Zpd.ZeroTraceLocal13
import Research.Zpd.ZeroTraceLocal14
import Research.Zpd.ZeroTraceLocal15
import Research.Zpd.ZeroTraceLocal16
import Research.Zpd.ZeroTraceMod2

/-!
# The zero-trace-pair theorem

This module assembles the local lifts and the characteristic-two certificate into `paper_thm_zero_trace_pair`.
-/

namespace Zpd.FzpdM2.ZeroTrace

variable {F : Type*} [Field F]

lemma cover_mask_1 (α : P3c F) (hzero0 : fac 0 α ≠ 0) (hzero1 : fac 1 α = 0) (hzero2 : fac 2 α = 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 5 α * fac 13 α = 0 := by

    have hq' := hq 0
    change fac 0 α * fac 5 α * fac 13 α = 0 at hq'

    have hq'' : fac 0 α * (fac 5 α * fac 13 α) = 0 := by
      calc
        _ = fac 0 α * fac 5 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hp1 : fac 8 α * fac 16 α = 0 := by

    have hq' := hq 1
    change fac 0 α * fac 8 α * fac 16 α = 0 at hq'

    have hq'' : fac 0 α * (fac 8 α * fac 16 α) = 0 := by
      calc
        _ = fac 0 α * fac 8 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hf12 : fac 12 α = 0 := by

    have hq' := hq 2
    change fac 0 α * fac 12 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero0

  rcases mul_eq_zero.mp hp0 with hf5 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          exact cover_local_1_5_8 α hf5 hf8 hf12 hzero1 hzero2 hchar
      ·
          exact cover_local_1_5_16 α hf5 hf16 hf12 hzero1 hzero2 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          exact cover_local_1_13_8 α hf13 hf8 hf12 hzero1 hzero2 hchar
      ·
          exact cover_local_1_13_16 α hf13 hf16 hf12 hzero1 hzero2 hchar

lemma cover_mask_2 (α : P3c F) (hzero0 : fac 0 α = 0) (hzero1 : fac 1 α ≠ 0) (hzero2 : fac 2 α = 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 4 α * fac 13 α = 0 := by

    have hq' := hq 3
    change fac 1 α * fac 4 α * fac 13 α = 0 at hq'

    have hq'' : fac 1 α * (fac 4 α * fac 13 α) = 0 := by
      calc
        _ = fac 1 α * fac 4 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hp1 : fac 11 α * fac 17 α = 0 := by

    have hq' := hq 4
    change fac 1 α * fac 11 α * fac 17 α = 0 at hq'

    have hq'' : fac 1 α * (fac 11 α * fac 17 α) = 0 := by
      calc
        _ = fac 1 α * fac 11 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hf14 : fac 14 α = 0 := by

    have hq' := hq 5
    change fac 1 α * fac 14 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero1

  rcases mul_eq_zero.mp hp0 with hf4 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf11 | hf17
      ·
          exact cover_local_2_4_11 α hf4 hf11 hf14 hzero0 hzero2 hchar
      ·
          exact cover_local_2_4_17 α hf4 hf17 hf14 hzero0 hzero2 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf11 | hf17
      ·
          exact cover_local_2_13_11 α hf13 hf11 hf14 hzero0 hzero2 hchar
      ·
          exact cover_local_2_13_17 α hf13 hf17 hf14 hzero0 hzero2 hchar

lemma cover_mask_3 (α : P3c F) (hzero0 : fac 0 α ≠ 0) (hzero1 : fac 1 α ≠ 0) (hzero2 : fac 2 α = 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 5 α * fac 13 α = 0 := by

    have hq' := hq 0
    change fac 0 α * fac 5 α * fac 13 α = 0 at hq'

    have hq'' : fac 0 α * (fac 5 α * fac 13 α) = 0 := by
      calc
        _ = fac 0 α * fac 5 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hp1 : fac 8 α * fac 16 α = 0 := by

    have hq' := hq 1
    change fac 0 α * fac 8 α * fac 16 α = 0 at hq'

    have hq'' : fac 0 α * (fac 8 α * fac 16 α) = 0 := by
      calc
        _ = fac 0 α * fac 8 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hf12 : fac 12 α = 0 := by

    have hq' := hq 2
    change fac 0 α * fac 12 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero0

  have hp2 : fac 4 α * fac 13 α = 0 := by

    have hq' := hq 3
    change fac 1 α * fac 4 α * fac 13 α = 0 at hq'

    have hq'' : fac 1 α * (fac 4 α * fac 13 α) = 0 := by
      calc
        _ = fac 1 α * fac 4 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hp3 : fac 11 α * fac 17 α = 0 := by

    have hq' := hq 4
    change fac 1 α * fac 11 α * fac 17 α = 0 at hq'

    have hq'' : fac 1 α * (fac 11 α * fac 17 α) = 0 := by
      calc
        _ = fac 1 α * fac 11 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hf14 : fac 14 α = 0 := by

    have hq' := hq 5
    change fac 1 α * fac 14 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero1

  rcases mul_eq_zero.mp hp0 with hf5 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_5_8_4_11 α hf5 hf8 hf4 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_5_8_4_17 α hf5 hf8 hf4 hf17 hf12 hf14 hzero2 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_5_8_13_11 α hf5 hf8 hf13 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_5_8_13_17 α hf5 hf8 hf13 hf17 hf12 hf14 hzero2 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_5_16_4_11 α hf5 hf16 hf4 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_5_16_4_17 α hf5 hf16 hf4 hf17 hf12 hf14 hzero2 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_5_16_13_11 α hf5 hf16 hf13 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_5_16_13_17 α hf5 hf16 hf13 hf17 hf12 hf14 hzero2 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_13_8_4_11 α hf13 hf8 hf4 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_13_8_4_17 α hf13 hf8 hf4 hf17 hf12 hf14 hzero2 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_13_8_13_11 α hf13 hf8 hf13 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_13_8_13_17 α hf13 hf8 hf13 hf17 hf12 hf14 hzero2 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_13_16_4_11 α hf13 hf16 hf4 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_13_16_4_17 α hf13 hf16 hf4 hf17 hf12 hf14 hzero2 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  exact cover_local_3_13_16_13_11 α hf13 hf16 hf13 hf11 hf12 hf14 hzero2 hchar
              ·
                  exact cover_local_3_13_16_13_17 α hf13 hf16 hf13 hf17 hf12 hf14 hzero2 hchar

lemma cover_mask_4 (α : P3c F) (hzero0 : fac 0 α = 0) (hzero1 : fac 1 α = 0) (hzero2 : fac 2 α ≠ 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 7 α * fac 16 α = 0 := by

    have hq' := hq 6
    change fac 2 α * fac 7 α * fac 16 α = 0 at hq'

    have hq'' : fac 2 α * (fac 7 α * fac 16 α) = 0 := by
      calc
        _ = fac 2 α * fac 7 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hp1 : fac 10 α * fac 17 α = 0 := by

    have hq' := hq 7
    change fac 2 α * fac 10 α * fac 17 α = 0 at hq'

    have hq'' : fac 2 α * (fac 10 α * fac 17 α) = 0 := by
      calc
        _ = fac 2 α * fac 10 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hf15 : fac 15 α = 0 := by

    have hq' := hq 8
    change fac 2 α * fac 15 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero2

  rcases mul_eq_zero.mp hp0 with hf7 | hf16
  ·
      rcases mul_eq_zero.mp hp1 with hf10 | hf17
      ·
          exact cover_local_4_7_10 α hf7 hf10 hf15 hzero0 hzero1 hchar
      ·
          exact cover_local_4_7_17 α hf7 hf17 hf15 hzero0 hzero1 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf10 | hf17
      ·
          exact cover_local_4_16_10 α hf16 hf10 hf15 hzero0 hzero1 hchar
      ·
          exact cover_local_4_16_17 α hf16 hf17 hf15 hzero0 hzero1 hchar

lemma cover_mask_5 (α : P3c F) (hzero0 : fac 0 α ≠ 0) (hzero1 : fac 1 α = 0) (hzero2 : fac 2 α ≠ 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 5 α * fac 13 α = 0 := by

    have hq' := hq 0
    change fac 0 α * fac 5 α * fac 13 α = 0 at hq'

    have hq'' : fac 0 α * (fac 5 α * fac 13 α) = 0 := by
      calc
        _ = fac 0 α * fac 5 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hp1 : fac 8 α * fac 16 α = 0 := by

    have hq' := hq 1
    change fac 0 α * fac 8 α * fac 16 α = 0 at hq'

    have hq'' : fac 0 α * (fac 8 α * fac 16 α) = 0 := by
      calc
        _ = fac 0 α * fac 8 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hf12 : fac 12 α = 0 := by

    have hq' := hq 2
    change fac 0 α * fac 12 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero0

  have hp2 : fac 7 α * fac 16 α = 0 := by

    have hq' := hq 6
    change fac 2 α * fac 7 α * fac 16 α = 0 at hq'

    have hq'' : fac 2 α * (fac 7 α * fac 16 α) = 0 := by
      calc
        _ = fac 2 α * fac 7 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hp3 : fac 10 α * fac 17 α = 0 := by

    have hq' := hq 7
    change fac 2 α * fac 10 α * fac 17 α = 0 at hq'

    have hq'' : fac 2 α * (fac 10 α * fac 17 α) = 0 := by
      calc
        _ = fac 2 α * fac 10 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hf15 : fac 15 α = 0 := by

    have hq' := hq 8
    change fac 2 α * fac 15 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero2

  rcases mul_eq_zero.mp hp0 with hf5 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_5_8_7_10 α hf5 hf8 hf7 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_5_8_7_17 α hf5 hf8 hf7 hf17 hf12 hf15 hzero1 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_5_8_16_10 α hf5 hf8 hf16 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_5_8_16_17 α hf5 hf8 hf16 hf17 hf12 hf15 hzero1 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_5_16_7_10 α hf5 hf16 hf7 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_5_16_7_17 α hf5 hf16 hf7 hf17 hf12 hf15 hzero1 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_5_16_16_10 α hf5 hf16 hf16 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_5_16_16_17 α hf5 hf16 hf16 hf17 hf12 hf15 hzero1 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_13_8_7_10 α hf13 hf8 hf7 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_13_8_7_17 α hf13 hf8 hf7 hf17 hf12 hf15 hzero1 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_13_8_16_10 α hf13 hf8 hf16 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_13_8_16_17 α hf13 hf8 hf16 hf17 hf12 hf15 hzero1 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_13_16_7_10 α hf13 hf16 hf7 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_13_16_7_17 α hf13 hf16 hf7 hf17 hf12 hf15 hzero1 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_5_13_16_16_10 α hf13 hf16 hf16 hf10 hf12 hf15 hzero1 hchar
              ·
                  exact cover_local_5_13_16_16_17 α hf13 hf16 hf16 hf17 hf12 hf15 hzero1 hchar

lemma cover_mask_6 (α : P3c F) (hzero0 : fac 0 α = 0) (hzero1 : fac 1 α ≠ 0) (hzero2 : fac 2 α ≠ 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 4 α * fac 13 α = 0 := by

    have hq' := hq 3
    change fac 1 α * fac 4 α * fac 13 α = 0 at hq'

    have hq'' : fac 1 α * (fac 4 α * fac 13 α) = 0 := by
      calc
        _ = fac 1 α * fac 4 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hp1 : fac 11 α * fac 17 α = 0 := by

    have hq' := hq 4
    change fac 1 α * fac 11 α * fac 17 α = 0 at hq'

    have hq'' : fac 1 α * (fac 11 α * fac 17 α) = 0 := by
      calc
        _ = fac 1 α * fac 11 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hf14 : fac 14 α = 0 := by

    have hq' := hq 5
    change fac 1 α * fac 14 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero1

  have hp2 : fac 7 α * fac 16 α = 0 := by

    have hq' := hq 6
    change fac 2 α * fac 7 α * fac 16 α = 0 at hq'

    have hq'' : fac 2 α * (fac 7 α * fac 16 α) = 0 := by
      calc
        _ = fac 2 α * fac 7 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hp3 : fac 10 α * fac 17 α = 0 := by

    have hq' := hq 7
    change fac 2 α * fac 10 α * fac 17 α = 0 at hq'

    have hq'' : fac 2 α * (fac 10 α * fac 17 α) = 0 := by
      calc
        _ = fac 2 α * fac 10 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hf15 : fac 15 α = 0 := by

    have hq' := hq 8
    change fac 2 α * fac 15 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero2

  rcases mul_eq_zero.mp hp0 with hf4 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf11 | hf17
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_4_11_7_10 α hf4 hf11 hf7 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_4_11_7_17 α hf4 hf11 hf7 hf17 hf14 hf15 hzero0 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_4_11_16_10 α hf4 hf11 hf16 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_4_11_16_17 α hf4 hf11 hf16 hf17 hf14 hf15 hzero0 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_4_17_7_10 α hf4 hf17 hf7 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_4_17_7_17 α hf4 hf17 hf7 hf17 hf14 hf15 hzero0 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_4_17_16_10 α hf4 hf17 hf16 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_4_17_16_17 α hf4 hf17 hf16 hf17 hf14 hf15 hzero0 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf11 | hf17
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_13_11_7_10 α hf13 hf11 hf7 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_13_11_7_17 α hf13 hf11 hf7 hf17 hf14 hf15 hzero0 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_13_11_16_10 α hf13 hf11 hf16 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_13_11_16_17 α hf13 hf11 hf16 hf17 hf14 hf15 hzero0 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf7 | hf16
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_13_17_7_10 α hf13 hf17 hf7 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_13_17_7_17 α hf13 hf17 hf7 hf17 hf14 hf15 hzero0 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf10 | hf17
              ·
                  exact cover_local_6_13_17_16_10 α hf13 hf17 hf16 hf10 hf14 hf15 hzero0 hchar
              ·
                  exact cover_local_6_13_17_16_17 α hf13 hf17 hf16 hf17 hf14 hf15 hzero0 hchar

lemma cover_mask_7 (α : P3c F) (hzero0 : fac 0 α ≠ 0) (hzero1 : fac 1 α ≠ 0) (hzero2 : fac 2 α ≠ 0) (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  have hp0 : fac 5 α * fac 13 α = 0 := by

    have hq' := hq 0
    change fac 0 α * fac 5 α * fac 13 α = 0 at hq'

    have hq'' : fac 0 α * (fac 5 α * fac 13 α) = 0 := by
      calc
        _ = fac 0 α * fac 5 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hp1 : fac 8 α * fac 16 α = 0 := by

    have hq' := hq 1
    change fac 0 α * fac 8 α * fac 16 α = 0 at hq'

    have hq'' : fac 0 α * (fac 8 α * fac 16 α) = 0 := by
      calc
        _ = fac 0 α * fac 8 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero0

  have hf12 : fac 12 α = 0 := by

    have hq' := hq 2
    change fac 0 α * fac 12 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero0

  have hp2 : fac 4 α * fac 13 α = 0 := by

    have hq' := hq 3
    change fac 1 α * fac 4 α * fac 13 α = 0 at hq'

    have hq'' : fac 1 α * (fac 4 α * fac 13 α) = 0 := by
      calc
        _ = fac 1 α * fac 4 α * fac 13 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hp3 : fac 11 α * fac 17 α = 0 := by

    have hq' := hq 4
    change fac 1 α * fac 11 α * fac 17 α = 0 at hq'

    have hq'' : fac 1 α * (fac 11 α * fac 17 α) = 0 := by
      calc
        _ = fac 1 α * fac 11 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero1

  have hf14 : fac 14 α = 0 := by

    have hq' := hq 5
    change fac 1 α * fac 14 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero1

  have hp4 : fac 7 α * fac 16 α = 0 := by

    have hq' := hq 6
    change fac 2 α * fac 7 α * fac 16 α = 0 at hq'

    have hq'' : fac 2 α * (fac 7 α * fac 16 α) = 0 := by
      calc
        _ = fac 2 α * fac 7 α * fac 16 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hp5 : fac 10 α * fac 17 α = 0 := by

    have hq' := hq 7
    change fac 2 α * fac 10 α * fac 17 α = 0 at hq'

    have hq'' : fac 2 α * (fac 10 α * fac 17 α) = 0 := by
      calc
        _ = fac 2 α * fac 10 α * fac 17 α := by ring
        _ = 0 := hq'

    exact (mul_eq_zero.mp hq'').resolve_left hzero2

  have hf15 : fac 15 α = 0 := by

    have hq' := hq 8
    change fac 2 α * fac 15 α = 0 at hq'

    exact (mul_eq_zero.mp hq').resolve_left hzero2

  rcases mul_eq_zero.mp hp0 with hf5 | hf13
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_4_11_7_10 α hf5 hf8 hf4 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_4_11_7_17 α hf5 hf8 hf4 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_4_11_16_10 α hf5 hf8 hf4 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_4_11_16_17 α hf5 hf8 hf4 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_4_17_7_10 α hf5 hf8 hf4 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_4_17_7_17 α hf5 hf8 hf4 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_4_17_16_10 α hf5 hf8 hf4 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_4_17_16_17 α hf5 hf8 hf4 hf17 hf16 hf17 hf12 hf14 hf15 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_13_11_7_10 α hf5 hf8 hf13 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_13_11_7_17 α hf5 hf8 hf13 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_13_11_16_10 α hf5 hf8 hf13 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_13_11_16_17 α hf5 hf8 hf13 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_13_17_7_10 α hf5 hf8 hf13 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_13_17_7_17 α hf5 hf8 hf13 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_8_13_17_16_10 α hf5 hf8 hf13 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_8_13_17_16_17 α hf5 hf8 hf13 hf17 hf16 hf17 hf12 hf14 hf15 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_4_11_7_10 α hf5 hf16 hf4 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_4_11_7_17 α hf5 hf16 hf4 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_4_11_16_10 α hf5 hf16 hf4 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_4_11_16_17 α hf5 hf16 hf4 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_4_17_7_10 α hf5 hf16 hf4 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_4_17_7_17 α hf5 hf16 hf4 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_4_17_16_10 α hf5 hf16 hf4 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_4_17_16_17 α hf5 hf16 hf4 hf17 hf16 hf17 hf12 hf14 hf15 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_13_11_7_10 α hf5 hf16 hf13 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_13_11_7_17 α hf5 hf16 hf13 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_13_11_16_10 α hf5 hf16 hf13 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_13_11_16_17 α hf5 hf16 hf13 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_13_17_7_10 α hf5 hf16 hf13 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_13_17_7_17 α hf5 hf16 hf13 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_5_16_13_17_16_10 α hf5 hf16 hf13 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_5_16_13_17_16_17 α hf5 hf16 hf13 hf17 hf16 hf17 hf12 hf14 hf15 hchar
  ·
      rcases mul_eq_zero.mp hp1 with hf8 | hf16
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_4_11_7_10 α hf13 hf8 hf4 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_4_11_7_17 α hf13 hf8 hf4 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_4_11_16_10 α hf13 hf8 hf4 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_4_11_16_17 α hf13 hf8 hf4 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_4_17_7_10 α hf13 hf8 hf4 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_4_17_7_17 α hf13 hf8 hf4 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_4_17_16_10 α hf13 hf8 hf4 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_4_17_16_17 α hf13 hf8 hf4 hf17 hf16 hf17 hf12 hf14 hf15 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_13_11_7_10 α hf13 hf8 hf13 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_13_11_7_17 α hf13 hf8 hf13 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_13_11_16_10 α hf13 hf8 hf13 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_13_11_16_17 α hf13 hf8 hf13 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_13_17_7_10 α hf13 hf8 hf13 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_13_17_7_17 α hf13 hf8 hf13 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_8_13_17_16_10 α hf13 hf8 hf13 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_8_13_17_16_17 α hf13 hf8 hf13 hf17 hf16 hf17 hf12 hf14 hf15 hchar
      ·
          rcases mul_eq_zero.mp hp2 with hf4 | hf13
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_4_11_7_10 α hf13 hf16 hf4 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_4_11_7_17 α hf13 hf16 hf4 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_4_11_16_10 α hf13 hf16 hf4 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_4_11_16_17 α hf13 hf16 hf4 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_4_17_7_10 α hf13 hf16 hf4 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_4_17_7_17 α hf13 hf16 hf4 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_4_17_16_10 α hf13 hf16 hf4 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_4_17_16_17 α hf13 hf16 hf4 hf17 hf16 hf17 hf12 hf14 hf15 hchar
          ·
              rcases mul_eq_zero.mp hp3 with hf11 | hf17
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_13_11_7_10 α hf13 hf16 hf13 hf11 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_13_11_7_17 α hf13 hf16 hf13 hf11 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_13_11_16_10 α hf13 hf16 hf13 hf11 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_13_11_16_17 α hf13 hf16 hf13 hf11 hf16 hf17 hf12 hf14 hf15 hchar
              ·
                  rcases mul_eq_zero.mp hp4 with hf7 | hf16
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_13_17_7_10 α hf13 hf16 hf13 hf17 hf7 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_13_17_7_17 α hf13 hf16 hf13 hf17 hf7 hf17 hf12 hf14 hf15 hchar
                  ·
                      rcases mul_eq_zero.mp hp5 with hf10 | hf17
                      ·
                          exact cover_local_7_13_16_13_17_16_10 α hf13 hf16 hf13 hf17 hf16 hf10 hf12 hf14 hf15 hchar
                      ·
                          exact cover_local_7_13_16_13_17_16_17 α hf13 hf16 hf13 hf17 hf16 hf17 hf12 hf14 hf15 hchar

lemma sum3_eq_fac012 (α : P3c F) : sum3 α = fac 0 α + fac 1 α + fac 2 α := by
  simp [sum3, fac, Fin.sum_univ_six]
  ring

lemma cover_D_eq_zero (α : P3c F) (hS : sum3 α ≠ 0)
    (hq : ∀ k : Fin 9, Qfac k α = 0) (hchar : (2 : F) ≠ 0) :
    fac 3 α * fac 6 α * fac 9 α = 0 := by

  by_cases hzero0 : fac 0 α = 0

  · by_cases hzero1 : fac 1 α = 0

    · by_cases hzero2 : fac 2 α = 0

      · exfalso
        apply hS
        rw [sum3_eq_fac012, hzero0, hzero1, hzero2]
        ring

      · exact cover_mask_4 α hzero0 hzero1 hzero2 hq hchar

    · by_cases hzero2 : fac 2 α = 0

      · exact cover_mask_2 α hzero0 hzero1 hzero2 hq hchar

      · exact cover_mask_6 α hzero0 hzero1 hzero2 hq hchar

  · by_cases hzero1 : fac 1 α = 0

    · by_cases hzero2 : fac 2 α = 0

      · exact cover_mask_1 α hzero0 hzero1 hzero2 hq hchar

      · exact cover_mask_5 α hzero0 hzero1 hzero2 hq hchar

    · by_cases hzero2 : fac 2 α = 0

      · exact cover_mask_3 α hzero0 hzero1 hzero2 hq hchar

      · exact cover_mask_7 α hzero0 hzero1 hzero2 hq hchar

/-- At the identity triple, evaluation is the coefficient sum times the identity. -/
lemma eval3_one (α : P3c F) :
    eval3At α (1 : M2 F) (1 : M2 F) (1 : M2 F) = sum3 α • (1 : M2 F) := by
  rw [eval3_paper]
  simp only [one_mul, mul_one]
  rw [sum3, Fin.sum_univ_six]
  module

lemma tracePair_one : tracePair (1 : M2 F) (1 : M2 F) (1 : M2 F) = (2, 2) := by
  apply Prod.ext <;>
    simp [tracePair, traceM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The nonzero-sum case of the zero-with-nonzero-trace-pair theorem. -/
lemma good_of_sum3_ne (α : P3c F) (hS : sum3 α ≠ 0) : Good α := by
  by_contra hNo
  have h3 := fac3_ne_of_bad α hS hNo
  have h6 := fac6_ne_of_bad α hS hNo
  have h9 := fac9_ne_of_bad α hS hNo
  have hprod : sum3 α * fac 3 α * fac 6 α * fac 9 α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hS h3) h6) h9
  by_cases hchar : (2 : F) = 0
  · have hc := cert_mod2 α hchar
    simp only [Qfac_zero_of_bad α hS hNo, mul_zero, add_zero, zero_add] at hc
    exact hprod hc
  · have hc := cover_D_eq_zero α hS (Qfac_zero_of_bad α hS hNo) hchar
    have hz : sum3 α * fac 3 α * fac 6 α * fac 9 α = 0 := by
      calc
        _ = sum3 α * (fac 3 α * fac 6 α * fac 9 α) := by ring
        _ = 0 := by simp only [hc, mul_zero]
    exact hprod hz

/-- `thm:zero-trace-pair`. -/
theorem paper_thm_zero_trace_pair : Statement_zero_trace_pair := by
  intro F _ α hα
  constructor
  · intro hS hchar
    refine ⟨?_, ?_⟩
    · rw [eval3_one, hS, zero_smul]
    · exact tracePair_one
  · intro hS
    exact good_of_sum3_ne α hS

end Zpd.FzpdM2.ZeroTrace
