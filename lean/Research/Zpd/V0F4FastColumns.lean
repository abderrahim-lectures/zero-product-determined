import Research.Zpd.V0F4PackedCodeBridge

/-!
# Numeric sparse-column codes for the `V₀/F₄` transversal computation

The 16 codes per action matrix are checked semantically in separate blocks.
After those one-time checks, evaluating an orbit code uses only Boolean tests,
natural-number XOR, and list minima.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Zpd.FZPDM2.V0F4

/-- A Boolean-selected pair of natural-number codes. -/
def packedCodePair (lo hi : Nat) : Bool → Nat := fun b => if b then hi else lo

/-- Literal packed codes of the two sparse action columns per coordinate. -/
def packedColumnCodeData (i : Fin 144) : Fin 8 → Bool → Nat :=
  pick144 i.val
  ![packedCodePair 1 2,packedCodePair 4 8,packedCodePair 16 32,packedCodePair 64 128,packedCodePair 256 512,packedCodePair 1024 2048,packedCodePair 4096 8192,packedCodePair 16384 32768]
  ![packedCodePair 1280 2560,packedCodePair 80 160,packedCodePair 1349 2698,packedCodePair 1345 2690,packedCodePair 1109 2218,packedCodePair 1108 2216,packedCodePair 4096 8192,packedCodePair 17749 35498]
  ![packedCodePair 80 160,packedCodePair 1280 2560,packedCodePair 4112 8224,packedCodePair 4113 8226,packedCodePair 5205 10410,packedCodePair 5201 10402,packedCodePair 4096 8192,packedCodePair 16384 32768]
  ![packedCodePair 4 8,packedCodePair 1 2,packedCodePair 5445 10890,packedCodePair 4165 8330,packedCodePair 4352 8704,packedCodePair 4432 8864,packedCodePair 4096 8192,packedCodePair 17749 35498]
  ![packedCodePair 21845 43690,packedCodePair 4 8,packedCodePair 21776 43552,packedCodePair 21824 43648,packedCodePair 17745 35490,packedCodePair 5457 10914,packedCodePair 261 522,packedCodePair 1029 2058]
  ![packedCodePair 20480 40960,packedCodePair 80 160,packedCodePair 20497 40994,packedCodePair 20501 41002,packedCodePair 16464 32928,packedCodePair 5381 10762,packedCodePair 261 522,packedCodePair 260 520]
  ![packedCodePair 80 160,packedCodePair 20480 40960,packedCodePair 21525 43050,packedCodePair 320 640,packedCodePair 16725 33450,packedCodePair 16721 33442,packedCodePair 261 522,packedCodePair 1029 2058]
  ![packedCodePair 4 8,packedCodePair 21845 43690,packedCodePair 20756 41512,packedCodePair 276 552,packedCodePair 17492 34984,packedCodePair 17412 34824,packedCodePair 261 522,packedCodePair 260 520]
  ![packedCodePair 21845 43690,packedCodePair 1280 2560,packedCodePair 16404 32808,packedCodePair 16405 32810,packedCodePair 16469 32938,packedCodePair 4181 8362,packedCodePair 4357 8714,packedCodePair 4353 8706]
  ![packedCodePair 20480 40960,packedCodePair 1 2,packedCodePair 16448 32896,packedCodePair 17728 35456,packedCodePair 16385 32770,packedCodePair 5460 10920,packedCodePair 4357 8714,packedCodePair 4437 8874]
  ![packedCodePair 1 2,packedCodePair 20480 40960,packedCodePair 20753 41506,packedCodePair 1092 2184,packedCodePair 20740 41480,packedCodePair 21508 43016,packedCodePair 4357 8714,packedCodePair 4353 8706]
  ![packedCodePair 1280 2560,packedCodePair 21845 43690,packedCodePair 20805 41610,packedCodePair 325 650,packedCodePair 20816 41632,packedCodePair 20817 41634,packedCodePair 4357 8714,packedCodePair 4437 8874]
  ![packedCodePair 4 8,packedCodePair 1 2,packedCodePair 256 512,packedCodePair 1024 2048,packedCodePair 16 32,packedCodePair 64 128,packedCodePair 5461 10922,packedCodePair 17749 35498]
  ![packedCodePair 80 160,packedCodePair 1280 2560,packedCodePair 1109 2218,packedCodePair 1108 2216,packedCodePair 1349 2698,packedCodePair 1345 2690,packedCodePair 5461 10922,packedCodePair 16384 32768]
  ![packedCodePair 1280 2560,packedCodePair 80 160,packedCodePair 5205 10410,packedCodePair 5201 10402,packedCodePair 4112 8224,packedCodePair 4113 8226,packedCodePair 5461 10922,packedCodePair 17749 35498]
  ![packedCodePair 1 2,packedCodePair 4 8,packedCodePair 4352 8704,packedCodePair 4432 8864,packedCodePair 5445 10890,packedCodePair 4165 8330,packedCodePair 5461 10922,packedCodePair 16384 32768]
  ![packedCodePair 21845 43690,packedCodePair 1 2,packedCodePair 20816 41632,packedCodePair 21584 43168,packedCodePair 16385 32770,packedCodePair 4097 8194,packedCodePair 21 42,packedCodePair 69 138]
  ![packedCodePair 20480 40960,packedCodePair 1280 2560,packedCodePair 20740 41480,packedCodePair 20741 41482,packedCodePair 16469 32938,packedCodePair 5376 10752,packedCodePair 21 42,packedCodePair 17 34]
  ![packedCodePair 1280 2560,packedCodePair 20480 40960,packedCodePair 20805 41610,packedCodePair 1040 2080,packedCodePair 16448 32896,packedCodePair 16449 32898,packedCodePair 21 42,packedCodePair 69 138]
  ![packedCodePair 1 2,packedCodePair 21845 43690,packedCodePair 20753 41506,packedCodePair 273 546,packedCodePair 16404 32808,packedCodePair 17684 35368,packedCodePair 21 42,packedCodePair 17 34]
  ![packedCodePair 21845 43690,packedCodePair 80 160,packedCodePair 17492 34984,packedCodePair 17488 34976,packedCodePair 16464 32928,packedCodePair 4176 8352,packedCodePair 5440 10880,packedCodePair 5441 10882]
  ![packedCodePair 20480 40960,packedCodePair 4 8,packedCodePair 16725 33450,packedCodePair 16645 33290,packedCodePair 17745 35490,packedCodePair 4100 8200,packedCodePair 5440 10880,packedCodePair 4160 8320]
  ![packedCodePair 4 8,packedCodePair 20480 40960,packedCodePair 20756 41512,packedCodePair 1089 2178,packedCodePair 20497 40994,packedCodePair 20545 41090,packedCodePair 5440 10880,packedCodePair 5441 10882]
  ![packedCodePair 80 160,packedCodePair 21845 43690,packedCodePair 21525 43050,packedCodePair 1045 2090,packedCodePair 21776 43552,packedCodePair 21780 43560,packedCodePair 5440 10880,packedCodePair 4160 8320]
  ![packedCodePair 4 8,packedCodePair 21845 43690,packedCodePair 17745 35490,packedCodePair 5457 10914,packedCodePair 21776 43552,packedCodePair 21824 43648,packedCodePair 1028 2056,packedCodePair 260 520]
  ![packedCodePair 80 160,packedCodePair 20480 40960,packedCodePair 16464 32928,packedCodePair 5381 10762,packedCodePair 20497 40994,packedCodePair 20501 41002,packedCodePair 1028 2056,packedCodePair 1029 2058]
  ![packedCodePair 20480 40960,packedCodePair 80 160,packedCodePair 16725 33450,packedCodePair 16721 33442,packedCodePair 21525 43050,packedCodePair 320 640,packedCodePair 1028 2056,packedCodePair 260 520]
  ![packedCodePair 21845 43690,packedCodePair 4 8,packedCodePair 17492 34984,packedCodePair 17412 34824,packedCodePair 20756 41512,packedCodePair 276 552,packedCodePair 1028 2056,packedCodePair 1029 2058]
  ![packedCodePair 1 2,packedCodePair 21845 43690,packedCodePair 16385 32770,packedCodePair 4097 8194,packedCodePair 20816 41632,packedCodePair 21584 43168,packedCodePair 65 130,packedCodePair 17 34]
  ![packedCodePair 1280 2560,packedCodePair 20480 40960,packedCodePair 16469 32938,packedCodePair 5376 10752,packedCodePair 20740 41480,packedCodePair 20741 41482,packedCodePair 65 130,packedCodePair 69 138]
  ![packedCodePair 20480 40960,packedCodePair 1280 2560,packedCodePair 16448 32896,packedCodePair 16449 32898,packedCodePair 20805 41610,packedCodePair 1040 2080,packedCodePair 65 130,packedCodePair 17 34]
  ![packedCodePair 21845 43690,packedCodePair 1 2,packedCodePair 16404 32808,packedCodePair 17684 35368,packedCodePair 20753 41506,packedCodePair 273 546,packedCodePair 65 130,packedCodePair 69 138]
  ![packedCodePair 1 2,packedCodePair 80 160,packedCodePair 4352 8704,packedCodePair 4356 8712,packedCodePair 1109 2218,packedCodePair 341 682,packedCodePair 1093 2186,packedCodePair 20752 41504]
  ![packedCodePair 1280 2560,packedCodePair 4 8,packedCodePair 5205 10410,packedCodePair 5125 10250,packedCodePair 256 512,packedCodePair 257 514,packedCodePair 1093 2186,packedCodePair 21573 43146]
  ![packedCodePair 4 8,packedCodePair 1280 2560,packedCodePair 5445 10890,packedCodePair 5444 10888,packedCodePair 1349 2698,packedCodePair 1301 2602,packedCodePair 1093 2186,packedCodePair 20752 41504]
  ![packedCodePair 80 160,packedCodePair 1 2,packedCodePair 4112 8224,packedCodePair 5392 10784,packedCodePair 16 32,packedCodePair 20 40,packedCodePair 1093 2186,packedCodePair 21573 43146]
  ![packedCodePair 1280 2560,packedCodePair 21845 43690,packedCodePair 16469 32938,packedCodePair 4181 8362,packedCodePair 16404 32808,packedCodePair 16405 32810,packedCodePair 4433 8866,packedCodePair 4437 8874]
  ![packedCodePair 1 2,packedCodePair 20480 40960,packedCodePair 16385 32770,packedCodePair 5460 10920,packedCodePair 16448 32896,packedCodePair 17728 35456,packedCodePair 4433 8866,packedCodePair 4353 8706]
  ![packedCodePair 20480 40960,packedCodePair 1 2,packedCodePair 20740 41480,packedCodePair 21508 43016,packedCodePair 20753 41506,packedCodePair 1092 2184,packedCodePair 4433 8866,packedCodePair 4437 8874]
  ![packedCodePair 21845 43690,packedCodePair 1280 2560,packedCodePair 20816 41632,packedCodePair 20817 41634,packedCodePair 20805 41610,packedCodePair 325 650,packedCodePair 4433 8866,packedCodePair 4353 8706]
  ![packedCodePair 80 160,packedCodePair 21845 43690,packedCodePair 16464 32928,packedCodePair 4176 8352,packedCodePair 17492 34984,packedCodePair 17488 34976,packedCodePair 4161 8322,packedCodePair 4160 8320]
  ![packedCodePair 4 8,packedCodePair 20480 40960,packedCodePair 17745 35490,packedCodePair 4100 8200,packedCodePair 16725 33450,packedCodePair 16645 33290,packedCodePair 4161 8322,packedCodePair 5441 10882]
  ![packedCodePair 20480 40960,packedCodePair 4 8,packedCodePair 20497 40994,packedCodePair 20545 41090,packedCodePair 20756 41512,packedCodePair 1089 2178,packedCodePair 4161 8322,packedCodePair 4160 8320]
  ![packedCodePair 21845 43690,packedCodePair 80 160,packedCodePair 21776 43552,packedCodePair 21780 43560,packedCodePair 21525 43050,packedCodePair 1045 2090,packedCodePair 4161 8322,packedCodePair 5441 10882]
  ![packedCodePair 80 160,packedCodePair 1 2,packedCodePair 1109 2218,packedCodePair 341 682,packedCodePair 4352 8704,packedCodePair 4356 8712,packedCodePair 272 544,packedCodePair 21573 43146]
  ![packedCodePair 4 8,packedCodePair 1280 2560,packedCodePair 256 512,packedCodePair 257 514,packedCodePair 5205 10410,packedCodePair 5125 10250,packedCodePair 272 544,packedCodePair 20752 41504]
  ![packedCodePair 1280 2560,packedCodePair 4 8,packedCodePair 1349 2698,packedCodePair 1301 2602,packedCodePair 5445 10890,packedCodePair 5444 10888,packedCodePair 272 544,packedCodePair 21573 43146]
  ![packedCodePair 1 2,packedCodePair 80 160,packedCodePair 16 32,packedCodePair 20 40,packedCodePair 4112 8224,packedCodePair 5392 10784,packedCodePair 272 544,packedCodePair 20752 41504]
  ![packedCodePair 2 3,packedCodePair 8 12,packedCodePair 32 48,packedCodePair 128 192,packedCodePair 512 768,packedCodePair 2048 3072,packedCodePair 8192 12288,packedCodePair 32768 49152]
  ![packedCodePair 2560 3840,packedCodePair 160 240,packedCodePair 2698 4047,packedCodePair 2690 4035,packedCodePair 2218 3327,packedCodePair 2216 3324,packedCodePair 8192 12288,packedCodePair 35498 53247]
  ![packedCodePair 160 240,packedCodePair 2560 3840,packedCodePair 8224 12336,packedCodePair 8226 12339,packedCodePair 10410 15615,packedCodePair 10402 15603,packedCodePair 8192 12288,packedCodePair 32768 49152]
  ![packedCodePair 8 12,packedCodePair 2 3,packedCodePair 10890 16335,packedCodePair 8330 12495,packedCodePair 8704 13056,packedCodePair 8864 13296,packedCodePair 8192 12288,packedCodePair 35498 53247]
  ![packedCodePair 43690 65535,packedCodePair 8 12,packedCodePair 43552 65328,packedCodePair 43648 65472,packedCodePair 35490 53235,packedCodePair 10914 16371,packedCodePair 522 783,packedCodePair 2058 3087]
  ![packedCodePair 40960 61440,packedCodePair 160 240,packedCodePair 40994 61491,packedCodePair 41002 61503,packedCodePair 32928 49392,packedCodePair 10762 16143,packedCodePair 522 783,packedCodePair 520 780]
  ![packedCodePair 160 240,packedCodePair 40960 61440,packedCodePair 43050 64575,packedCodePair 640 960,packedCodePair 33450 50175,packedCodePair 33442 50163,packedCodePair 522 783,packedCodePair 2058 3087]
  ![packedCodePair 8 12,packedCodePair 43690 65535,packedCodePair 41512 62268,packedCodePair 552 828,packedCodePair 34984 52476,packedCodePair 34824 52236,packedCodePair 522 783,packedCodePair 520 780]
  ![packedCodePair 43690 65535,packedCodePair 2560 3840,packedCodePair 32808 49212,packedCodePair 32810 49215,packedCodePair 32938 49407,packedCodePair 8362 12543,packedCodePair 8714 13071,packedCodePair 8706 13059]
  ![packedCodePair 40960 61440,packedCodePair 2 3,packedCodePair 32896 49344,packedCodePair 35456 53184,packedCodePair 32770 49155,packedCodePair 10920 16380,packedCodePair 8714 13071,packedCodePair 8874 13311]
  ![packedCodePair 2 3,packedCodePair 40960 61440,packedCodePair 41506 62259,packedCodePair 2184 3276,packedCodePair 41480 62220,packedCodePair 43016 64524,packedCodePair 8714 13071,packedCodePair 8706 13059]
  ![packedCodePair 2560 3840,packedCodePair 43690 65535,packedCodePair 41610 62415,packedCodePair 650 975,packedCodePair 41632 62448,packedCodePair 41634 62451,packedCodePair 8714 13071,packedCodePair 8874 13311]
  ![packedCodePair 8 12,packedCodePair 2 3,packedCodePair 512 768,packedCodePair 2048 3072,packedCodePair 32 48,packedCodePair 128 192,packedCodePair 10922 16383,packedCodePair 35498 53247]
  ![packedCodePair 160 240,packedCodePair 2560 3840,packedCodePair 2218 3327,packedCodePair 2216 3324,packedCodePair 2698 4047,packedCodePair 2690 4035,packedCodePair 10922 16383,packedCodePair 32768 49152]
  ![packedCodePair 2560 3840,packedCodePair 160 240,packedCodePair 10410 15615,packedCodePair 10402 15603,packedCodePair 8224 12336,packedCodePair 8226 12339,packedCodePair 10922 16383,packedCodePair 35498 53247]
  ![packedCodePair 2 3,packedCodePair 8 12,packedCodePair 8704 13056,packedCodePair 8864 13296,packedCodePair 10890 16335,packedCodePair 8330 12495,packedCodePair 10922 16383,packedCodePair 32768 49152]
  ![packedCodePair 43690 65535,packedCodePair 2 3,packedCodePair 41632 62448,packedCodePair 43168 64752,packedCodePair 32770 49155,packedCodePair 8194 12291,packedCodePair 42 63,packedCodePair 138 207]
  ![packedCodePair 40960 61440,packedCodePair 2560 3840,packedCodePair 41480 62220,packedCodePair 41482 62223,packedCodePair 32938 49407,packedCodePair 10752 16128,packedCodePair 42 63,packedCodePair 34 51]
  ![packedCodePair 2560 3840,packedCodePair 40960 61440,packedCodePair 41610 62415,packedCodePair 2080 3120,packedCodePair 32896 49344,packedCodePair 32898 49347,packedCodePair 42 63,packedCodePair 138 207]
  ![packedCodePair 2 3,packedCodePair 43690 65535,packedCodePair 41506 62259,packedCodePair 546 819,packedCodePair 32808 49212,packedCodePair 35368 53052,packedCodePair 42 63,packedCodePair 34 51]
  ![packedCodePair 43690 65535,packedCodePair 160 240,packedCodePair 34984 52476,packedCodePair 34976 52464,packedCodePair 32928 49392,packedCodePair 8352 12528,packedCodePair 10880 16320,packedCodePair 10882 16323]
  ![packedCodePair 40960 61440,packedCodePair 8 12,packedCodePair 33450 50175,packedCodePair 33290 49935,packedCodePair 35490 53235,packedCodePair 8200 12300,packedCodePair 10880 16320,packedCodePair 8320 12480]
  ![packedCodePair 8 12,packedCodePair 40960 61440,packedCodePair 41512 62268,packedCodePair 2178 3267,packedCodePair 40994 61491,packedCodePair 41090 61635,packedCodePair 10880 16320,packedCodePair 10882 16323]
  ![packedCodePair 160 240,packedCodePair 43690 65535,packedCodePair 43050 64575,packedCodePair 2090 3135,packedCodePair 43552 65328,packedCodePair 43560 65340,packedCodePair 10880 16320,packedCodePair 8320 12480]
  ![packedCodePair 8 12,packedCodePair 43690 65535,packedCodePair 35490 53235,packedCodePair 10914 16371,packedCodePair 43552 65328,packedCodePair 43648 65472,packedCodePair 2056 3084,packedCodePair 520 780]
  ![packedCodePair 160 240,packedCodePair 40960 61440,packedCodePair 32928 49392,packedCodePair 10762 16143,packedCodePair 40994 61491,packedCodePair 41002 61503,packedCodePair 2056 3084,packedCodePair 2058 3087]
  ![packedCodePair 40960 61440,packedCodePair 160 240,packedCodePair 33450 50175,packedCodePair 33442 50163,packedCodePair 43050 64575,packedCodePair 640 960,packedCodePair 2056 3084,packedCodePair 520 780]
  ![packedCodePair 43690 65535,packedCodePair 8 12,packedCodePair 34984 52476,packedCodePair 34824 52236,packedCodePair 41512 62268,packedCodePair 552 828,packedCodePair 2056 3084,packedCodePair 2058 3087]
  ![packedCodePair 2 3,packedCodePair 43690 65535,packedCodePair 32770 49155,packedCodePair 8194 12291,packedCodePair 41632 62448,packedCodePair 43168 64752,packedCodePair 130 195,packedCodePair 34 51]
  ![packedCodePair 2560 3840,packedCodePair 40960 61440,packedCodePair 32938 49407,packedCodePair 10752 16128,packedCodePair 41480 62220,packedCodePair 41482 62223,packedCodePair 130 195,packedCodePair 138 207]
  ![packedCodePair 40960 61440,packedCodePair 2560 3840,packedCodePair 32896 49344,packedCodePair 32898 49347,packedCodePair 41610 62415,packedCodePair 2080 3120,packedCodePair 130 195,packedCodePair 34 51]
  ![packedCodePair 43690 65535,packedCodePair 2 3,packedCodePair 32808 49212,packedCodePair 35368 53052,packedCodePair 41506 62259,packedCodePair 546 819,packedCodePair 130 195,packedCodePair 138 207]
  ![packedCodePair 2 3,packedCodePair 160 240,packedCodePair 8704 13056,packedCodePair 8712 13068,packedCodePair 2218 3327,packedCodePair 682 1023,packedCodePair 2186 3279,packedCodePair 41504 62256]
  ![packedCodePair 2560 3840,packedCodePair 8 12,packedCodePair 10410 15615,packedCodePair 10250 15375,packedCodePair 512 768,packedCodePair 514 771,packedCodePair 2186 3279,packedCodePair 43146 64719]
  ![packedCodePair 8 12,packedCodePair 2560 3840,packedCodePair 10890 16335,packedCodePair 10888 16332,packedCodePair 2698 4047,packedCodePair 2602 3903,packedCodePair 2186 3279,packedCodePair 41504 62256]
  ![packedCodePair 160 240,packedCodePair 2 3,packedCodePair 8224 12336,packedCodePair 10784 16176,packedCodePair 32 48,packedCodePair 40 60,packedCodePair 2186 3279,packedCodePair 43146 64719]
  ![packedCodePair 2560 3840,packedCodePair 43690 65535,packedCodePair 32938 49407,packedCodePair 8362 12543,packedCodePair 32808 49212,packedCodePair 32810 49215,packedCodePair 8866 13299,packedCodePair 8874 13311]
  ![packedCodePair 2 3,packedCodePair 40960 61440,packedCodePair 32770 49155,packedCodePair 10920 16380,packedCodePair 32896 49344,packedCodePair 35456 53184,packedCodePair 8866 13299,packedCodePair 8706 13059]
  ![packedCodePair 40960 61440,packedCodePair 2 3,packedCodePair 41480 62220,packedCodePair 43016 64524,packedCodePair 41506 62259,packedCodePair 2184 3276,packedCodePair 8866 13299,packedCodePair 8874 13311]
  ![packedCodePair 43690 65535,packedCodePair 2560 3840,packedCodePair 41632 62448,packedCodePair 41634 62451,packedCodePair 41610 62415,packedCodePair 650 975,packedCodePair 8866 13299,packedCodePair 8706 13059]
  ![packedCodePair 160 240,packedCodePair 43690 65535,packedCodePair 32928 49392,packedCodePair 8352 12528,packedCodePair 34984 52476,packedCodePair 34976 52464,packedCodePair 8322 12483,packedCodePair 8320 12480]
  ![packedCodePair 8 12,packedCodePair 40960 61440,packedCodePair 35490 53235,packedCodePair 8200 12300,packedCodePair 33450 50175,packedCodePair 33290 49935,packedCodePair 8322 12483,packedCodePair 10882 16323]
  ![packedCodePair 40960 61440,packedCodePair 8 12,packedCodePair 40994 61491,packedCodePair 41090 61635,packedCodePair 41512 62268,packedCodePair 2178 3267,packedCodePair 8322 12483,packedCodePair 8320 12480]
  ![packedCodePair 43690 65535,packedCodePair 160 240,packedCodePair 43552 65328,packedCodePair 43560 65340,packedCodePair 43050 64575,packedCodePair 2090 3135,packedCodePair 8322 12483,packedCodePair 10882 16323]
  ![packedCodePair 160 240,packedCodePair 2 3,packedCodePair 2218 3327,packedCodePair 682 1023,packedCodePair 8704 13056,packedCodePair 8712 13068,packedCodePair 544 816,packedCodePair 43146 64719]
  ![packedCodePair 8 12,packedCodePair 2560 3840,packedCodePair 512 768,packedCodePair 514 771,packedCodePair 10410 15615,packedCodePair 10250 15375,packedCodePair 544 816,packedCodePair 41504 62256]
  ![packedCodePair 2560 3840,packedCodePair 8 12,packedCodePair 2698 4047,packedCodePair 2602 3903,packedCodePair 10890 16335,packedCodePair 10888 16332,packedCodePair 544 816,packedCodePair 43146 64719]
  ![packedCodePair 2 3,packedCodePair 160 240,packedCodePair 32 48,packedCodePair 40 60,packedCodePair 8224 12336,packedCodePair 10784 16176,packedCodePair 544 816,packedCodePair 41504 62256]
  ![packedCodePair 3 1,packedCodePair 12 4,packedCodePair 48 16,packedCodePair 192 64,packedCodePair 768 256,packedCodePair 3072 1024,packedCodePair 12288 4096,packedCodePair 49152 16384]
  ![packedCodePair 3840 1280,packedCodePair 240 80,packedCodePair 4047 1349,packedCodePair 4035 1345,packedCodePair 3327 1109,packedCodePair 3324 1108,packedCodePair 12288 4096,packedCodePair 53247 17749]
  ![packedCodePair 240 80,packedCodePair 3840 1280,packedCodePair 12336 4112,packedCodePair 12339 4113,packedCodePair 15615 5205,packedCodePair 15603 5201,packedCodePair 12288 4096,packedCodePair 49152 16384]
  ![packedCodePair 12 4,packedCodePair 3 1,packedCodePair 16335 5445,packedCodePair 12495 4165,packedCodePair 13056 4352,packedCodePair 13296 4432,packedCodePair 12288 4096,packedCodePair 53247 17749]
  ![packedCodePair 65535 21845,packedCodePair 12 4,packedCodePair 65328 21776,packedCodePair 65472 21824,packedCodePair 53235 17745,packedCodePair 16371 5457,packedCodePair 783 261,packedCodePair 3087 1029]
  ![packedCodePair 61440 20480,packedCodePair 240 80,packedCodePair 61491 20497,packedCodePair 61503 20501,packedCodePair 49392 16464,packedCodePair 16143 5381,packedCodePair 783 261,packedCodePair 780 260]
  ![packedCodePair 240 80,packedCodePair 61440 20480,packedCodePair 64575 21525,packedCodePair 960 320,packedCodePair 50175 16725,packedCodePair 50163 16721,packedCodePair 783 261,packedCodePair 3087 1029]
  ![packedCodePair 12 4,packedCodePair 65535 21845,packedCodePair 62268 20756,packedCodePair 828 276,packedCodePair 52476 17492,packedCodePair 52236 17412,packedCodePair 783 261,packedCodePair 780 260]
  ![packedCodePair 65535 21845,packedCodePair 3840 1280,packedCodePair 49212 16404,packedCodePair 49215 16405,packedCodePair 49407 16469,packedCodePair 12543 4181,packedCodePair 13071 4357,packedCodePair 13059 4353]
  ![packedCodePair 61440 20480,packedCodePair 3 1,packedCodePair 49344 16448,packedCodePair 53184 17728,packedCodePair 49155 16385,packedCodePair 16380 5460,packedCodePair 13071 4357,packedCodePair 13311 4437]
  ![packedCodePair 3 1,packedCodePair 61440 20480,packedCodePair 62259 20753,packedCodePair 3276 1092,packedCodePair 62220 20740,packedCodePair 64524 21508,packedCodePair 13071 4357,packedCodePair 13059 4353]
  ![packedCodePair 3840 1280,packedCodePair 65535 21845,packedCodePair 62415 20805,packedCodePair 975 325,packedCodePair 62448 20816,packedCodePair 62451 20817,packedCodePair 13071 4357,packedCodePair 13311 4437]
  ![packedCodePair 12 4,packedCodePair 3 1,packedCodePair 768 256,packedCodePair 3072 1024,packedCodePair 48 16,packedCodePair 192 64,packedCodePair 16383 5461,packedCodePair 53247 17749]
  ![packedCodePair 240 80,packedCodePair 3840 1280,packedCodePair 3327 1109,packedCodePair 3324 1108,packedCodePair 4047 1349,packedCodePair 4035 1345,packedCodePair 16383 5461,packedCodePair 49152 16384]
  ![packedCodePair 3840 1280,packedCodePair 240 80,packedCodePair 15615 5205,packedCodePair 15603 5201,packedCodePair 12336 4112,packedCodePair 12339 4113,packedCodePair 16383 5461,packedCodePair 53247 17749]
  ![packedCodePair 3 1,packedCodePair 12 4,packedCodePair 13056 4352,packedCodePair 13296 4432,packedCodePair 16335 5445,packedCodePair 12495 4165,packedCodePair 16383 5461,packedCodePair 49152 16384]
  ![packedCodePair 65535 21845,packedCodePair 3 1,packedCodePair 62448 20816,packedCodePair 64752 21584,packedCodePair 49155 16385,packedCodePair 12291 4097,packedCodePair 63 21,packedCodePair 207 69]
  ![packedCodePair 61440 20480,packedCodePair 3840 1280,packedCodePair 62220 20740,packedCodePair 62223 20741,packedCodePair 49407 16469,packedCodePair 16128 5376,packedCodePair 63 21,packedCodePair 51 17]
  ![packedCodePair 3840 1280,packedCodePair 61440 20480,packedCodePair 62415 20805,packedCodePair 3120 1040,packedCodePair 49344 16448,packedCodePair 49347 16449,packedCodePair 63 21,packedCodePair 207 69]
  ![packedCodePair 3 1,packedCodePair 65535 21845,packedCodePair 62259 20753,packedCodePair 819 273,packedCodePair 49212 16404,packedCodePair 53052 17684,packedCodePair 63 21,packedCodePair 51 17]
  ![packedCodePair 65535 21845,packedCodePair 240 80,packedCodePair 52476 17492,packedCodePair 52464 17488,packedCodePair 49392 16464,packedCodePair 12528 4176,packedCodePair 16320 5440,packedCodePair 16323 5441]
  ![packedCodePair 61440 20480,packedCodePair 12 4,packedCodePair 50175 16725,packedCodePair 49935 16645,packedCodePair 53235 17745,packedCodePair 12300 4100,packedCodePair 16320 5440,packedCodePair 12480 4160]
  ![packedCodePair 12 4,packedCodePair 61440 20480,packedCodePair 62268 20756,packedCodePair 3267 1089,packedCodePair 61491 20497,packedCodePair 61635 20545,packedCodePair 16320 5440,packedCodePair 16323 5441]
  ![packedCodePair 240 80,packedCodePair 65535 21845,packedCodePair 64575 21525,packedCodePair 3135 1045,packedCodePair 65328 21776,packedCodePair 65340 21780,packedCodePair 16320 5440,packedCodePair 12480 4160]
  ![packedCodePair 12 4,packedCodePair 65535 21845,packedCodePair 53235 17745,packedCodePair 16371 5457,packedCodePair 65328 21776,packedCodePair 65472 21824,packedCodePair 3084 1028,packedCodePair 780 260]
  ![packedCodePair 240 80,packedCodePair 61440 20480,packedCodePair 49392 16464,packedCodePair 16143 5381,packedCodePair 61491 20497,packedCodePair 61503 20501,packedCodePair 3084 1028,packedCodePair 3087 1029]
  ![packedCodePair 61440 20480,packedCodePair 240 80,packedCodePair 50175 16725,packedCodePair 50163 16721,packedCodePair 64575 21525,packedCodePair 960 320,packedCodePair 3084 1028,packedCodePair 780 260]
  ![packedCodePair 65535 21845,packedCodePair 12 4,packedCodePair 52476 17492,packedCodePair 52236 17412,packedCodePair 62268 20756,packedCodePair 828 276,packedCodePair 3084 1028,packedCodePair 3087 1029]
  ![packedCodePair 3 1,packedCodePair 65535 21845,packedCodePair 49155 16385,packedCodePair 12291 4097,packedCodePair 62448 20816,packedCodePair 64752 21584,packedCodePair 195 65,packedCodePair 51 17]
  ![packedCodePair 3840 1280,packedCodePair 61440 20480,packedCodePair 49407 16469,packedCodePair 16128 5376,packedCodePair 62220 20740,packedCodePair 62223 20741,packedCodePair 195 65,packedCodePair 207 69]
  ![packedCodePair 61440 20480,packedCodePair 3840 1280,packedCodePair 49344 16448,packedCodePair 49347 16449,packedCodePair 62415 20805,packedCodePair 3120 1040,packedCodePair 195 65,packedCodePair 51 17]
  ![packedCodePair 65535 21845,packedCodePair 3 1,packedCodePair 49212 16404,packedCodePair 53052 17684,packedCodePair 62259 20753,packedCodePair 819 273,packedCodePair 195 65,packedCodePair 207 69]
  ![packedCodePair 3 1,packedCodePair 240 80,packedCodePair 13056 4352,packedCodePair 13068 4356,packedCodePair 3327 1109,packedCodePair 1023 341,packedCodePair 3279 1093,packedCodePair 62256 20752]
  ![packedCodePair 3840 1280,packedCodePair 12 4,packedCodePair 15615 5205,packedCodePair 15375 5125,packedCodePair 768 256,packedCodePair 771 257,packedCodePair 3279 1093,packedCodePair 64719 21573]
  ![packedCodePair 12 4,packedCodePair 3840 1280,packedCodePair 16335 5445,packedCodePair 16332 5444,packedCodePair 4047 1349,packedCodePair 3903 1301,packedCodePair 3279 1093,packedCodePair 62256 20752]
  ![packedCodePair 240 80,packedCodePair 3 1,packedCodePair 12336 4112,packedCodePair 16176 5392,packedCodePair 48 16,packedCodePair 60 20,packedCodePair 3279 1093,packedCodePair 64719 21573]
  ![packedCodePair 3840 1280,packedCodePair 65535 21845,packedCodePair 49407 16469,packedCodePair 12543 4181,packedCodePair 49212 16404,packedCodePair 49215 16405,packedCodePair 13299 4433,packedCodePair 13311 4437]
  ![packedCodePair 3 1,packedCodePair 61440 20480,packedCodePair 49155 16385,packedCodePair 16380 5460,packedCodePair 49344 16448,packedCodePair 53184 17728,packedCodePair 13299 4433,packedCodePair 13059 4353]
  ![packedCodePair 61440 20480,packedCodePair 3 1,packedCodePair 62220 20740,packedCodePair 64524 21508,packedCodePair 62259 20753,packedCodePair 3276 1092,packedCodePair 13299 4433,packedCodePair 13311 4437]
  ![packedCodePair 65535 21845,packedCodePair 3840 1280,packedCodePair 62448 20816,packedCodePair 62451 20817,packedCodePair 62415 20805,packedCodePair 975 325,packedCodePair 13299 4433,packedCodePair 13059 4353]
  ![packedCodePair 240 80,packedCodePair 65535 21845,packedCodePair 49392 16464,packedCodePair 12528 4176,packedCodePair 52476 17492,packedCodePair 52464 17488,packedCodePair 12483 4161,packedCodePair 12480 4160]
  ![packedCodePair 12 4,packedCodePair 61440 20480,packedCodePair 53235 17745,packedCodePair 12300 4100,packedCodePair 50175 16725,packedCodePair 49935 16645,packedCodePair 12483 4161,packedCodePair 16323 5441]
  ![packedCodePair 61440 20480,packedCodePair 12 4,packedCodePair 61491 20497,packedCodePair 61635 20545,packedCodePair 62268 20756,packedCodePair 3267 1089,packedCodePair 12483 4161,packedCodePair 12480 4160]
  ![packedCodePair 65535 21845,packedCodePair 240 80,packedCodePair 65328 21776,packedCodePair 65340 21780,packedCodePair 64575 21525,packedCodePair 3135 1045,packedCodePair 12483 4161,packedCodePair 16323 5441]
  ![packedCodePair 240 80,packedCodePair 3 1,packedCodePair 3327 1109,packedCodePair 1023 341,packedCodePair 13056 4352,packedCodePair 13068 4356,packedCodePair 816 272,packedCodePair 64719 21573]
  ![packedCodePair 12 4,packedCodePair 3840 1280,packedCodePair 768 256,packedCodePair 771 257,packedCodePair 15615 5205,packedCodePair 15375 5125,packedCodePair 816 272,packedCodePair 62256 20752]
  ![packedCodePair 3840 1280,packedCodePair 12 4,packedCodePair 4047 1349,packedCodePair 3903 1301,packedCodePair 16335 5445,packedCodePair 16332 5444,packedCodePair 816 272,packedCodePair 64719 21573]
  ![packedCodePair 3 1,packedCodePair 240 80,packedCodePair 48 16,packedCodePair 60 20,packedCodePair 12336 4112,packedCodePair 16176 5392,packedCodePair 816 272,packedCodePair 62256 20752]

/-- Fast packed action code using the verified numeric sparse-column table. -/
def packedFastActionCode (i : Fin 144) (z : Fin 8 → GF4c) : Nat :=
  (List.ofFn (fun j : Fin 8 =>
    (if gf4Bit (z j) false then packedColumnCodeData i j false else 0) ^^^
      (if gf4Bit (z j) true then packedColumnCodeData i j true else 0))).foldr Nat.xor 0

/-- Fast packed codes of all 144 action images. -/
def packedFastOrbitCodeList (z : Fin 8 → GF4c) : List Nat :=
  (List.finRange 144).map (fun i => packedFastActionCode i z)

/-- Minimum of the fast packed 144-image code list. -/
def packedFastOrbitRawMin (z : Fin 8 → GF4c) : WithTop Nat :=
  (packedFastOrbitCodeList z).minimum

/-- Correct numeric columns make the fast evaluator equal the semantic packed
matrix evaluator. -/
theorem packedFastActionCode_eq_of_spec (i : Fin 144) (z : Fin 8 → GF4c)
    (hs : ∀ j b, packedColumnCodeData i j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData i)).col j b)) :
    packedFastActionCode i z = packedActionCode (v0f4ActionData i) z := by
  unfold packedFastActionCode packedActionCode packedLinearColumns
  apply congrArg (fun f : Fin 8 → Nat => (List.ofFn f).foldr Nat.xor 0)
  funext j
  by_cases hlo : gf4Bit (z j) false <;>
    by_cases hhi : gf4Bit (z j) true <;>
    simp [hlo, hhi, hs, packedVecCode_zero, ← packedVecCode_add]
  all_goals rfl

/-- The fast orbit list equals the original raw list once every numeric column
has been semantically checked. -/
theorem packedFastOrbitCodeList_eq_of_spec
    (hs : ∀ i j b, packedColumnCodeData i j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData i)).col j b))
    (z : Fin 8 → GF4c) :
    packedFastOrbitCodeList z = dataOrbitCodeList z := by
  rw [← packedDataOrbitCodeList_eq_dataOrbitCodeList]
  unfold packedFastOrbitCodeList packedDataOrbitCodeList
  apply congrArg (fun f : Fin 144 → Nat => (List.finRange 144).map f)
  funext i
  rw [packedFastActionCode_eq_of_spec i z (hs i), packedActionCode_eq]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedCodePair
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData
#print axioms Zpd.FZPDM2.V0F4.packedFastActionCode
#print axioms Zpd.FZPDM2.V0F4.packedFastOrbitCodeList
#print axioms Zpd.FZPDM2.V0F4.packedFastOrbitRawMin
#print axioms Zpd.FZPDM2.V0F4.packedFastActionCode_eq_of_spec
#print axioms Zpd.FZPDM2.V0F4.packedFastOrbitCodeList_eq_of_spec
