import Research.Zpd.AffineRankN11CoverMask
import Research.Zpd.AffineRankN11PlaneBridge
import Research.Zpd.AffineRankN11CoverCert

/-!
# Proof of `prop_no_cover` from the compact RUP certificate

This module completes the N11 no-cover theorem.  It turns a hypothetical
affine plane of four dual functionals into four distinct 31-bit corner codes,
sorts them, constructs the satisfying valuation `choice` for the compact CNF,
and contradicts the kernel-checked RUP refutation.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

/-! ## Plane-basis conversion (merged from AffineRankN11PlaneLv) -/

/-!
# Basis conversion between `lvCompact` and `wperpData`

The compact encoding uses the literal mask lists `lvCompact` (one list per
selected plane), while the reflection bridge in `AffineRankN11PlaneBridge`
uses `wperpData`.  Over F₂ the two lists are different bases of the same
subspace.  This module records explicit XOR-combination certificates for all
160 selected planes and proves that their spans, and hence `allNot`, agree.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-- Index of the `k`-th selected plane in the 651-plane table. -/
def planeIdx (k : Nat) : Nat := CoverBridge.compactPlanes.getD k 0

/-- The `lvCompact` basis list for selected plane `k`. -/
def lvList (k : Nat) : List Nat := CoverBridge.lvCompact.getD k []

/-- The `wperpData` basis list for selected plane `k`. -/
def wperpList (k : Nat) : List Nat := wperpData.getD (planeIdx k) []

/-- XOR-combination certificates expressing `lvList k` in terms of `wperpList k`. -/
def lvCombs : List (List Nat) :=
[
  [16, 1, 32, 64, 2, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 256, 8, 512],
  [16, 1, 32, 64, 2, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 8],
  [16, 1, 32, 64, 2, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 256, 8],
  [16, 1, 32, 64, 2, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 256, 8],
  [16, 1, 32, 64, 2, 128, 4, 8],
  [32, 2, 64, 128, 4, 256, 8, 512, 16, 1],
  [16, 1, 32, 64, 2, 4, 8],
  [32, 1, 64, 128, 2, 256, 4, 512, 8, 16],
  [16, 1, 32, 64, 2, 128, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 256, 8],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 32, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 20, 32, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 20, 32, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 36, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 36, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 20, 36, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 8, 16, 4, 32, 64, 128, 2],
  [1, 10, 16, 4, 32, 64, 8],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 40, 64, 12],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 72, 12],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [4, 3, 8, 16, 32, 64, 1],
  [4, 1, 8, 16, 32, 64, 2],
  [4, 1, 8, 16, 32, 64, 2],
  [1, 32, 2, 64, 128, 4, 256, 8, 16],
  [1, 32, 2, 64, 128, 4, 256, 8, 512, 16],
  [1, 2, 64, 32, 4, 128, 8, 288, 16],
  [1, 32, 2, 64, 128, 4, 8, 16],
  [1, 32, 2, 64, 128, 4, 256, 8, 16],
  [1, 64, 2, 128, 256, 8, 512, 16, 1024, 32, 4],
  [1, 2, 128, 68, 8, 256, 16, 512, 32, 64],
  [1, 32, 2, 64, 128, 4, 8, 16],
  [1, 32, 2, 64, 128, 4, 256, 8, 16],
  [1, 32, 2, 64, 128, 4, 256, 8, 512, 16],
  [16, 1, 32, 64, 2, 128, 4, 8],
  [16, 1, 32, 64, 2, 4, 8],
  [16, 1, 32, 64, 2, 128, 4, 256, 8],
  [32, 2, 64, 128, 4, 256, 8, 512, 16, 1],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 6, 20, 32, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 6, 16, 36, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 6, 20, 36, 64],
  [1, 8, 16, 6, 32, 64, 128, 2],
  [1, 10, 16, 12, 32, 64, 8],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 2, 16, 4, 32, 64, 128, 256],
  [1, 2, 16, 4, 8, 32, 72, 128],
  [1, 8, 2, 4, 32, 16, 64, 144],
  [1, 2, 24, 4, 8, 32, 72],
  [1, 8, 2, 16, 4, 32, 64, 160, 256],
  [1, 16, 2, 32, 4, 64, 128, 256, 8],
  [1, 2, 32, 4, 24, 64, 128, 16],
  [1, 8, 2, 4, 32, 16, 64, 128],
  [1, 2, 24, 4, 8, 32, 64],
  [1, 16, 2, 32, 4, 72, 128, 256, 64],
  [1, 8, 2, 4, 48, 16, 64, 128],
  [1, 16, 2, 32, 4, 64, 128, 256, 8],
  [1, 2, 32, 4, 16, 64, 144, 24],
  [1, 16, 2, 32, 4, 64, 128, 320, 72],
  [4, 1, 8, 16, 2, 32, 64, 128],
  [4, 1, 8, 16, 2, 32, 64],
  [4, 1, 8, 16, 2, 32, 64],
  [4, 1, 8, 16, 2, 32, 64, 128],
  [8, 2, 16, 32, 5, 64, 128, 1],
  [4, 1, 8, 16, 2, 32, 64],
  [4, 1, 8, 16, 2, 32, 64],
  [8, 1, 16, 32, 2, 64, 128, 4],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 4, 12, 2, 20, 32, 64],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 8, 16, 4, 32, 64, 128, 2],
  [1, 10, 16, 4, 32, 64, 8],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 24, 2, 40, 72, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 72, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 72, 4],
  [2, 1, 4, 8, 16, 32, 64],
  [1, 8, 2, 16, 32, 4, 64, 128, 256],
  [1, 2, 16, 8, 12, 32, 72, 128],
  [1, 8, 2, 16, 32, 20, 64, 144],
  [1, 8, 2, 16, 32, 4, 64, 128, 256],
  [1, 16, 2, 32, 64, 12, 128, 256, 4],
  [1, 2, 32, 20, 24, 64, 128, 16],
  [1, 8, 2, 16, 32, 20, 64, 128],
  [1, 16, 2, 32, 64, 4, 128, 256, 8],
  [1, 4, 8, 2, 16, 32, 64, 128],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 32, 2, 64, 4, 128, 8, 256, 512, 16],
  [1, 2, 64, 4, 8, 128, 48, 256, 32],
  [1, 16, 2, 4, 64, 8, 32, 128],
  [1, 32, 2, 64, 4, 8, 256, 144, 512, 128],
  [1, 16, 2, 32, 4, 64, 8, 128, 256],
  [1, 2, 32, 4, 8, 80, 16, 128],
  [1, 16, 2, 32, 4, 8, 192, 64, 256],
  [16, 2, 32, 64, 4, 128, 9, 256, 1],
  [17, 2, 32, 64, 4, 128, 9, 256, 1],
  [8, 1, 16, 32, 2, 4, 64],
  [8, 1, 16, 32, 2, 64, 4, 128],
  [1, 8, 16, 4, 32, 64, 128, 2],
  [1, 10, 16, 4, 32, 64, 8],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 40, 64, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 40, 64, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [4, 1, 8, 16, 32, 64, 2],
  [1, 32, 2, 64, 128, 8, 256, 20, 512, 4],
  [1, 2, 64, 36, 8, 128, 48, 256, 32],
  [1, 16, 2, 32, 64, 4, 40, 128],
  [1, 16, 2, 32, 64, 4, 128, 8, 256],
  [8, 1, 16, 32, 2, 4, 64],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 10, 40, 64, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 16, 2, 32, 4, 64, 128, 256, 8],
  [1, 2, 32, 4, 24, 64, 128, 16],
  [1, 8, 2, 4, 32, 16, 80, 192],
  [1, 16, 2, 32, 4, 64, 128, 256, 8],
  [1, 2, 32, 4, 16, 80, 144, 8],
  [1, 8, 2, 4, 32, 16, 64, 128],
  [1, 16, 2, 32, 4, 64, 192, 320, 8],
  [8, 1, 16, 32, 2, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 8, 16, 2, 32, 64, 128, 4],
  [1, 16, 2, 32, 64, 4, 128, 256, 8],
]

/-- XOR-combination certificates expressing `wperpList k` in terms of `lvList k`. -/
def wperpCombs : List (List Nat) :=
[
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 256, 1, 4, 8, 32, 128, 512],
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 128, 1, 4, 8, 32],
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 128, 1, 4, 8, 32],
  [2, 16, 64, 256, 1, 4, 8, 32, 128],
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 256, 1, 4, 8, 32, 128],
  [2, 16, 64, 128, 1, 4, 8, 32],
  [512, 2, 16, 64, 256, 1, 4, 8, 32, 128],
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 256, 512, 1, 4, 8, 32, 128],
  [2, 16, 64, 128, 1, 4, 8, 32],
  [2, 16, 64, 256, 1, 4, 8, 32, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 18, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 18, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 34, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 34, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 18, 34, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 128, 8, 2, 4, 16, 32, 64],
  [1, 66, 8, 64, 4, 16, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 66, 2, 4, 18, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 66, 2, 4, 16, 34],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [2, 1, 4, 8, 16, 32, 64],
  [64, 66, 1, 4, 8, 16, 32],
  [2, 64, 1, 4, 8, 16, 32],
  [2, 64, 1, 4, 8, 16, 32],
  [1, 4, 32, 128, 256, 2, 8, 16, 64],
  [1, 4, 32, 128, 512, 2, 8, 16, 64, 256],
  [1, 2, 16, 64, 256, 8, 4, 32, 136],
  [1, 4, 32, 64, 128, 2, 8, 16],
  [1, 4, 32, 128, 256, 2, 8, 16, 64],
  [1, 4, 1024, 32, 128, 512, 2, 8, 16, 64, 256],
  [1, 2, 520, 16, 64, 256, 512, 4, 32, 128],
  [1, 4, 32, 64, 128, 2, 8, 16],
  [1, 4, 32, 128, 256, 2, 8, 16, 64],
  [1, 4, 32, 128, 512, 2, 8, 16, 64, 256],
  [2, 16, 64, 128, 1, 4, 8, 32],
  [2, 16, 32, 64, 1, 4, 8],
  [2, 16, 64, 256, 1, 4, 8, 32, 128],
  [512, 2, 16, 64, 256, 1, 4, 8, 32, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 10, 2, 4, 18, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 10, 2, 4, 16, 34, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 10, 2, 4, 18, 34, 64],
  [1, 128, 136, 2, 4, 16, 32, 64],
  [1, 66, 72, 64, 4, 16, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 4, 16, 2, 8, 32, 64, 128, 256],
  [1, 2, 8, 16, 4, 32, 80, 128],
  [1, 4, 8, 2, 32, 16, 64, 160],
  [1, 2, 8, 16, 20, 32, 80],
  [1, 4, 16, 2, 8, 32, 64, 160, 256],
  [1, 4, 16, 256, 2, 8, 32, 64, 128],
  [1, 2, 8, 144, 128, 4, 32, 64],
  [1, 4, 8, 2, 32, 16, 64, 128],
  [1, 2, 8, 16, 20, 32, 64],
  [1, 4, 16, 288, 2, 8, 256, 64, 128],
  [1, 4, 8, 2, 32, 48, 64, 128],
  [1, 4, 16, 256, 2, 8, 32, 64, 128],
  [1, 2, 8, 144, 16, 4, 32, 80],
  [1, 4, 16, 288, 2, 8, 32, 64, 160],
  [2, 16, 1, 4, 8, 32, 64, 128],
  [2, 16, 1, 4, 8, 32, 64],
  [2, 16, 1, 4, 8, 32, 64],
  [2, 16, 1, 4, 8, 32, 64, 128],
  [128, 2, 144, 1, 4, 8, 32, 64],
  [2, 16, 1, 4, 8, 32, 64],
  [2, 16, 1, 4, 8, 32, 64],
  [2, 16, 128, 1, 4, 8, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 2, 6, 18, 32, 64],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 128, 8, 2, 4, 16, 32, 64],
  [1, 66, 8, 64, 4, 16, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 64, 2, 6, 18, 34],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 64, 2, 4, 16, 34],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 64, 2, 4, 16, 34],
  [2, 1, 4, 8, 16, 32, 64],
  [1, 4, 32, 2, 8, 16, 64, 128, 256],
  [1, 2, 24, 8, 4, 32, 72, 128],
  [1, 4, 40, 2, 8, 16, 64, 136],
  [1, 4, 32, 2, 8, 16, 64, 128, 256],
  [1, 4, 256, 288, 2, 8, 16, 64, 128],
  [1, 2, 136, 144, 128, 4, 32, 64],
  [1, 4, 40, 2, 8, 16, 64, 128],
  [1, 4, 32, 256, 2, 8, 16, 64, 128],
  [1, 8, 2, 4, 16, 32, 64, 128],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 4, 16, 64, 512, 2, 8, 32, 128, 256],
  [1, 2, 8, 16, 320, 256, 4, 32, 128],
  [1, 4, 8, 32, 2, 64, 16, 128],
  [1, 4, 16, 32, 640, 2, 8, 512, 64, 256],
  [1, 4, 16, 64, 2, 8, 32, 128, 256],
  [1, 2, 8, 16, 64, 4, 96, 128],
  [1, 4, 16, 32, 2, 8, 128, 192, 256],
  [256, 2, 16, 320, 1, 4, 8, 32, 128],
  [256, 2, 16, 320, 257, 4, 8, 32, 128],
  [2, 16, 32, 1, 4, 8, 64],
  [2, 16, 64, 1, 4, 8, 32, 128],
  [1, 128, 8, 2, 4, 16, 32, 64],
  [1, 66, 8, 64, 4, 16, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 64, 2, 4, 18, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 64, 2, 4, 18, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [2, 64, 1, 4, 8, 16, 32],
  [1, 4, 512, 32, 640, 2, 8, 16, 64, 256],
  [1, 2, 264, 16, 320, 256, 4, 32, 128],
  [1, 4, 32, 72, 2, 8, 16, 128],
  [1, 4, 32, 128, 2, 8, 16, 64, 256],
  [2, 16, 32, 1, 4, 8, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 10, 64, 2, 4, 18, 32],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 4, 16, 256, 2, 8, 32, 64, 128],
  [1, 2, 8, 144, 128, 4, 32, 64],
  [1, 4, 8, 2, 32, 16, 96, 224],
  [1, 4, 16, 256, 2, 8, 32, 64, 128],
  [1, 2, 8, 128, 16, 4, 48, 80],
  [1, 4, 8, 2, 32, 16, 64, 128],
  [1, 4, 16, 256, 2, 8, 32, 96, 160],
  [2, 16, 128, 1, 4, 8, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 8, 128, 2, 4, 16, 32, 64],
  [1, 4, 32, 256, 2, 8, 16, 64, 128],
]

/-- Boolean check of all 320 basis conversions. -/
def lvBridgeCheck : Bool :=
  (List.range 160).all (fun k =>
    checkCombs (lvList k) (wperpList k) (lvCombs.getD k []) &&
      checkCombs (wperpList k) (lvList k) (wperpCombs.getD k []))

/-- Kernel evaluation of the basis-conversion check. -/
theorem lvBridgeCheck_true : lvBridgeCheck = true := rfl

/-- All selected plane indices lie in the 651-plane table. -/
def compactPlanesCheck : Bool :=
  (List.range 160).all (fun k => Nat.ble (planeIdx k) 650)

/-- Kernel evaluation of the selected-plane index bound. -/
theorem compactPlanesCheck_true : compactPlanesCheck = true := rfl

/-- Every selected plane index is below 651. -/
lemma planeIdx_lt651 {k : Nat} (hk : k < 160) : planeIdx k < 651 := by
  have hmem : k ∈ List.range 160 := List.mem_range.mpr hk
  have hle : planeIdx k ≤ 650 :=
    Nat.ble_eq.mp ((List.all_eq_true.mp compactPlanesCheck_true) k hmem)
  exact Nat.lt_succ_iff.mpr hle

/-- Both combination checks hold for every selected plane. -/
lemma lvBridge_parts {k : Nat} (hk : k < 160) :
    checkCombs (lvList k) (wperpList k) (lvCombs.getD k []) = true ∧
      checkCombs (wperpList k) (lvList k) (wperpCombs.getD k []) = true := by
  have hmem : k ∈ List.range 160 := List.mem_range.mpr hk
  have hall := (List.all_eq_true.mp lvBridgeCheck_true) k hmem
  exact (Bool.and_eq_true_iff.mp hall)

/-- `lvList k` spans the same subspace as `wperpList k`. -/
lemma spanMasks_lvList_eq_wperpList {k : Nat} (hk : k < 160) :
    spanMasks (lvList k) = spanMasks (wperpList k) := by
  obtain ⟨h1, h2⟩ := lvBridge_parts hk
  apply le_antisymm
  · rw [spanMasks, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact checkCombs_sound (wperpList k) (lvList k) (lvCombs.getD k []) h1
      (listGet (lvList k) idx) (listGet_mem _ idx)
  · rw [spanMasks, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact checkCombs_sound (lvList k) (wperpList k) (wperpCombs.getD k []) h2
      (listGet (wperpList k) idx) (listGet_mem _ idx)

/-- Vanishing of all dotted products on `W₁` is equivalent to vanishing on
`W₂` when the two mask lists span the same subspace. -/
lemma allNot_congr_spanMasks {x : Nat} {W₁ W₂ : List Nat}
    (hspan : spanMasks W₁ = spanMasks W₂) :
    allNot x W₁ = true ↔ allNot x W₂ = true := by
  rw [allNot_eq_true_iff, allNot_eq_true_iff]
  constructor
  · intro hx u hu
    let f : Vec31 →ₗ[F2] F2 := dotVecRight (vecOfNat x)
    have hker : spanMasks W₁ ≤ LinearMap.ker f := by
      rw [spanMasks, Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change dotVec (vecOfNat (listGet W₁ idx)) (vecOfNat x) = 0
      exact dotVec_of_dotBit_false _ _ (hx _ (listGet_mem _ idx))
    have huSpan : vecOfNat u ∈ spanMasks W₁ := by
      rw [hspan, spanMasks]
      obtain ⟨idx, hidx⟩ := exists_listGet_of_mem hu
      apply Submodule.subset_span
      refine ⟨idx, ?_⟩
      change vecOfNat (listGet W₂ idx) = vecOfNat u
      rw [hidx]
    have hzero := hker huSpan
    rw [LinearMap.mem_ker] at hzero
    change dotVec (vecOfNat u) (vecOfNat x) = 0 at hzero
    exact (dotBit_iff_dotVec u x).mpr hzero
  · intro hx u hu
    let f : Vec31 →ₗ[F2] F2 := dotVecRight (vecOfNat x)
    have hker : spanMasks W₂ ≤ LinearMap.ker f := by
      rw [spanMasks, Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change dotVec (vecOfNat (listGet W₂ idx)) (vecOfNat x) = 0
      exact dotVec_of_dotBit_false _ _ (hx _ (listGet_mem _ idx))
    have huSpan : vecOfNat u ∈ spanMasks W₂ := by
      rw [← hspan, spanMasks]
      obtain ⟨idx, hidx⟩ := exists_listGet_of_mem hu
      apply Submodule.subset_span
      refine ⟨idx, ?_⟩
      change vecOfNat (listGet W₁ idx) = vecOfNat u
      rw [hidx]
    have hzero := hker huSpan
    rw [LinearMap.mem_ker] at hzero
    change dotVec (vecOfNat u) (vecOfNat x) = 0 at hzero
    exact (dotBit_iff_dotVec u x).mpr hzero

/-- The `allNot` condition on `lvAt` is equivalent to the one on `wperpAt`. -/
lemma allNot_lvAt_eq_wperpAt {x k : Nat} (hk : k < 160) :
    allNot x (CoverBridge.lvAt k) = true ↔
      allNot x (wperpAt (planeIdx k)) = true := by
  have hlv : CoverBridge.lvAt k = lvList k := rfl
  have hw : wperpAt (planeIdx k) = wperpList k := rfl
  rw [hlv, hw]
  exact allNot_congr_spanMasks (spanMasks_lvList_eq_wperpList hk)

end Finite
end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11
open Finite

/-- The four corner functionals indexed by `Fin 4`. -/
def cornerDual (a b c d : Module.Dual F2 (KNf F2)) (i : Fin 4) :
    Module.Dual F2 (KNf F2) :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- The first two `Fin 4` indices are distinct. -/
lemma fin4_ne_01 : (0 : Fin 4) ≠ 1 := by
  intro h
  exact absurd (congrArg Fin.val h) (by norm_num)

/-- The second and third `Fin 4` indices are distinct. -/
lemma fin4_ne_12 : (1 : Fin 4) ≠ 2 := by
  intro h
  exact absurd (congrArg Fin.val h) (by norm_num)

/-- The third and fourth `Fin 4` indices are distinct. -/
lemma fin4_ne_23 : (2 : Fin 4) ≠ 3 := by
  intro h
  exact absurd (congrArg Fin.val h) (by norm_num)

/-- `0 ≤ 1` in `Fin 4`. -/
lemma fin4_le_01 : (0 : Fin 4) ≤ 1 := Fin.le_def.mpr (Nat.zero_le 1)

/-- `1 ≤ 2` in `Fin 4`. -/
lemma fin4_le_12 : (1 : Fin 4) ≤ 2 := Fin.le_def.mpr (Nat.le_succ 1)

/-- `2 ≤ 3` in `Fin 4`. -/
lemma fin4_le_23 : (2 : Fin 4) ≤ 3 := Fin.le_def.mpr (Nat.le_succ 2)

/-- Cancel a final XOR. -/
lemma xor_cancel_right_n11 (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- XOR fold is invariant under permutation. -/
lemma xor_foldr_perm_n11 {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    l₁.foldr (fun a b => a ^^^ b) 0 = l₂.foldr (fun a b => a ^^^ b) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      simp only [List.foldr_cons]
      rw [ih]
  | swap x y l =>
      simp only [List.foldr_cons]
      rw [← Nat.xor_assoc y x (l.foldr (fun a b => a ^^^ b) 0),
        Nat.xor_comm y x,
        Nat.xor_assoc x y (l.foldr (fun a b => a ^^^ b) 0)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A four-entry `ofFn` tuple is its explicit list. -/
lemma ofFn_fin4_n11 {α : Type*} (f : Fin 4 → α) :
    List.ofFn f = [f 0, f 1, f 2, f 3] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  rfl

/-- Distinctness of two code values whose underlying functionals have nonzero sum. -/
lemma codeNat_pair_ne_n11 {φ ψ : Module.Dual F2 (KNf F2)} (h : φ + ψ ≠ 0) :
    codeNat φ ≠ codeNat ψ := by
  intro heq
  have hz : codeNat (φ + ψ) = 0 := by
    rw [codeNat_add, heq, Nat.xor_self]
  exact codeNat_ne_zero h hz

/-- Split a range check into a block of four and the remaining prefix. -/
theorem all_range_append4 (f : Nat → Bool) (m : Nat) :
    (List.range (m + 4)).all f =
      ((List.range m).all f &&
       (List.range 4).all (fun j => f (m + j))) := by
  rw [List.range_add, List.all_append, List.all_map]
  rfl

theorem planeChunk0_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (0 + j))) = true := rfl

theorem planeChunk1_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (4 + j))) = true := rfl

theorem planeChunk2_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (8 + j))) = true := rfl

theorem planeChunk3_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (12 + j))) = true := rfl

theorem planeChunk4_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (16 + j))) = true := rfl

theorem planeChunk5_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (20 + j))) = true := rfl

theorem planeChunk6_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (24 + j))) = true := rfl

theorem planeChunk7_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (28 + j))) = true := rfl

theorem planeChunk8_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (32 + j))) = true := rfl

theorem planeChunk9_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (36 + j))) = true := rfl

theorem planeChunk10_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (40 + j))) = true := rfl

theorem planeChunk11_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (44 + j))) = true := rfl

theorem planeChunk12_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (48 + j))) = true := rfl

theorem planeChunk13_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (52 + j))) = true := rfl

theorem planeChunk14_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (56 + j))) = true := rfl

theorem planeChunk15_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (60 + j))) = true := rfl

theorem planeChunk16_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (64 + j))) = true := rfl

theorem planeChunk17_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (68 + j))) = true := rfl

theorem planeChunk18_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (72 + j))) = true := rfl

theorem planeChunk19_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (76 + j))) = true := rfl

theorem planeChunk20_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (80 + j))) = true := rfl

theorem planeChunk21_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (84 + j))) = true := rfl

theorem planeChunk22_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (88 + j))) = true := rfl

theorem planeChunk23_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (92 + j))) = true := rfl

theorem planeChunk24_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (96 + j))) = true := rfl

theorem planeChunk25_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (100 + j))) = true := rfl

theorem planeChunk26_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (104 + j))) = true := rfl

theorem planeChunk27_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (108 + j))) = true := rfl

theorem planeChunk28_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (112 + j))) = true := rfl

theorem planeChunk29_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (116 + j))) = true := rfl

theorem planeChunk30_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (120 + j))) = true := rfl

theorem planeChunk31_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (124 + j))) = true := rfl

theorem planeChunk32_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (128 + j))) = true := rfl

theorem planeChunk33_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (132 + j))) = true := rfl

theorem planeChunk34_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (136 + j))) = true := rfl

theorem planeChunk35_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (140 + j))) = true := rfl

theorem planeChunk36_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (144 + j))) = true := rfl

theorem planeChunk37_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (148 + j))) = true := rfl

theorem planeChunk38_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (152 + j))) = true := rfl

theorem planeChunk39_true :
    (List.range 4).all (fun j => checkIndex (planeIdx (156 + j))) = true := rfl

/-- Kernel check of the 160 selected planes actually used by the compact CNF. -/
def selectedPlaneChecks : Bool :=
  (List.range 160).all (fun k => checkIndex (planeIdx k))

/-- Kernel evaluation of the selected-plane reflection checks, split into
forty blocks of four to keep each kernel reduction small. -/
theorem selectedPlaneChecks_true : selectedPlaneChecks = true := by
  unfold selectedPlaneChecks
  rw [show (160 : Nat) = 156 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk39_true⟩
  rw [show (156 : Nat) = 152 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk38_true⟩
  rw [show (152 : Nat) = 148 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk37_true⟩
  rw [show (148 : Nat) = 144 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk36_true⟩
  rw [show (144 : Nat) = 140 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk35_true⟩
  rw [show (140 : Nat) = 136 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk34_true⟩
  rw [show (136 : Nat) = 132 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk33_true⟩
  rw [show (132 : Nat) = 128 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk32_true⟩
  rw [show (128 : Nat) = 124 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk31_true⟩
  rw [show (124 : Nat) = 120 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk30_true⟩
  rw [show (120 : Nat) = 116 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk29_true⟩
  rw [show (116 : Nat) = 112 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk28_true⟩
  rw [show (112 : Nat) = 108 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk27_true⟩
  rw [show (108 : Nat) = 104 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk26_true⟩
  rw [show (104 : Nat) = 100 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk25_true⟩
  rw [show (100 : Nat) = 96 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk24_true⟩
  rw [show (96 : Nat) = 92 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk23_true⟩
  rw [show (92 : Nat) = 88 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk22_true⟩
  rw [show (88 : Nat) = 84 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk21_true⟩
  rw [show (84 : Nat) = 80 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk20_true⟩
  rw [show (80 : Nat) = 76 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk19_true⟩
  rw [show (76 : Nat) = 72 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk18_true⟩
  rw [show (72 : Nat) = 68 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk17_true⟩
  rw [show (68 : Nat) = 64 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk16_true⟩
  rw [show (64 : Nat) = 60 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk15_true⟩
  rw [show (60 : Nat) = 56 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk14_true⟩
  rw [show (56 : Nat) = 52 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk13_true⟩
  rw [show (52 : Nat) = 48 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk12_true⟩
  rw [show (48 : Nat) = 44 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk11_true⟩
  rw [show (44 : Nat) = 40 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk10_true⟩
  rw [show (40 : Nat) = 36 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk9_true⟩
  rw [show (36 : Nat) = 32 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk8_true⟩
  rw [show (32 : Nat) = 28 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk7_true⟩
  rw [show (28 : Nat) = 24 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk6_true⟩
  rw [show (24 : Nat) = 20 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk5_true⟩
  rw [show (20 : Nat) = 16 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk4_true⟩
  rw [show (16 : Nat) = 12 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk3_true⟩
  rw [show (12 : Nat) = 8 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk2_true⟩
  rw [show (8 : Nat) = 4 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk1_true⟩
  rw [show (4 : Nat) = 0 + 4 from rfl, all_range_append4]
  rw [Bool.and_eq_true]
  refine ⟨?_, planeChunk0_true⟩
  rfl

/-- Every selected plane passes `checkIndex`. -/
lemma checkIndex_planeIdx {k : Nat} (hk : k < 160) :
    checkIndex (planeIdx k) = true :=
  (List.all_eq_true.mp selectedPlaneChecks_true) k (List.mem_range.mpr hk)

/-- A hypothetical cover determines a `Good` valuation of the compact CNF. -/
theorem good_of_cover (a b c d : Module.Dual F2 (KNf F2))
    (hAPC : AffinePlaneCorners a b c d)
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    ∃ x y z w choice, CoverBridge.Good x y z w choice := by
  classical
  rcases hAPC with ⟨hsum, ha0, hb0, hc0, hd0, hab, hac, hbc⟩
  let codes : Fin 4 → Nat := fun i => codeNat (cornerDual a b c d i)
  let σ : Equiv.Perm (Fin 4) := Tuple.sort codes
  let x : Nat := codes (σ 0)
  let y : Nat := codes (σ 1)
  let z : Nat := codes (σ 2)
  let w : Nat := codes (σ 3)
  have hneg : ∀ u : Module.Dual F2 (KNf F2), -u = u := by
    intro u
    have h2 : (2 : F2) = 0 := rfl
    have hzero : (2 : F2) • u = 0 := by rw [h2, zero_smul]
    rw [two_smul F2 u] at hzero
    rw [neg_eq_iff_add_eq_zero]
    exact hzero
  have had_bc : a + d = b + c := by
    have h2 : (a + d) + (b + c) = 0 := by
      calc (a + d) + (b + c) = a + b + c + d := by abel
        _ = 0 := hsum
    rw [eq_neg_of_add_eq_zero_left h2, hneg]
  have hbd_ac : b + d = a + c := by
    have h2 : (b + d) + (a + c) = 0 := by
      calc (b + d) + (a + c) = a + b + c + d := by abel
        _ = 0 := hsum
    rw [eq_neg_of_add_eq_zero_left h2, hneg]
  have hcd_ab : c + d = a + b := by
    have h2 : (c + d) + (a + b) = 0 := by
      calc (c + d) + (a + b) = a + b + c + d := by abel
        _ = 0 := hsum
    rw [eq_neg_of_add_eq_zero_left h2, hneg]
  have hAD : a + d ≠ 0 := by rw [had_bc]; exact hbc
  have hBD : b + d ≠ 0 := by rw [hbd_ac]; exact hac
  have hCD : c + d ≠ 0 := by rw [hcd_ab]; exact hab
  have hAB : codeNat a ≠ codeNat b := codeNat_pair_ne_n11 hab
  have hAC : codeNat a ≠ codeNat c := codeNat_pair_ne_n11 hac
  have hBC : codeNat b ≠ codeNat c := codeNat_pair_ne_n11 hbc
  have hAD' : codeNat a ≠ codeNat d := codeNat_pair_ne_n11 hAD
  have hBD' : codeNat b ≠ codeNat d := codeNat_pair_ne_n11 hBD
  have hCD' : codeNat c ≠ codeNat d := codeNat_pair_ne_n11 hCD
  have hcodes_inj : Function.Injective codes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hij hAB
        | exact absurd hij.symm hAB
        | exact absurd hij hAC
        | exact absurd hij.symm hAC
        | exact absurd hij hBC
        | exact absurd hij.symm hBC
        | exact absurd hij hAD'
        | exact absurd hij.symm hAD'
        | exact absurd hij hBD'
        | exact absurd hij.symm hBD'
        | exact absurd hij hCD'
        | exact absurd hij.symm hCD'
  have hcodes_lt : ∀ i : Fin 4, codes i < 2 ^ 31 := by
    intro i
    fin_cases i
    · simpa only [codes, cornerDual] using codeNat_lt a
    · simpa only [codes, cornerDual] using codeNat_lt b
    · simpa only [codes, cornerDual] using codeNat_lt c
    · simpa only [codes, cornerDual] using codeNat_lt d
  have hcodes_ne : ∀ i : Fin 4, codes i ≠ 0 := by
    intro i
    fin_cases i
    · simpa only [codes, cornerDual] using codeNat_ne_zero ha0
    · simpa only [codes, cornerDual] using codeNat_ne_zero hb0
    · simpa only [codes, cornerDual] using codeNat_ne_zero hc0
    · simpa only [codes, cornerDual] using codeNat_ne_zero hd0
  have hmono := Tuple.monotone_sort codes
  have hle01 : codes (σ 0) ≤ codes (σ 1) := hmono fin4_le_01
  have hle12 : codes (σ 1) ≤ codes (σ 2) := hmono fin4_le_12
  have hle23 : codes (σ 2) ≤ codes (σ 3) := hmono fin4_le_23
  have hne_sigma : ∀ i j : Fin 4, i ≠ j → codes (σ i) ≠ codes (σ j) := by
    intro i j hij h
    exact hij (σ.injective (hcodes_inj h))
  have hxy : x < y :=
    lt_of_le_of_ne hle01 (hne_sigma 0 1 fin4_ne_01)
  have hyz : y < z :=
    lt_of_le_of_ne hle12 (hne_sigma 1 2 fin4_ne_12)
  have hzw : z < w :=
    lt_of_le_of_ne hle23 (hne_sigma 2 3 fin4_ne_23)
  have hxor_orig : codeNat a ^^^ codeNat b ^^^ codeNat c ^^^ codeNat d = 0 := by
    have h0 : codeNat (a + b + c + d) = 0 := by rw [hsum, codeNat_zero]
    have h1 : codeNat (a + b) = codeNat a ^^^ codeNat b := codeNat_add a b
    have h2 : codeNat (a + b + c) = codeNat (a + b) ^^^ codeNat c :=
      codeNat_add (a + b) c
    have h3 : codeNat (a + b + c + d) = codeNat (a + b + c) ^^^ codeNat d :=
      codeNat_add (a + b + c) d
    rw [h3, h2, h1] at h0
    exact h0
  have hperm : List.Perm (List.ofFn (fun i : Fin 4 => codes (σ i)))
      (List.ofFn codes) := σ.ofFn_comp_perm codes
  have hfold := xor_foldr_perm_n11 hperm
  rw [ofFn_fin4_n11 (fun i : Fin 4 => codes (σ i)), ofFn_fin4_n11 codes] at hfold
  simp only [List.foldr_cons, List.foldr_nil, Nat.xor_zero] at hfold
  have hxor_right : codeNat a ^^^ (codeNat b ^^^ (codeNat c ^^^ codeNat d)) = 0 := by
    simpa only [Nat.xor_assoc] using hxor_orig
  have hxor_codes_right : codes 0 ^^^ (codes 1 ^^^ (codes 2 ^^^ codes 3)) = 0 := by
    simpa [codes, cornerDual] using hxor_right
  have hxor_sorted_right : x ^^^ (y ^^^ (z ^^^ w)) = 0 := by
    rw [hfold, hxor_codes_right]
  have hxor_sorted : x ^^^ y ^^^ z ^^^ w = 0 := by
    simpa only [Nat.xor_assoc] using hxor_sorted_right
  have hw_eq : w = x ^^^ y ^^^ z := by
    calc w = 0 ^^^ w := (Nat.zero_xor w).symm
      _ = (x ^^^ y ^^^ z ^^^ w) ^^^ w := by rw [hxor_sorted]
      _ = x ^^^ y ^^^ z := xor_cancel_right_n11 _ _
  have hcorner_sorted : ∀ t : Fin 4,
      CoverBridge.cornerCode x y z w t.val = codes (σ t) := by
    intro t
    fin_cases t <;> rfl
  let Vk : Nat → Submodule F2 (Fin 6 → F2) := fun k =>
    PlaneOfPair (planeA (planeIdx k)) (planeB (planeIdx k))
  let choice : Nat → Nat := fun k =>
    if hk : k < 160 then
      if Kills a (Vk k) then (σ.symm 0).val
      else if Kills b (Vk k) then (σ.symm 1).val
      else if Kills c (Vk k) then (σ.symm 2).val
      else (σ.symm 3).val
    else 0
  have hxorBits_eq : Finite.xorBits = CoverBridge.xorBits := by
    funext a0 n
    induction n generalizing a0 with
    | zero => rfl
    | succ k ih =>
        simp only [Finite.xorBits, CoverBridge.xorBits]
        rw [ih (a0 >>> 1)]
  have hchoice_cond : ∀ k, k < 160 → choice k < 4 ∧
      ∀ m ∈ CoverBridge.lvAt k,
        CoverBridge.xorBits (m &&& CoverBridge.cornerCode x y z w (choice k)) 31 = false := by
    intro k hk
    have hi : planeIdx k < 651 := planeIdx_lt651 hk
    have hchk : checkIndex (planeIdx k) = true := checkIndex_planeIdx hk
    have hV : IsTwoPlane (Vk k) := by
      have hparts := checkIndex_parts (planeIdx k) hchk
      exact PlaneOfPair_isTwoPlane hparts.1
    have hcov := hcover (Vk k) hV
    have hzeros : ∀ (φ : Module.Dual F2 (KNf F2)) (j : Fin 4),
        cornerDual a b c d j = φ →
        choice k = (σ.symm j).val →
        Kills φ (Vk k) →
        ∀ m ∈ CoverBridge.lvAt k,
          CoverBridge.xorBits (m &&& CoverBridge.cornerCode x y z w (choice k)) 31 = false := by
      intro φ j hφ hck hkill m hm
      have hkill0 : Kills φ
          (PlaneOfPair (planeA (planeIdx k)) (planeB (planeIdx k))) := by
        simpa only [Vk] using hkill
      have hkill' : Kills (phiOfVecEquiv (vecOfNat (codeNat φ)))
          (PlaneOfPair (planeA (planeIdx k)) (planeB (planeIdx k))) := by
        rwa [phiOfVec_codeNat]
      have hallW :=
        (Finite.kills_iff_allNot_of_checkIndex (i := planeIdx k) (x := codeNat φ) hchk).mp hkill' 
      have hallLv :=
        (Finite.allNot_lvAt_eq_wperpAt (x := codeNat φ) hk).mpr hallW
      have hdot := (Finite.allNot_eq_true_iff (codeNat φ) (CoverBridge.lvAt k)).mp hallLv m hm
      have hcorner : CoverBridge.cornerCode x y z w (choice k) = codeNat φ := by
        rw [hck]
        calc
          CoverBridge.cornerCode x y z w (σ.symm j).val
              = codes (σ (σ.symm j)) := hcorner_sorted (σ.symm j)
          _ = codes j := by rw [σ.apply_symm_apply]
          _ = codeNat φ := by
              rw [← hφ]
      rw [hcorner, ← hxorBits_eq]
      simpa only [dotBit] using hdot
    by_cases haK : Kills a (Vk k)
    · have hck : choice k = (σ.symm 0).val := by
        dsimp only [choice]
        rw [dif_pos hk, if_pos haK]
      refine ⟨?_, hzeros a 0 rfl hck haK⟩
      rw [hck]
      exact (σ.symm 0).isLt
    · by_cases hbK : Kills b (Vk k)
      · have hck : choice k = (σ.symm 1).val := by
          dsimp only [choice]
          rw [dif_pos hk, if_neg haK, if_pos hbK]
        refine ⟨?_, hzeros b 1 rfl hck hbK⟩
        rw [hck]
        exact (σ.symm 1).isLt
      · by_cases hcK : Kills c (Vk k)
        · have hck : choice k = (σ.symm 2).val := by
            dsimp only [choice]
            rw [dif_pos hk, if_neg haK, if_neg hbK, if_pos hcK]
          refine ⟨?_, hzeros c 2 rfl hck hcK⟩
          rw [hck]
          exact (σ.symm 2).isLt
        · have hdK : Kills d (Vk k) := by
            rcases hcov with ha' | hb' | hc' | hd'
            · exact absurd ha' haK
            · exact absurd hb' hbK
            · exact absurd hc' hcK
            · exact hd'
          have hck : choice k = (σ.symm 3).val := by
            dsimp only [choice]
            rw [dif_pos hk, if_neg haK, if_neg hbK, if_neg hcK]
          refine ⟨?_, hzeros d 3 rfl hck hdK⟩
          rw [hck]
          exact (σ.symm 3).isLt
  refine ⟨x, y, z, w, choice, ?_⟩
  refine ⟨hcodes_lt (σ 0), hcodes_lt (σ 1), hcodes_lt (σ 2), hcodes_lt (σ 3),
    hcodes_ne (σ 0), hcodes_ne (σ 1), hcodes_ne (σ 2), hcodes_ne (σ 3),
    hxy, hyz, hzw, hw_eq, hchoice_cond⟩

/-- Recursive check that the certificate's original masks equal the clause masks. -/
noncomputable def origMaskCheck : List (List Int) → Nat → Bool
  | [], _ => true
  | c :: cs, id =>
      Nat.beq (N11CoverCert.cert.maskAt id) (CoverBridge.clauseMask c) &&
        origMaskCheck cs (id + 1)

lemma origMaskCheck_append (cs ds : List (List Int)) (start : Nat) :
    origMaskCheck (cs ++ ds) start =
      (origMaskCheck cs start &&
        origMaskCheck ds (start + cs.length)) := by
  induction cs generalizing start with
  | nil =>
      simp only [List.nil_append, origMaskCheck, List.length_nil,
        Nat.add_zero, Bool.true_and]
  | cons c cs ih =>
      have hlen : start + 1 + cs.length = start + (cs.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 cs.length]
      simp only [List.cons_append, origMaskCheck, List.length_cons]
      rw [ih (start + 1), hlen]
      simp only [Bool.and_assoc]

noncomputable def cnfRest15 : List (List Int) := CoverBridge.compactCNF15
noncomputable def cnfRest14 : List (List Int) := CoverBridge.compactCNF14 ++ cnfRest15
noncomputable def cnfRest13 : List (List Int) := CoverBridge.compactCNF13 ++ cnfRest14
noncomputable def cnfRest12 : List (List Int) := CoverBridge.compactCNF12 ++ cnfRest13
noncomputable def cnfRest11 : List (List Int) := CoverBridge.compactCNF11 ++ cnfRest12
noncomputable def cnfRest10 : List (List Int) := CoverBridge.compactCNF10 ++ cnfRest11
noncomputable def cnfRest9 : List (List Int) := CoverBridge.compactCNF9 ++ cnfRest10
noncomputable def cnfRest8 : List (List Int) := CoverBridge.compactCNF8 ++ cnfRest9
noncomputable def cnfRest7 : List (List Int) := CoverBridge.compactCNF7 ++ cnfRest8
noncomputable def cnfRest6 : List (List Int) := CoverBridge.compactCNF6 ++ cnfRest7
noncomputable def cnfRest5 : List (List Int) := CoverBridge.compactCNF5 ++ cnfRest6
noncomputable def cnfRest4 : List (List Int) := CoverBridge.compactCNF4 ++ cnfRest5
noncomputable def cnfRest3 : List (List Int) := CoverBridge.compactCNF3 ++ cnfRest4
noncomputable def cnfRest2 : List (List Int) := CoverBridge.compactCNF2 ++ cnfRest3
noncomputable def cnfRest1 : List (List Int) := CoverBridge.compactCNF1 ++ cnfRest2

lemma compactCNF_eq_right :
    CoverBridge.compactCNF = CoverBridge.compactCNF0 ++ cnfRest1 := by
  unfold CoverBridge.compactCNF cnfRest1 cnfRest2 cnfRest3 cnfRest4 cnfRest5
    cnfRest6 cnfRest7 cnfRest8 cnfRest9 cnfRest10 cnfRest11 cnfRest12
    cnfRest13 cnfRest14 cnfRest15
  simp only [List.append_assoc]

theorem origChunk0_true :
    origMaskCheck CoverBridge.compactCNF0 1 = true := rfl

theorem origChunk1_true :
    origMaskCheck CoverBridge.compactCNF1 (1 + CoverBridge.compactCNF0.length) = true := rfl

theorem origChunk2_true :
    origMaskCheck CoverBridge.compactCNF2 ((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) = true := rfl

theorem origChunk3_true :
    origMaskCheck CoverBridge.compactCNF3 (((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) = true := rfl

theorem origChunk4_true :
    origMaskCheck CoverBridge.compactCNF4 ((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) = true := rfl

theorem origChunk5_true :
    origMaskCheck CoverBridge.compactCNF5 (((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) = true := rfl

theorem origChunk6_true :
    origMaskCheck CoverBridge.compactCNF6 ((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) = true := rfl

theorem origChunk7_true :
    origMaskCheck CoverBridge.compactCNF7 (((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) = true := rfl

theorem origChunk8_true :
    origMaskCheck CoverBridge.compactCNF8 ((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) = true := rfl

theorem origChunk9_true :
    origMaskCheck CoverBridge.compactCNF9 (((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) = true := rfl

theorem origChunk10_true :
    origMaskCheck CoverBridge.compactCNF10 ((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) = true := rfl

theorem origChunk11_true :
    origMaskCheck CoverBridge.compactCNF11 (((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) + CoverBridge.compactCNF10.length) = true := rfl

theorem origChunk12_true :
    origMaskCheck CoverBridge.compactCNF12 ((((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) + CoverBridge.compactCNF10.length) + CoverBridge.compactCNF11.length) = true := rfl

theorem origChunk13_true :
    origMaskCheck CoverBridge.compactCNF13 (((((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) + CoverBridge.compactCNF10.length) + CoverBridge.compactCNF11.length) + CoverBridge.compactCNF12.length) = true := rfl

theorem origChunk14_true :
    origMaskCheck CoverBridge.compactCNF14 ((((((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) + CoverBridge.compactCNF10.length) + CoverBridge.compactCNF11.length) + CoverBridge.compactCNF12.length) + CoverBridge.compactCNF13.length) = true := rfl

theorem origChunk15_true :
    origMaskCheck CoverBridge.compactCNF15 (((((((((((((((1 + CoverBridge.compactCNF0.length) + CoverBridge.compactCNF1.length) + CoverBridge.compactCNF2.length) + CoverBridge.compactCNF3.length) + CoverBridge.compactCNF4.length) + CoverBridge.compactCNF5.length) + CoverBridge.compactCNF6.length) + CoverBridge.compactCNF7.length) + CoverBridge.compactCNF8.length) + CoverBridge.compactCNF9.length) + CoverBridge.compactCNF10.length) + CoverBridge.compactCNF11.length) + CoverBridge.compactCNF12.length) + CoverBridge.compactCNF13.length) + CoverBridge.compactCNF14.length) = true := rfl

theorem origMaskCheck_true :
    origMaskCheck CoverBridge.compactCNF 1 = true := by
  rw [compactCNF_eq_right]
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk0_true, ?_⟩
  unfold cnfRest1
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk1_true, ?_⟩
  unfold cnfRest2
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk2_true, ?_⟩
  unfold cnfRest3
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk3_true, ?_⟩
  unfold cnfRest4
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk4_true, ?_⟩
  unfold cnfRest5
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk5_true, ?_⟩
  unfold cnfRest6
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk6_true, ?_⟩
  unfold cnfRest7
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk7_true, ?_⟩
  unfold cnfRest8
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk8_true, ?_⟩
  unfold cnfRest9
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk9_true, ?_⟩
  unfold cnfRest10
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk10_true, ?_⟩
  unfold cnfRest11
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk11_true, ?_⟩
  unfold cnfRest12
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk12_true, ?_⟩
  unfold cnfRest13
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk13_true, ?_⟩
  unfold cnfRest14
  rw [origMaskCheck_append]
  rw [Bool.and_eq_true]
  refine ⟨origChunk14_true, ?_⟩
  unfold cnfRest15
  exact origChunk15_true

/-- Soundness of the recursive original-mask check. -/
lemma origMaskCheck_sound :
    ∀ (cs : List (List Int)) (start : Nat),
      origMaskCheck cs start = true →
      ∀ (j : Nat) (hj : j < cs.length),
        N11CoverCert.cert.maskAt (start + j) =
          CoverBridge.clauseMask (cs[j]'hj) := by
  intro cs
  induction cs with
  | nil =>
      intro start h j hj
      exact absurd hj (Nat.not_lt_zero j)
  | cons c cs ih =>
      intro start h j hj
      change (Nat.beq (N11CoverCert.cert.maskAt start) (CoverBridge.clauseMask c) &&
        origMaskCheck cs (start + 1)) = true at h
      have hh := Bool.and_eq_true_iff.mp h
      cases j with
      | zero =>
          exact Nat.beq_eq.mp hh.1
      | succ k =>
          have hk : k < cs.length := Nat.lt_of_succ_lt_succ hj
          have hstart : start + (k + 1) = (start + 1) + k := by ac_rfl
          rw [hstart]
          exact ih (start + 1) hh.2 k hk

/-- The certificate's original lookup table agrees with `compactCNF`. -/
lemma cert_mask_orig_eq :
    ∀ id, 1 ≤ id → id ≤ 7647 →
      N11CoverCert.cert.maskAt id =
        CoverBridge.clauseMask (CoverBridge.compactCNF.getD (id - 1) []) := by
  intro id h1 hle
  have hidx : id - 1 < CoverBridge.compactCNF.length := by
    rw [CoverBridge.compactCNF_length]
    have hle' : id - 1 ≤ 7646 := Nat.sub_le_sub_right hle 1
    exact Nat.lt_of_le_of_lt hle' (Nat.lt_succ_self 7646)
  have hsound := origMaskCheck_sound CoverBridge.compactCNF 1 origMaskCheck_true (id - 1) hidx
  have hstart : 1 + (id - 1) = id := Nat.add_sub_of_le h1
  have hget : CoverBridge.compactCNF[id - 1]'hidx =
      CoverBridge.compactCNF.getD (id - 1) [] :=
    List.getElem_eq_getD (l := CoverBridge.compactCNF) (i := id - 1)
      (h := hidx) ([] : List Int)
  rw [hstart, hget] at hsound
  exact hsound

/-- Unconditional proof of `prop:no-cover` for `N_11`. -/
theorem prop_no_cover_proved : prop_no_cover := by
  intro a b c d hAPC hcover
  obtain ⟨x, y, z, w, choice, hG⟩ := good_of_cover a b c d hAPC hcover
  exact CoverBridge.no_good_of_cert x y z w choice hG
    N11CoverCert.cert.maskAt N11CoverCert.cert.steps
    N11CoverCert.cert.cert CoverBridge.check_all cert_mask_orig_eq

end N11
end ZpdAffineRank
