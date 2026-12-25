import Research.Zpd.AffineRankMonomialS0FiniteSummary

/-!
# Generator for the saturated S0 mask CNF

The generator emits the clause list of `s0min.cnf` (variables `1..7024`).
Its variable order and clause order agree definitionally with that file.
-/

namespace S0MaskGen

open ZpdAffineRank.Monomial.S0Finite

/-- The 497 distinct masks occurring in `WperpList`, in increasing order. -/
def maskList : List Nat :=
[
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 32, 36, 37, 48, 64, 72, 73, 80, 90,
  96, 109, 112, 128, 129, 144, 146, 160, 164, 165, 176, 192, 201, 208, 218, 224, 237, 240, 256,
  260, 262, 278, 288, 416, 512, 520, 556, 559, 576, 592, 704, 720, 768, 780, 1024, 1026, 1040,
  1099, 1168, 1280, 1286, 1312, 1374, 1440, 1536, 1544, 1616, 1639, 1744, 1792, 2048, 2050, 2064,
  2179, 2192, 2304, 2308, 2310, 2336, 2454, 2464, 2560, 2624, 2640, 2732, 2735, 2752, 2768, 2816,
  2828, 3072, 3074, 3088, 3216, 3275, 3328, 3334, 3360, 3488, 3550, 3584, 3664, 3792, 3815, 3840,
  4096, 4104, 4108, 4122, 4160, 4192, 4288, 4320, 4362, 4364, 4382, 4448, 4576, 4608, 5632, 6656,
  7680, 8192, 8196, 8225, 8448, 8747, 8816, 8944, 9472, 10496, 11520, 12288, 12296, 12300, 12352,
  12480, 13060, 16384, 16416, 16461, 16544, 16640, 17414, 17456, 17487, 17584, 17664, 18688, 19712,
  20480, 20488, 20562, 20576, 20704, 20992, 21770, 21846, 21856, 21984, 22016, 23040, 24064, 24576,
  24681, 24832, 25856, 26211, 26224, 26352, 26880, 27904, 28672, 28680, 32768, 32772, 32800, 32901,
  32928, 33024, 34048, 34822, 34864, 34951, 34992, 35072, 36096, 36864, 36876, 36928, 36960, 37018,
  37056, 37088, 37376, 38400, 39178, 39180, 39264, 39326, 39392, 39424, 40448, 40960, 40964, 41121,
  41216, 42240, 43264, 43632, 43691, 43760, 44288, 45056, 45068, 45120, 45248, 47876, 49152, 49184,
  49312, 49357, 49408, 50432, 51456, 52230, 52272, 52400, 52431, 52480, 53248, 53344, 53458, 53472,
  53760, 54784, 55808, 56586, 56672, 56790, 56800, 56832, 57344, 57577, 57600, 58624, 59648, 60672,
  61040, 61155, 61168, 61440, 65536, 65544, 65600, 65728, 65806, 66048, 67072, 68096, 69120, 69636,
  69664, 69792, 69890, 131072, 131080, 131117, 131136, 131264, 131600, 131623, 131728, 135168,
  139276, 139305, 139811, 139824, 139952, 140032, 141056, 142080, 143104, 143360, 151552, 159744,
  167936, 176128, 184320, 192512, 196608, 196616, 196672, 196800, 208900, 262144, 262152, 262209,
  262656, 263178, 263235, 263248, 263376, 263680, 264704, 265728, 266240, 274432, 278597, 278624,
  278752, 279296, 279566, 279623, 279664, 279792, 280320, 281344, 282368, 282624, 290816, 299008,
  307200, 315392, 323584, 327680, 327688, 328192, 328974, 329216, 330240, 331264, 348192, 348320,
  349442, 393216, 393224, 393317, 394768, 394863, 394896, 397312, 405504, 413696, 417889, 418560,
  419376, 419435, 419504, 419584, 420608, 421632, 421888, 430080, 438272, 446464, 454656, 458752,
  458760, 524288, 524352, 524425, 524480, 524800, 525824, 526346, 526416, 526475, 526544, 526848,
  527872, 528384, 536576, 544768, 552960, 557068, 557152, 557197, 557280, 557824, 558848, 559118,
  559216, 559247, 559344, 559872, 560896, 561152, 569344, 577536, 585728, 589824, 589888, 590016,
  590336, 591360, 592142, 592384, 593408, 626692, 626720, 626848, 628994, 655360, 655424, 655533,
  655552, 657936, 658064, 658087, 659456, 667648, 675840, 684032, 692224, 696332, 696489, 697088,
  698112, 698928, 699043, 699056, 699136, 700160, 700416, 708608, 716800, 720896, 720960, 721088,
  765956, 786432, 786625, 786944, 787968, 788992, 789514, 789584, 789699, 789712, 790016, 790528,
  798720, 806912, 815104, 823296, 831488, 835680, 835781, 835808, 836352, 837376, 838400, 838670,
  838768, 838855, 838896, 839424, 839680, 847872, 851968, 852480, 853504, 854528, 855310, 855552,
  905248, 905376, 908546, 917504, 917733, 921104, 921232, 921327, 921600, 929792, 937984, 946176,
  954368, 962560, 970752, 975073, 975616, 976640, 977664, 978480, 978608, 978667, 978688, 978944,
  983040,
]

def xor4 (a b z : Int) : List (List Int) :=
  [[-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]]

def encodeChainAux (cur : Int) : List Int → Nat → List (List Int) × Nat × Int
  | [], v => ([], v, cur)
  | l :: ls, v =>
      let z : Int := Int.ofNat (v + 1)
      let rest := encodeChainAux z ls (v + 1)
      (xor4 cur l z ++ rest.1, rest.2.1, rest.2.2)

def encodeChain (xs : List Int) (v : Nat) : List (List Int) × Nat × Int :=
  match xs with
  | [] => ([], v, 0)
  | x :: rest => encodeChainAux x rest v

/-- Comparator `x ≤ y` (non-strict) between two 20-bit vectors of literals.
Uses 20 variables and 59 clauses; starts at counter `v`. -/
def ltGroup (xb yb : List Int) (v : Nat) : List (List Int) × Nat :=
  let h0 : Int := Int.ofNat (v + 1)
  let body := (List.range 19).flatMap (fun k =>
    let i := 19 - k
    let cur : Int := Int.ofNat (v + 1 + k)
    let nxt : Int := Int.ofNat (v + 2 + k)
    let xi := xb.getD i 0
    let yi := yb.getD i 0
    [[-cur, -xi, yi], [-cur, -xi, -yi, nxt], [-cur, xi, yi, nxt]])
  let last : List Int := [-Int.ofNat (v + 20), -xb.getD 0 0, yb.getD 0 0]
  ([h0] :: (body ++ [last]), v + 20)

def litRange (off : Nat) : List Int :=
  (List.range 20).map (fun j => Int.ofNat (j + off))

def dLits : List Int :=
  (List.range 20).map (fun j => Int.ofNat (62 + 2 * j))

def dClauses : List (List Int) :=
  (List.range 20).flatMap (fun j =>
    xor4 (Int.ofNat (j + 1)) (Int.ofNat (j + 21)) (Int.ofNat (61 + 2 * j)) ++
    xor4 (Int.ofNat (61 + 2 * j)) (Int.ofNat (j + 41)) (Int.ofNat (62 + 2 * j)))

def maskBits (u : Nat) : List Nat :=
  (List.range 20).filter (fun j => u.testBit j)

structure ParRec where
  mask : Nat
  va : Int
  vb : Int
  vc : Int
  vd : Int

def parCA (u : Nat) (v : Nat) : List (List Int) × Nat × Int :=
  encodeChain ((maskBits u).map (fun j => Int.ofNat (j + 1))) v

def parCB (u : Nat) (v : Nat) : List (List Int) × Nat × Int :=
  encodeChain ((maskBits u).map (fun j => Int.ofNat (j + 21))) (parCA u v).2.1

def parCC (u : Nat) (v : Nat) : List (List Int) × Nat × Int :=
  encodeChain ((maskBits u).map (fun j => Int.ofNat (j + 41))) (parCB u v).2.1

def parZ1 (u : Nat) (v : Nat) : Int := Int.ofNat ((parCC u v).2.1 + 1)

def parZ2 (u : Nat) (v : Nat) : Int := Int.ofNat ((parCC u v).2.1 + 2)

def parStepClauses (u : Nat) (v : Nat) : List (List Int) :=
  ((((parCA u v).1 ++ (parCB u v).1) ++ (parCC u v).1) ++
     xor4 (parCA u v).2.2 (parCB u v).2.2 (parZ1 u v)) ++
     xor4 (parZ1 u v) (parCC u v).2.2 (parZ2 u v)

def parStep (u : Nat) (v : Nat) : List (List Int) × Nat × ParRec :=
  (parStepClauses u v, (parCC u v).2.1 + 2,
   ⟨u, (parCA u v).2.2, (parCB u v).2.2, (parCC u v).2.2, parZ2 u v⟩)

def parAux : List Nat → Nat → List (List Int) × Nat × List ParRec
  | [], v => ([], v, [])
  | u :: us, v =>
      let s := parStep u v
      let r := parAux us s.2.1
      (s.1 ++ r.1, r.2.1, s.2.2 :: r.2.2)

def findPar (u : Nat) : List ParRec → Option ParRec
  | [] => none
  | r :: rest => if u == r.mask then some r else findPar u rest

def parVarOf (slot : Nat) (r : ParRec) : Int :=
  if slot = 0 then r.va else if slot = 1 then r.vb else if slot = 2 then r.vc else r.vd

def parLit (u : Nat) (slot : Nat) (par : List ParRec) : Int :=
  match findPar u par with
  | some r => parVarOf slot r
  | none => 0

def vAfterPar : Nat := (parAux maskList 160).2.1

def parClauses : List (List Int) := (parAux maskList 160).1

def parRecords : List ParRec := (parAux maskList 160).2.2

def killSlot (P : List Nat) (slot : Nat) (par : List ParRec) (v : Nat) :
    List (List Int) × Nat :=
  let k : Int := Int.ofNat (v + 1)
  let ps : List Int := P.map (fun u => parLit u slot par)
  (ps.map (fun p => [-k, -p]) ++ [[k] ++ ps], v + 1)

def killGroup (P : List Nat) (par : List ParRec) (v : Nat) :
    List (List Int) × Nat :=
  let s0 := killSlot P 0 par v
  let s1 := killSlot P 1 par s0.2
  let s2 := killSlot P 2 par s1.2
  let s3 := killSlot P 3 par s2.2
  let k0 : Int := Int.ofNat (v + 1)
  let k1 : Int := Int.ofNat (v + 2)
  let k2 : Int := Int.ofNat (v + 3)
  let k3 : Int := Int.ofNat (v + 4)
  ((((s0.1 ++ s1.1) ++ s2.1) ++ s3.1) ++ [[k0, k1, k2, k3]], s3.2)

def killAux : List (List Nat) → List ParRec → Nat → List (List Int) × Nat
  | [], _, v => ([], v)
  | P :: Ps, par, v =>
      let g := killGroup P par v
      let r := killAux Ps par g.2
      (g.1 ++ r.1, r.2)

def killClauses : List (List Int) := (killAux WperpList parRecords vAfterPar).1

def genVars : Nat := (killAux WperpList parRecords vAfterPar).2

def genClauses : List (List Int) :=
  dClauses ++ [litRange 1, litRange 21, litRange 41, dLits] ++
  (ltGroup (litRange 1) (litRange 21) 100).1 ++
  (ltGroup (litRange 21) (litRange 41) 120).1 ++
  (ltGroup (litRange 41) dLits 140).1 ++
  parClauses ++ killClauses

end S0MaskGen
