/-!
# Kernel-checked data for the `s = 2` column/row pairing cover

Pure `Init` Boolean reflection layer.  It contains the 7 x 9 witness matrices
of `m5`'s slices, their rank-two row-span certificates, and Boolean checks of
the three finite pairing-cover properties used to prove `TripleFree`.
No Mathlib import is used here, so this file elaborates quickly and safely.
-/
namespace N11PairCover

/-- Bit `k` of `x` as a Boolean. -/
def bit (x k : Nat) : Bool := x.testBit k

/-- Entry `(i,j)` of the 31-bit normal-form code `x` (`i,j < 6`). -/
def entryBit (x i j : Nat) : Bool :=
  match i, j with
  | 0, 0 => bit x 0
  | 0, 1 => bit x 1
  | 0, 2 => false
  | 0, 3 => bit x 2
  | 0, 4 => bit x 3
  | 0, 5 => bit x 4
  | 1, 0 => bit x 5
  | 1, 1 => bit x 6
  | 1, 2 => bit x 7
  | 1, 3 => xor (bit x 18) (bit x 25)
  | 1, 4 => bit x 19
  | 1, 5 => false
  | 2, 0 => bit x 8
  | 2, 1 => bit x 9
  | 2, 2 => bit x 10
  | 2, 3 => bit x 11
  | 2, 4 => bit x 12
  | 2, 5 => bit x 13
  | 3, 0 => bit x 14
  | 3, 1 => bit x 15
  | 3, 2 => bit x 16
  | 3, 3 => bit x 17
  | 3, 4 => bit x 18
  | 3, 5 => bit x 19
  | 4, 0 => bit x 20
  | 4, 1 => bit x 21
  | 4, 2 => bit x 22
  | 4, 3 => bit x 23
  | 4, 4 => bit x 24
  | 4, 5 => bit x 25
  | 5, 0 => bit x 26
  | 5, 1 => bit x 27
  | 5, 2 => bit x 28
  | 5, 3 => bit x 29
  | 5, 4 => bit x 30
  | 5, 5 => xor (xor (xor (xor (bit x 0) (bit x 6))
      (bit x 10)) (bit x 17)) (bit x 24)
  | _, _ => false

/-- Six-bit row mask `i` of code `x`. -/
def rowMask (x i : Nat) : Nat :=
  (if entryBit x i 0 then 1 else 0) |||
  (if entryBit x i 1 then 2 else 0) |||
  (if entryBit x i 2 then 4 else 0) |||
  (if entryBit x i 3 then 8 else 0) |||
  (if entryBit x i 4 then 16 else 0) |||
  (if entryBit x i 5 then 32 else 0)

/-- XOR of the low six bits of `m`. -/
def par6 (m : Nat) : Bool :=
  xor (m.testBit 0) (xor (m.testBit 1) (xor (m.testBit 2)
    (xor (m.testBit 3) (xor (m.testBit 4) (m.testBit 5)))))

/-- Auxiliary fold computing the row combination `uᵀ A`. -/
def rowCombAux (x u : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
      let r := rowCombAux x u i
      if u.testBit i then Nat.xor r (rowMask x i) else r

/-- Row combination `uᵀ A` as a six-bit mask. -/
def rowCombMask (x u : Nat) : Nat := rowCombAux x u 6

/-- `uᵀ A ≠ 0`. -/
def rowCombNZ (x u : Nat) : Bool := rowCombMask x u != 0

/-- `A v ≠ 0` (equivalently some row has odd dot product with `v`). -/
def mulVecNZ (x v : Nat) : Bool :=
  (List.range 6).any (fun i => par6 (Nat.land (rowMask x i) v))

/-- Value of `c14 A14 + c34 A34 + c45 A45`, where `coeff` has bits
`0,1,2` for `c14,c34,c45`. -/
def phiAt (coeff x : Nat) : Bool :=
  xor (if coeff.testBit 0 then entryBit x 1 4 else false)
    (xor (if coeff.testBit 1 then entryBit x 3 4 else false)
         (if coeff.testBit 2 then entryBit x 4 5 else false))

/-- Row-span rank certificate: rows `p,q` span all rows of `x`, and the
`(p,q) × (c1,c2)` minor is `1`. -/
def rowEqCheck (x i p q : Nat) (a b : Bool) : Bool :=
  (List.range 6).all fun j =>
    entryBit x i j == xor (a && entryBit x p j) (b && entryBit x q j)

def minorCheck (x p q c1 c2 : Nat) : Bool :=
  xor (entryBit x p c1 && entryBit x q c2)
      (entryBit x p c2 && entryBit x q c1)

def certCheck (x p q c1 c2 coefs : Nat) : Bool :=
  Nat.blt p 6 && Nat.blt q 6 && Nat.blt c1 6 && Nat.blt c2 6 &&
    minorCheck x p q c1 c2 &&
    (List.range 6).all fun i =>
      rowEqCheck x i p q (coefs.testBit (2 * i)) (coefs.testBit (2 * i + 1))

/-- Soundness check of a precomputed 64-bit column truth mask: every set bit
`u < 64` must satisfy `uᵀ A ≠ 0`. -/
def maskOkCol (x m : Nat) : Bool :=
  (List.range 64).all fun u => (!m.testBit u) || rowCombNZ x u

/-- Soundness check of a precomputed 64-bit row truth mask: every set bit
`v < 64` must satisfy `A v ≠ 0`. -/
def maskOkRow (x m : Nat) : Bool :=
  (List.range 64).all fun v => (!m.testBit v) || mulVecNZ x v

/-- Column pairing-cover checked on precomputed truth masks. -/
def checkColMasks (ms : List Nat) : Bool :=
  (List.range 63).all fun a =>
    (List.range 63).all fun b =>
      let u1 := a + 1
      let u2 := b + 1
      if u1 == u2 then true else
        (List.range 9).any fun i =>
          let m := ms.getD i 0
          m.testBit u1 && m.testBit u2 && m.testBit (Nat.xor u1 u2)

/-- Row pairing-cover checked on precomputed truth masks. -/
def checkRowMasks (ms : List Nat) : Bool :=
  (List.range 63).all fun a =>
    (List.range 63).all fun b =>
      let v1 := a + 1
      let v2 := b + 1
      if v1 == v2 then true else
        (List.range 9).any fun i =>
          let m := ms.getD i 0
          m.testBit v1 && m.testBit v2 && m.testBit (Nat.xor v1 v2)

/-- Joint cover checked on precomputed truth masks. -/
def checkJointMasks (cms rms : List Nat) : Bool :=
  (List.range 63).all fun a =>
    (List.range 63).all fun b =>
      let u := a + 1
      let v := b + 1
      (List.range 9).any fun i =>
        let cm := cms.getD i 0
        let rm := rms.getD i 0
        cm.testBit u && rm.testBit v

structure MatCert where
  code : Nat
  p : Nat
  q : Nat
  c1 : Nat
  c2 : Nat
  coefs : Nat

/-- Check all 9 certificates of a slice for `phiAt coeff = true` and rank. -/
def checkSliceData (coeff : Nat) (certs : List MatCert) : Bool :=
  certs.length == 9 &&
  (List.range 9).all (fun i =>
    let c := certs.getD i ⟨0,0,0,0,0,0⟩
    phiAt coeff c.code && certCheck c.code c.p c.q c.c1 c.c2 c.coefs)

/-- Check masks against the 9 codes of a slice. -/
def checkMaskTables (xs cms rms : List Nat) : Bool :=
  xs.length == 9 && cms.length == 9 && rms.length == 9 &&
  (List.range 9).all (fun i =>
    maskOkCol (xs.getD i 0) (cms.getD i 0) &&
    maskOkRow (xs.getD i 0) (rms.getD i 0))



/-- Slice 0: coefficients `(c14,c34,c45) = [0, 1, 0]`, 9 witness codes. -/

def slice0Coeff : Nat := 2

def slice0Codes : List Nat := [
  1110717184, 1825934767, 511155741, 1191977257, 1690648704, 1260691482, 959922379, 1007013856, 1727428096
]

def slice0ColMasks : List Nat := [
  18379173582598045680, 13751718911415146430, 12680717493302439930, 17973707757234135030, 14771582477389791180, 6916033647534759930, 17183446701635893230, 18429855317396094780, 18379173582598045680
]

def slice0RowMasks : List Nat := [
  18446631485436814950, 16707155595414453630, 9073604799573252030, 6149102341220969130, 12679145856230055930, 18446744070273617100, 15834066396943083390, 7638104514532212630, 13726364647569194430
]

def slice0Certs : List MatCert := [

  ⟨1110717184, 2, 3, 0, 4, 2960⟩,

  ⟨1825934767, 0, 1, 0, 1, 1769⟩,

  ⟨511155741, 0, 2, 0, 1, 4001⟩,

  ⟨1191977257, 0, 2, 0, 4, 2021⟩,

  ⟨1690648704, 1, 3, 0, 2, 3460⟩,

  ⟨1260691482, 0, 2, 1, 5, 1505⟩,

  ⟨959922379, 0, 1, 0, 1, 2505⟩,

  ⟨1007013856, 1, 3, 0, 3, 1172⟩,

  ⟨1727428096, 2, 3, 0, 1, 2960⟩,

]

/-- Slice 1: coefficients `(c14,c34,c45) = [1, 0, 0]`, 9 witness codes. -/

def slice1Coeff : Nat := 1

def slice1Codes : List Nat := [
  1808367694, 2063331289, 599232, 1946894336, 34084892, 170426431, 18464809, 89675185, 24853503
]

def slice1ColMasks : List Nat := [
  7421931746108637030, 15834020615329146750, 14987082344710328316, 3746770589596843980, 13751697201444673470, 8642106933839886318, 18418032968948383590, 16994261166608580030, 17112473377219262430
]

def slice1RowMasks : List Nat := [
  14984588459807555580, 13757326420715498430, 14974256829938531580, 18446562267743888730, 18446744069431361280, 13508397256371199470, 9042643025000906430, 17723176773160532730, 17973855802497802230
]

def slice1Certs : List MatCert := [

  ⟨1808367694, 0, 3, 1, 2, 1925⟩,

  ⟨2063331289, 0, 1, 0, 1, 3065⟩,

  ⟨599232, 1, 2, 1, 2, 164⟩,

  ⟨1946894336, 1, 3, 0, 4, 3204⟩,

  ⟨34084892, 0, 1, 3, 5, 1001⟩,

  ⟨170426431, 0, 1, 0, 1, 4041⟩,

  ⟨18464809, 0, 3, 0, 1, 389⟩,

  ⟨89675185, 0, 1, 0, 2, 1641⟩,

  ⟨24853503, 0, 1, 0, 2, 729⟩,

]

/-- Slice 2: coefficients `(c14,c34,c45) = [1, 1, 0]`, 9 witness codes. -/

def slice2Coeff : Nat := 3

def slice2Codes : List Nat := [
  53913870, 579213332, 29692928, 1006911721, 2078858675, 1702598653, 1690648704, 919973120, 621021485
]

def slice2ColMasks : List Nat := [
  12637089536457831930, 12680553208296615930, 17527956960069013500, 8627621159924325870, 9060938812923280830, 13751718911415146430, 14771582477389791180, 18442520918251012080, 16968857422474500030
]

def slice2RowMasks : List Nat := [
  17183409464837634030, 72057594037927680, 18379190014858756080, 9067975578121399230, 15834020615329146750, 9073555708846135230, 12679145856230055930, 15845773168030236030, 18446556791660565930
]

def slice2Certs : List MatCert := [

  ⟨53913870, 0, 2, 0, 1, 865⟩,

  ⟨579213332, 0, 2, 3, 4, 1441⟩,

  ⟨29692928, 1, 2, 2, 3, 932⟩,

  ⟨1006911721, 0, 1, 0, 1, 2121⟩,

  ⟨2078858675, 0, 1, 0, 1, 3945⟩,

  ⟨1702598653, 0, 1, 0, 1, 1769⟩,

  ⟨1690648704, 1, 3, 0, 2, 3460⟩,

  ⟨919973120, 2, 3, 0, 1, 1424⟩,

  ⟨621021485, 0, 1, 0, 4, 3049⟩,

]

/-- Slice 3: coefficients `(c14,c34,c45) = [0, 0, 1]`, 9 witness codes. -/

def slice3Coeff : Nat := 4

def slice3Codes : List Nat := [
  65237920, 719487046, 1511899345, 442508928, 33566704, 60713224, 840966866, 1451053632, 50331742
]

def slice3ColMasks : List Nat := [
  14933923156518237180, 18446575410343811430, 17183446701635893230, 18229673883140619516, 13672223126580985470, 17771098537675694070, 8897907489399234270, 18429641169332862780, 8608611920715968238
]

def slice3RowMasks : List Nat := [
  16680978821307688830, 4597963906952786940, 15553037817929776830, 14984549028849270780, 18446744071186049430, 18446649885076706730, 17527995730147201020, 8897967094045859550, 3732639666159956940
]

def slice3Certs : List MatCert := [

  ⟨65237920, 1, 2, 0, 1, 868⟩,

  ⟨719487046, 0, 4, 1, 2, 1605⟩,

  ⟨1511899345, 0, 1, 0, 1, 2505⟩,

  ⟨442508928, 1, 2, 1, 2, 2596⟩,

  ⟨33566704, 0, 1, 0, 5, 313⟩,

  ⟨60713224, 0, 2, 0, 4, 997⟩,

  ⟨840966866, 0, 1, 1, 2, 3353⟩,

  ⟨1451053632, 1, 3, 0, 1, 2964⟩,

  ⟨50331742, 0, 1, 1, 4, 777⟩,

]

/-- Slice 4: coefficients `(c14,c34,c45) = [0, 1, 1]`, 9 witness codes. -/

def slice4Coeff : Nat := 6

def slice4Codes : List Nat := [
  1745676635, 2028437704, 1368201228, 578822437, 738672736, 1678620205, 65576064, 18108736, 33556784
]

def slice4ColMasks : List Nat := [
  16707202173624040830, 13537238253534148590, 7637989519289614230, 17795586485527770870, 18389322302283907020, 11527420614905589750, 14123287592908619580, 18217007703217131516, 9042593352188280510
]

def slice4RowMasks : List Nat := [
  17183409464837634030, 18446677265493246780, 17365879128321949680, 6196766170279509930, 15845842166479306110, 13726364647569194430, 17527798591900340220, 8637266293254110190, 18446744070851810730
]

def slice4Certs : List MatCert := [

  ⟨1745676635, 0, 1, 0, 1, 2169⟩,

  ⟨2028437704, 0, 1, 1, 4, 3785⟩,

  ⟨1368201228, 0, 3, 2, 3, 2453⟩,

  ⟨578822437, 0, 2, 0, 3, 3877⟩,

  ⟨738672736, 1, 3, 0, 1, 1156⟩,

  ⟨1678620205, 0, 2, 0, 1, 1189⟩,

  ⟨65576064, 1, 3, 1, 2, 916⟩,

  ⟨18108736, 1, 2, 0, 1, 676⟩,

  ⟨33556784, 0, 1, 0, 5, 297⟩,

]

/-- Slice 5: coefficients `(c14,c34,c45) = [1, 0, 1]`, 9 witness codes. -/

def slice5Coeff : Nat := 5

def slice5Codes : List Nat := [
  1315235339, 774007584, 1773058654, 1946894336, 310575252, 940049, 53837851, 711993270, 33554512
]

def slice5ColMasks : List Nat := [
  12637095011204199930, 18226982278666384380, 8914839099970153950, 3746770589596843980, 17202586706853608430, 15546100178392897470, 18398892962585378730, 15842464737543028350, 17216942370463805166
]

def slice5RowMasks : List Nat := [
  15842511096712625790, 8627621159924325870, 18446744072840491980, 18446562267743888730, 1152657621815197680, 6196952355691298730, 16710533565516578430, 17112532324745918430, 18446744070283604940
]

def slice5Certs : List MatCert := [

  ⟨1315235339, 0, 2, 0, 1, 1633⟩,

  ⟨774007584, 1, 2, 0, 1, 2916⟩,

  ⟨1773058654, 0, 1, 1, 5, 1625⟩,

  ⟨1946894336, 1, 3, 0, 4, 3204⟩,

  ⟨310575252, 0, 1, 2, 3, 3465⟩,

  ⟨940049, 0, 1, 0, 3, 233⟩,

  ⟨53837851, 0, 3, 0, 1, 385⟩,

  ⟨711993270, 0, 1, 0, 1, 1849⟩,

  ⟨33554512, 0, 1, 1, 5, 1289⟩,

]

/-- Slice 6: coefficients `(c14,c34,c45) = [1, 1, 1]`, 9 witness codes. -/

def slice6Coeff : Nat := 7

def slice6Codes : List Nat := [
  1745258795, 545740036, 1568348128, 36709248, 43000437, 969179328, 1476919488, 977275462, 58720508
]

def slice6ColMasks : List Nat := [
  13751669821445953470, 11526523413417533430, 18391856195549003580, 14974465448778661116, 13672223126580985470, 14771805898179346380, 3746770589596843980, 7595883721513735830, 15987196961927065326
]

def slice6RowMasks : List Nat := [
  15977495970832938990, 18421410617130090330, 17973855802497802230, 11527420614905589750, 13508471730820013550, 17527956960069013500, 18446744072698936380, 4597963906952786940, 18417024271894183830
]

def slice6Certs : List MatCert := [

  ⟨1745258795, 0, 1, 0, 1, 3305⟩,

  ⟨545740036, 0, 2, 0, 3, 1509⟩,

  ⟨1568348128, 1, 3, 0, 2, 1428⟩,

  ⟨36709248, 1, 2, 0, 2, 548⟩,

  ⟨43000437, 0, 1, 0, 1, 313⟩,

  ⟨969179328, 1, 3, 1, 2, 1924⟩,

  ⟨1476919488, 1, 3, 1, 5, 3204⟩,

  ⟨977275462, 0, 4, 1, 2, 3605⟩,

  ⟨58720508, 0, 1, 0, 3, 265⟩,

]

theorem slice0Data_ok : checkSliceData slice0Coeff slice0Certs = true := rfl
theorem slice0MaskTables_ok : checkMaskTables slice0Codes slice0ColMasks slice0RowMasks = true := rfl
theorem slice0Col_ok : checkColMasks slice0ColMasks = true := rfl
theorem slice0Row_ok : checkRowMasks slice0RowMasks = true := rfl
theorem slice0Joint_ok : checkJointMasks slice0ColMasks slice0RowMasks = true := rfl
theorem slice1Data_ok : checkSliceData slice1Coeff slice1Certs = true := rfl
theorem slice1MaskTables_ok : checkMaskTables slice1Codes slice1ColMasks slice1RowMasks = true := rfl
theorem slice1Col_ok : checkColMasks slice1ColMasks = true := rfl
theorem slice1Row_ok : checkRowMasks slice1RowMasks = true := rfl
theorem slice1Joint_ok : checkJointMasks slice1ColMasks slice1RowMasks = true := rfl
theorem slice2Data_ok : checkSliceData slice2Coeff slice2Certs = true := rfl
theorem slice2MaskTables_ok : checkMaskTables slice2Codes slice2ColMasks slice2RowMasks = true := rfl
theorem slice2Col_ok : checkColMasks slice2ColMasks = true := rfl
theorem slice2Row_ok : checkRowMasks slice2RowMasks = true := rfl
theorem slice2Joint_ok : checkJointMasks slice2ColMasks slice2RowMasks = true := rfl
theorem slice3Data_ok : checkSliceData slice3Coeff slice3Certs = true := rfl
theorem slice3MaskTables_ok : checkMaskTables slice3Codes slice3ColMasks slice3RowMasks = true := rfl
theorem slice3Col_ok : checkColMasks slice3ColMasks = true := rfl
theorem slice3Row_ok : checkRowMasks slice3RowMasks = true := rfl
theorem slice3Joint_ok : checkJointMasks slice3ColMasks slice3RowMasks = true := rfl
theorem slice4Data_ok : checkSliceData slice4Coeff slice4Certs = true := rfl
theorem slice4MaskTables_ok : checkMaskTables slice4Codes slice4ColMasks slice4RowMasks = true := rfl
theorem slice4Col_ok : checkColMasks slice4ColMasks = true := rfl
theorem slice4Row_ok : checkRowMasks slice4RowMasks = true := rfl
theorem slice4Joint_ok : checkJointMasks slice4ColMasks slice4RowMasks = true := rfl
theorem slice5Data_ok : checkSliceData slice5Coeff slice5Certs = true := rfl
theorem slice5MaskTables_ok : checkMaskTables slice5Codes slice5ColMasks slice5RowMasks = true := rfl
theorem slice5Col_ok : checkColMasks slice5ColMasks = true := rfl
theorem slice5Row_ok : checkRowMasks slice5RowMasks = true := rfl
theorem slice5Joint_ok : checkJointMasks slice5ColMasks slice5RowMasks = true := rfl
theorem slice6Data_ok : checkSliceData slice6Coeff slice6Certs = true := rfl
theorem slice6MaskTables_ok : checkMaskTables slice6Codes slice6ColMasks slice6RowMasks = true := rfl
theorem slice6Col_ok : checkColMasks slice6ColMasks = true := rfl
theorem slice6Row_ok : checkRowMasks slice6RowMasks = true := rfl
theorem slice6Joint_ok : checkJointMasks slice6ColMasks slice6RowMasks = true := rfl

/-- The rank certificates and mask tables refer to the same codes, in the same order. -/
theorem slice0Certs_codes : slice0Certs.map MatCert.code = slice0Codes := rfl
theorem slice1Certs_codes : slice1Certs.map MatCert.code = slice1Codes := rfl
theorem slice2Certs_codes : slice2Certs.map MatCert.code = slice2Codes := rfl
theorem slice3Certs_codes : slice3Certs.map MatCert.code = slice3Codes := rfl
theorem slice4Certs_codes : slice4Certs.map MatCert.code = slice4Codes := rfl
theorem slice5Certs_codes : slice5Certs.map MatCert.code = slice5Codes := rfl
theorem slice6Certs_codes : slice6Certs.map MatCert.code = slice6Codes := rfl

end N11PairCover
