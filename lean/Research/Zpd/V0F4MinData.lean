import Research.Zpd.V0F4FastColumns

/-!
# Block data for the 691-point `V₀/F₄` transversal

The coordinate blocks are canonical `take`/`drop` slices.  The expected raw
minimum codes are checked block by block in kernel-feasible modules.  No
external status or rank claim is made here.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Zpd.FZPDM2.V0F4

/-- Representatives 0 through 57. -/
def repBlock00 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 0).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock00 : List Nat :=
  [17,20,16,292,290,16400,16419,16416,1,18,19,28,16481,16496,16412,24,16497,16408,16480,321,398,4373,16920,17180,16493,4477,16676,16505,4457,16692,4372,4453,4469,21,390,455,373,4461,288,4392,357,4463,4388,16485,17298,4394,16530,16914,323,25,386,463,4375,16912,16757,17107,4389,17171]

/-- Representatives 58 through 115. -/
def repBlock01 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 58).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock01 : List Nat :=
  [4374,16741,17168,322,29,394,451,16389,16423,16438,4369,4386,4385,16437,4626,16756,16421,4625,16740,4368,4387,68,374,359,4627,4452,4468,4624,25201,16420,17080,16391,16436,4371,4384,25125,17388,4370,16390,70,71,324,388,452,326,404,372,327,468,356,336,277,474,415,5,16399,16394,419]

/-- Representatives 116 through 173. -/
def repBlock02 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 116).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock02 : List Nat :=
  [17051,16500,16414,498,16959,16411,16484,496,16537,16403,16604,418,16492,17314,16410,6,16397,16395,339,278,1136,1121,416,16605,16536,16402,499,16504,16415,17048,338,279,1137,1120,16398,16393,16455,16589,16520,369,4653,4834,16744,4629,16673,4381,370,4655,294,4832,16654,16903,16588,27,16627,16674,4383,16529]

/-- Representatives 174 through 231. -/
def repBlock03 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 174).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock03 : List Nat :=
  [17081,4630,16417,17210,4628,16547,16672,4382,16655,16911,31,368,4654,298,4833,4470,4380,296,4456,4631,358,4460,291,4744,72,1160,1161,23,16454,16521,353,4818,4637,4377,16689,4786,16764,355,4819,4636,16651,16999,30,16593,4785,16942,16546,4378,16691,4376,4455,289,4745,4476,76,1153,22,354]

/-- Representatives 232 through 289. -/
def repBlock04 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 232).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock04 : List Nat :=
  [4639,295,4784,16943,4379,16688,352,4817,4638,293,16650,26,4739,4391,16431,16428,4478,16680,16458,74,4390,16939,16478,25136,4430,17376,1125,448,1124,466,4396,4399,367,16474,4426,4723,4395,16462,16440,78,16442,4647,16700,4459,16463,79,16475,17072,4427,16913,4393,16459,75,4651,384,403,378,1140]

/-- Representatives 290 through 347. -/
def repBlock05 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 290).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock05 : List Nat :=
  [84,504,428,396,456,425,412,116,472,100,17409,17698,17702,85,101,117,427,17716,17662,510,17700,17579,508,17697,17577,426,16635,86,1381,1380,17410,16524,424,17713,17661,511,16558,17411,16584,87,1396,1686,1716,16780,16796,4837,16568,17332,4541,17068,18119,491,430,16861,4543,18329,17449,4838]

/-- Representatives 348 through 405. -/
def repBlock06 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 348).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock06 : List Nat :=
  [18310,4836,16634,4542,446,431,16580,17469,17863,4796,4540,392,461,408,104,1169,429,16557,17124,4798,507,18141,4797,16793,460,1233,492,393,16559,16516,17798,506,16808,17148,16860,16844,4845,5152,4537,17060,26145,5168,4539,17441,4846,25460,4844,4538,16811,17613,4788,4536,1241,4504,1181,88,344,360]

/-- Representatives 406 through 463. -/
def repBlock07 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 406).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock07 : List Nat :=
  [376,17421,17816,89,16631,490,350,17419,348,17417,447,90,17422,1659,1642,351,17418,17423,91,16630,16792,17288,4789,4791,4790,17063,25188,4589,16776,17457,4590,4591,17545,16894,380,364,346,16551,16550,347,4397,4398,16429,16441,17019,17262,363,17031,4505,16517,445,103,470,16525,16519,441,107,382]

/-- Representatives 464 through 521. -/
def repBlock08 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 464).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock08 : List Nat :=
  [17350,4507,16581,489,16585,407,5137,5154,5171,5165,5153,5169,17709,17721,27683,5139,26674,5138,17830,17911,17796,17860,119,102,443,494,16570,16623,5779,18353,5150,1240,17902,16777,5310,5358,106,5179,17710,5147,18145,1180,17851,5311,16845,5307,5166,105,26663,5340,17836,5309,5272,17865,17805,5305,1433,5146]

/-- Representatives 522 through 579. -/
def repBlock09 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 522).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock09 : List Nat :=
  [16622,4829,17458,17720,17831,18381,1432,1468,473,1500,16571,17674,17708,1464,17675,4830,17979,5691,17901,5357,17443,413,18057,18222,17678,4743,7103,1370,1371,4731,26417,1449,1451,16661,16921,16938,1152,16797,16745,16781,16765,377,4646,365,4737,17074,16663,17309,16662,17007,17110,16678,17183,4721,334,449,16667,4722]

/-- Representatives 580 through 637. -/
def repBlock10 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 580).take 58

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock10 : List Nat :=
  [389,391,361,4645,16677,16671,16682,330,387,17125,16695,16922,4650,331,385,4649,16693,16666,16703,4738,454,20485,21081,21203,20589,21075,20601,21073,20525,21209,20486,20517,21405,20487,4749,16714,21157,17095,20527,25402,25401,21342,299,434,4822,21127,20538,483,21083,17037,16718,21133,25398,20534,25397,21241,469,16701]

/-- Representatives 638 through 690. -/
def repBlock11 : List (Fin 8 → GF4c) :=
  (v0f4RepCoords.drop 638).take 53

/-- Their 58 externally suggested, but kernel-checked-below, minimum codes. -/
def minBlock11 : List Nat :=
  [465,435,1171,1154,1172,21107,21449,438,21233,486,20491,16681,17335,366,16955,17073,287,4734,405,283,16715,25454,401,20519,29221,4825,17022,282,439,21115,20603,20590,16830,17470,297,16831,17451,1948,22412,20570,17967,20571,18316,18120,1715,22179,20574,16829,20653,303,1158,26935,30759]

/-- The twelve coordinate blocks. -/
def repBlocks : List (List (Fin 8 → GF4c)) :=
  [repBlock00,repBlock01,repBlock02,repBlock03,repBlock04,repBlock05,repBlock06,repBlock07,repBlock08,repBlock09,repBlock10,repBlock11]

/-- The twelve expected-minimum blocks. -/
def minBlocks : List (List Nat) :=
  [minBlock00,minBlock01,minBlock02,minBlock03,minBlock04,minBlock05,minBlock06,minBlock07,minBlock08,minBlock09,minBlock10,minBlock11]

/-- All expected minimum codes in block order. -/
def minCodes : List Nat := minBlocks.flatten

/-- The coordinate blocks reassemble the original 691-point list. -/
theorem repBlocks_join : repBlocks.flatten = v0f4RepCoords := by
  rfl

/-- The minimum list has the expected 691 entries. -/
theorem minCodes_length : minCodes.length = 691 := by
  exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.repBlocks
#print axioms Zpd.FZPDM2.V0F4.minBlocks
#print axioms Zpd.FZPDM2.V0F4.minCodes
#print axioms Zpd.FZPDM2.V0F4.repBlocks_join
#print axioms Zpd.FZPDM2.V0F4.minCodes_length
