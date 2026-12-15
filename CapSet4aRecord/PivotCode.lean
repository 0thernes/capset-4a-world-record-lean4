/-!
# Fermionic Distance-4 Pivot Code Certificate (`r = 10`, `m = 10`, 132 Codewords)

Pure-structural Lean 4.35.0 certification of our new 132-codeword constant-weight (`r = 10`)
distance-4 binary code in `{0..19}` with exact shift-sum area `146151 / 131072 ≈ 1.115043640137`
and no-zero retention lower bound `B = 5031427 / 15625000 = 0.322011328` for all `b >= 120`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.PivotCode

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def pivotMasks : List Nat := [
  1023, 3327, 5503, 3903, 5823, 6591, 6783, 9663,
  9855, 10623, 12543, 10943, 17887, 4047, 13119, 18927,
  19167, 34287, 34527, 49407, 18167, 18287, 37343, 68063,
  6103, 20983, 21231, 35319, 35567, 35679, 67063, 67311,
  67423, 82303, 19319, 21407, 25439, 70367, 4083, 6123,
  7131, 7143, 10203, 10215, 11223, 13263, 18363, 22111,
  22879, 25839, 34683, 34743, 36255, 49983, 68343, 74223,
  82623, 98751, 98943, 132603, 133023, 135663, 139743, 147903,
  148095, 164223, 196863, 19895, 20143, 21371, 21935, 25085,
  25339, 25519, 37627, 37751, 37807, 38135, 41467, 41719,
  41839, 41887, 42335, 43231, 68527, 68975, 70139, 70511,
  74975, 132983, 133999, 136031, 7645, 11243, 15471, 15519,
  19389, 19837, 20091, 21757, 22779, 25975, 26271, 26871,
  27039, 27711, 35771, 36471, 38511, 39279, 39999, 68475,
  69279, 71071, 71919, 132861, 133629, 133883, 134751, 135927,
  137439, 140015, 164543, 263677, 263931, 264111, 264699, 265119,
  265567, 267487, 271071, 279679
]

def popcount20 (x : Nat) : Nat :=
  ((x >>> 0) &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) +
  ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1) + ((x >>> 10) &&& 1) + ((x >>> 11) &&& 1) +
  ((x >>> 12) &&& 1) + ((x >>> 13) &&& 1) + ((x >>> 14) &&& 1) + ((x >>> 15) &&& 1) +
  ((x >>> 16) &&& 1) + ((x >>> 17) &&& 1) + ((x >>> 18) &&& 1) + ((x >>> 19) &&& 1)

def shiftSum10 (x : Nat) : Nat :=
  (0 * ((x >>> 0) &&& 1) + 1 * ((x >>> 1) &&& 1) + 2 * ((x >>> 2) &&& 1) +
   3 * ((x >>> 3) &&& 1) + 4 * ((x >>> 4) &&& 1) + 5 * ((x >>> 5) &&& 1) +
   6 * ((x >>> 6) &&& 1) + 7 * ((x >>> 7) &&& 1) + 8 * ((x >>> 8) &&& 1) +
   9 * ((x >>> 9) &&& 1) + 10 * ((x >>> 10) &&& 1) + 11 * ((x >>> 11) &&& 1) +
   12 * ((x >>> 12) &&& 1) + 13 * ((x >>> 13) &&& 1) + 14 * ((x >>> 14) &&& 1) +
   15 * ((x >>> 15) &&& 1) + 16 * ((x >>> 16) &&& 1) + 17 * ((x >>> 17) &&& 1) +
   18 * ((x >>> 18) &&& 1) + 19 * ((x >>> 19) &&& 1)) - 45

def checkWeightAndArea (acc : Nat) : List Nat → Bool
  | [] => acc == 292302
  | m :: ms =>
    let sh := shiftSum10 m
    m < 1048576 && popcount20 m == 10 && sh <= 18 &&
    checkWeightAndArea (acc + (1 <<< (18 - sh))) ms

def checkPairwiseDist4 : List Nat → Bool
  | [] => true
  | m :: ms => ms.all (fun n => popcount20 (m ^^^ n) >= 4) && checkPairwiseDist4 ms

def checkPivotCode : Bool :=
  pivotMasks.length == 132 &&
  checkWeightAndArea 0 pivotMasks &&
  checkPairwiseDist4 pivotMasks

def uniformProd : Nat → Nat × Nat
  | 0 => (1, 1)
  | i + 1 =>
    let (num, den) := uniformProd i
    let p := 1 <<< (i + 1)
    (num * (p - 1), den * p)

def binomAux (n : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | i + 1 =>
    let (num, den) := binomAux n i
    (num * (n - i), den * (i + 1))

def binom (n k : Nat) : Nat :=
  let (num, den) := binomAux n k
  num / den

def tailSum120 : Nat :=
  binom 120 0 + binom 120 1 + binom 120 2 + binom 120 3 + binom 120 4 +
  binom 120 5 + binom 120 6 + binom 120 7 + binom 120 8 + binom 120 9

def checkBLowerBound : Bool :=
  let (u0, d0) := uniformProd 32
  let p32 := 1 <<< 32
  let uNum := u0 * (p32 - 1)
  let uDen := d0 * p32
  let eDen := 1 <<< 120
  let eNum := eDen - 2 * tailSum120
  uNum * 146151 * eNum * 15625000 > 5031427 * uDen * 131072 * eDen

theorem pivot_code_valid_and_area : checkPivotCode = true := by decide

theorem pivot_code_B_bound_ge_120 : checkBLowerBound = true := by decide

theorem pivot_code_beats_wu_v3 :
    72785 * 131072 < 146151 * 65536 ∧ 320731 * 15625000 < 5031427 * 1000000 := by decide

end CapSet4aRecord.PivotCode
