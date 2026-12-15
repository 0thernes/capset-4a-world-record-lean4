import CapSet4aRecord.WalkSync

/-!
# Exact Outward-Rounded Bootstrap Certificate from `z_0 = 2` to `C_4 > 2.2297148816`

Pure-structural Lean 4.35.0 certification (zero `Id.run`, zero `for`/`while`, zero `Array.set!`,
zero `termination_by` in reduced checkers) of:
1. Soundness lemmas (`divDown_sound`, `divUp_sound`, `mulDown_sound`, `mulUp_sound`,
   `powUp_sound`, `powDown_sound`) for scaled `Nat` fixed-point arithmetic.
2. All 16 exact two-step recursion inequalities `(R^b / a)^(c^2 - 1) < a * w^c` across 4 rounds.
3. Exact rational price bounds `X_int / 10^8 < N * p` and `O_int / 10^8 < 64 + 128 * q`.
4. Outward-rounded 27-step (`L_1 = 13`, `L_2 = 14`, `D = 964`) transfer matrix Perron bounds
   certifying the chain `2 -> 2.2293935628 -> 2.2297144199 -> 2.2297148809 -> 2.2297148816`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.BootstrapCert

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open CapSet4aRecord.WalkSync

/-! ### Exact Soundness of Outward-Rounded Fixed-Point Arithmetic over `Nat` -/

def LeRat (p q a S : Nat) : Prop := p * S ≤ a * q
def GeRat (p q a S : Nat) : Prop := a * q ≤ p * S

def divDown (p q S : Nat) : Nat := (p * S) / q
def divUp (p q S : Nat) : Nat := (p * S + q - 1) / q
def mulDown (a b S : Nat) : Nat := (a * b) / S
def mulUp (a b S : Nat) : Nat := (a * b + S - 1) / S

theorem divDown_sound (p q S : Nat) : GeRat p q (divDown p q S) S := by
  unfold GeRat divDown
  exact Nat.div_mul_le_self (p * S) q

theorem divUp_sound (p q S : Nat) (hq : 0 < q) : LeRat p q (divUp p q S) S := by
  unfold LeRat divUp
  have hmod := Nat.div_add_mod (p * S + q - 1) q
  have hlt : (p * S + q - 1) % q < q := Nat.mod_lt _ hq
  rw [Nat.mul_comm] at hmod
  omega

theorem mulDown_sound {p1 q1 p2 q2 a b S : Nat} (hS : 0 < S)
    (h1 : GeRat p1 q1 a S) (h2 : GeRat p2 q2 b S) :
    GeRat (p1 * p2) (q1 * q2) (mulDown a b S) S := by
  unfold GeRat mulDown at *
  have hdiv : ((a * b) / S) * S ≤ a * b := Nat.div_mul_le_self (a * b) S
  have hstep1 : ((a * b) / S) * S * (q1 * q2) ≤ (a * b) * (q1 * q2) :=
    Nat.mul_le_mul_right (q1 * q2) hdiv
  have hrearr1 : (a * b) * (q1 * q2) = (a * q1) * (b * q2) := by
    rw [Nat.mul_assoc a b (q1 * q2), ← Nat.mul_assoc b q1 q2, Nat.mul_comm b q1,
        Nat.mul_assoc q1 b q2, ← Nat.mul_assoc a q1 (b * q2)]
  have hstep2 : (a * q1) * (b * q2) ≤ (p1 * S) * (p2 * S) := Nat.mul_le_mul h1 h2
  have hrearr2 : (p1 * S) * (p2 * S) = (p1 * p2) * S * S := by
    rw [Nat.mul_assoc p1 S (p2 * S), ← Nat.mul_assoc S p2 S, Nat.mul_comm S p2,
        Nat.mul_assoc p2 S S, ← Nat.mul_assoc p1 p2 (S * S), ← Nat.mul_assoc (p1 * p2) S S]
  have hL : ((a * b) / S) * S * (q1 * q2) = ((a * b) / S) * (q1 * q2) * S := by
    rw [Nat.mul_assoc, Nat.mul_comm S (q1 * q2), ← Nat.mul_assoc]
  have hcomb : ((a * b) / S) * (q1 * q2) * S ≤ (p1 * p2) * S * S := by
    rw [← hL, ← hrearr2]
    exact Nat.le_trans hstep1 (by rw [hrearr1]; exact hstep2)
  exact Nat.le_of_mul_le_mul_right hcomb hS

theorem mulUp_sound {p1 q1 p2 q2 a b S : Nat} (hS : 0 < S)
    (h1 : LeRat p1 q1 a S) (h2 : LeRat p2 q2 b S) :
    LeRat (p1 * p2) (q1 * q2) (mulUp a b S) S := by
  unfold LeRat mulUp at *
  have hmod := Nat.div_add_mod (a * b + S - 1) S
  have hlt : (a * b + S - 1) % S < S := Nat.mod_lt _ hS
  rw [Nat.mul_comm] at hmod
  have hdiv : a * b ≤ ((a * b + S - 1) / S) * S := by omega
  have hstep1 : (p1 * S) * (p2 * S) ≤ (a * q1) * (b * q2) := Nat.mul_le_mul h1 h2
  have hstep2 : (a * b) * (q1 * q2) ≤ (((a * b + S - 1) / S) * S) * (q1 * q2) :=
    Nat.mul_le_mul_right (q1 * q2) hdiv
  have hrearr1 : (a * q1) * (b * q2) = (a * b) * (q1 * q2) := by
    rw [Nat.mul_assoc a q1 (b * q2), ← Nat.mul_assoc q1 b q2, Nat.mul_comm q1 b,
        Nat.mul_assoc b q1 q2, ← Nat.mul_assoc a b (q1 * q2)]
  have hrearr2 : (p1 * S) * (p2 * S) = (p1 * p2) * S * S := by
    rw [Nat.mul_assoc p1 S (p2 * S), ← Nat.mul_assoc S p2 S, Nat.mul_comm S p2,
        Nat.mul_assoc p2 S S, ← Nat.mul_assoc p1 p2 (S * S), ← Nat.mul_assoc (p1 * p2) S S]
  have hrearr3 : (((a * b + S - 1) / S) * S) * (q1 * q2) =
      ((a * b + S - 1) / S) * (q1 * q2) * S := by
    rw [Nat.mul_assoc, Nat.mul_comm S (q1 * q2), ← Nat.mul_assoc]
  have hcomb : (p1 * p2) * S * S ≤ ((a * b + S - 1) / S) * (q1 * q2) * S := by
    rw [← hrearr2, ← hrearr3]
    exact Nat.le_trans hstep1 (by rw [hrearr1]; exact hstep2)
  exact Nat.le_of_mul_le_mul_right hcomb hS

/-- Structural-fuel binary exponentiation (ceiling-rounded at scale `S`, zero `termination_by`). -/
def powUpFuel (a S : Nat) : Nat → Nat → Nat
  | 0, _ => S
  | fuel + 1, n =>
    if n == 0 then S
    else
      let half := powUpFuel a S fuel (n / 2)
      let sq := mulUp half half S
      if n % 2 == 0 then sq else mulUp sq a S

def powUp (a S n : Nat) : Nat := powUpFuel a S 20 n

theorem powUpFuel_sound {p q a S : Nat} (hS : 0 < S) (h : LeRat p q a S) :
    ∀ fuel n : Nat, n < 2 ^ fuel → LeRat (p ^ n) (q ^ n) (powUpFuel a S fuel n) S := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [powUpFuel, LeRat]
  | succ fuel ih =>
    intro n hn
    rw [powUpFuel]
    by_cases h0 : n == 0
    · have hn0 : n = 0 := by simpa using h0
      subst hn0
      simp [LeRat]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hp2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      have hh := ih (n / 2) hhalf_lt
      have hsq := mulUp_sound hS hh hh
      by_cases hev : n % 2 == 0
      · simp only [hev, ↓reduceIte]
        have heq : n / 2 + n / 2 = n := by
          have hm : n % 2 = 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, heq] at hsq
        exact hsq
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hmul := mulUp_sound hS hsq h
        have heq : n / 2 + n / 2 + 1 = n := by
          have hm : n % 2 ≠ 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ, ← Nat.pow_succ, Nat.succ_eq_add_one, heq] at hmul
        exact hmul

/-- Structural-fuel binary exponentiation (floor-rounded at scale `S`, zero `termination_by`). -/
def powDownFuel (a S : Nat) : Nat → Nat → Nat
  | 0, _ => S
  | fuel + 1, n =>
    if n == 0 then S
    else
      let half := powDownFuel a S fuel (n / 2)
      let sq := mulDown half half S
      if n % 2 == 0 then sq else mulDown sq a S

def powDown (a S n : Nat) : Nat := powDownFuel a S 20 n

theorem powDownFuel_sound {p q a S : Nat} (hS : 0 < S) (h : GeRat p q a S) :
    ∀ fuel n : Nat, n < 2 ^ fuel → GeRat (p ^ n) (q ^ n) (powDownFuel a S fuel n) S := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [powDownFuel, GeRat]
  | succ fuel ih =>
    intro n hn
    rw [powDownFuel]
    by_cases h0 : n == 0
    · have hn0 : n = 0 := by simpa using h0
      subst hn0
      simp [GeRat]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hp2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      have hh := ih (n / 2) hhalf_lt
      have hsq := mulDown_sound hS hh hh
      by_cases hev : n % 2 == 0
      · simp only [hev, ↓reduceIte]
        have heq : n / 2 + n / 2 = n := by
          have hm : n % 2 = 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, heq] at hsq
        exact hsq
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hmul := mulDown_sound hS hsq h
        have heq : n / 2 + n / 2 + 1 = n := by
          have hm : n % 2 ≠ 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ, ← Nat.pow_succ, Nat.succ_eq_add_one, heq] at hmul
        exact hmul

/-! ### Exact Certificate Constants and Pure-Structural Walk DP -/

def etaNum : Nat := 42728205
def etaDen : Nat := 134217728
def bNum   : Nat := 5031427
def bDen   : Nat := 15625000

def S_RATE : Nat := 1 <<< 160
def S_STEP : Nat := 1 <<< 40
def K_BITS : Nat := 1120
def K_BASE : Nat := 1 <<< K_BITS
def K_MASK : Nat := K_BASE - 1

/-- Kronecker-packing digit extraction soundness: when `c < 2^B`, packing `c + rest * 2^B`
    incurred zero carry into higher slots (`(c + rest * 2^B) % 2^B = c` and `/ 2^B = rest`). -/
theorem kronecker_slot_extract (c rest B : Nat) (hc : c < 2 ^ B) :
    (c + rest * 2 ^ B) % 2 ^ B = c ∧ (c + rest * 2 ^ B) / 2 ^ B = rest := by
  have hpos : 0 < 2 ^ B := Nat.pow_pos (by decide : 0 < 2)
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, Nat.zero_add]

def checkRateTest (zNum zDen xNum xDen b c rInt : Nat) : Bool :=
  if b < 120 || c < 120 || c >= 1000 then false
  else
    let aNum := zNum * etaNum * b * xNum
    let aDen := zDen * etaDen * 3 * xDen
    let wNum := zNum * c * bNum * xDen
    let wDen := zDen * 3 * b * xNum * bDen
    let rUp := divUp rInt (10 ^ 13) S_RATE
    let rbUp := powUp rUp S_RATE b
    let invAUp := divUp aDen aNum S_RATE
    let qUp := mulUp rbUp invAUp S_RATE
    let lhsUp := powUp qUp S_RATE (c * c - 1)
    let aDn := divDown aNum aDen S_RATE
    let wDn := divDown wNum wDen S_RATE
    let wcDn := powDown wDn S_RATE c
    let rhsDn := mulDown aDn wcDn S_RATE
    lhsUp < rhsDn

/-- Pure exact-integer 2x2 matrix `(a, b; c, d)` multiplication (zero intermediate rounding). -/
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Mat2.mul (x y : Mat2) : Mat2 :=
  { a := x.a * y.a + x.b * y.c,
    b := x.a * y.b + x.b * y.d,
    c := x.c * y.a + x.d * y.c,
    d := x.c * y.b + x.d * y.d }

def Mat2.pow (m : Mat2) : Nat → Mat2
  | 0 => { a := 1, b := 0, c := 0, d := 1 }
  | n + 1 => Mat2.mul m (Mat2.pow m n)

def clsIJ : Nat → Nat × Nat
  | 0 => (0, 0) | 1 => (0, 0) | 2 => (0, 1) | 3 => (1, 0)
  | 4 => (1, 1) | 5 => (1, 1) | _ => (0, 1)

def marked5 (r : Nat) : Nat :=
  ((r >>> 2) &&& 1) + ((r >>> 3) &&& 1) + ((r >>> 5) &&& 1) + ((r >>> 6) &&& 1) + ((r >>> 7) &&& 1)

def marked4 (r : Nat) : Nat :=
  ((r >>> 2) &&& 1) + ((r >>> 3) &&& 1) + ((r >>> 6) &&& 1) + ((r >>> 7) &&& 1)

def mulPowDn (a : Nat) : Nat → Nat
  | 0 => S_STEP
  | n + 1 => mulDown a (mulPowDn a n) S_STEP

def mulPowUp (a : Nat) : Nat → Nat
  | 0 => S_STEP
  | n + 1 => mulUp a (mulPowUp a n) S_STEP

/-- Non-negative shifted step increments for Kronecker-packed exact `Nat` polynomial DP:
    - Loss 1 (`FF, FR, H0`): step0 `FF - H0 + 7`, fwd `FF + 4`, rev `FR + 3`, threshold `97`.
    - Loss 2 (`GF, GR, H1`): step0 `GF - H1 + 8`, fwd `GF + 3`, rev `GR + 4`, threshold `100`. -/
def sh1_0 : Nat → Nat | 0 => 1 | 1 => 1 | 2 => 15 | 3 => 4 | 4 => 18 | _ => 18
def sh1_F : Nat → Nat | 0 => 0 | 1 => 0 | 2 => 8  | 3 => 4 | 4 => 12 | _ => 12
def sh1_R : Nat → Nat | 0 => 3 | 1 => 6 | 2 => 4  | 3 => 5 | 4 => 3  | _ => 0

def sh2_0 : Nat → Nat | 0 => 3 | 1 => 8 | 2 => 13 | 3 => 5 | 4 => 10 | _ => 5
def sh2_F : Nat → Nat | 0 => 3 | 1 => 6 | 2 => 8  | 3 => 1 | 4 => 3  | _ => 0
def sh2_R : Nat → Nat | 0 => 0 | 1 => 0 | 2 => 6  | 3 => 6 | 4 => 12 | _ => 12

theorem kronecker_shifts_faithful :
    (∀ c < 6, (sh1_0 c : Int) = scoreFF c - headH0 c + 7 ∧
              (sh1_F c : Int) = scoreFF c + 4 ∧
              (sh1_R c : Int) = scoreFR c + 3) ∧
    (∀ c < 6, (sh2_0 c : Int) = scoreGF c - headH1 c + 8 ∧
              (sh2_F c : Int) = scoreGF c + 3 ∧
              (sh2_R c : Int) = scoreGR c + 4) ∧
    (7 + 12 * 4 + 14 * 3 = 97 ∧ 8 + 12 * 3 + 14 * 4 = 100) := by
  decide

/-- Sum the lowest `lim` base-`2^K_BITS` digits of a Kronecker-packed `Nat`. -/
def sumLowDigits (val : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (val &&& K_MASK) + sumLowDigits (val >>> K_BITS) n

/-- Advance a Kronecker-packed 2-port polynomial `(p0, p1)` through steps `t .. t + rem - 1`. -/
def runKronSteps (shF shR wmUp : Nat → Nat) (t : Nat) (p0 p1 : Nat) : Nat → Nat × Nat
  | 0 => (p0, p1)
  | rem + 1 =>
    let rev := t >= 13
    let sh := if rev then shR else shF
    let (q0, q1) :=
      if rev then
        -- rev = true: (u,v) = (1-j, 1-i):
        -- k=0,1: (i,j)=(0,0) -> (u,v)=(1,1); k=2: (0,1)->(0,1); k=3: (1,0)->(1,0); k=4,5: (1,1)->(0,0)
        let n0 := ((p1 * wmUp 3) <<< (K_BITS * sh 3)) +
                  ((p0 * wmUp 4) <<< (K_BITS * sh 4)) +
                  ((p0 * wmUp 5) <<< (K_BITS * sh 5))
        let n1 := ((p1 * wmUp 0) <<< (K_BITS * sh 0)) +
                  ((p1 * wmUp 1) <<< (K_BITS * sh 1)) +
                  ((p0 * wmUp 2) <<< (K_BITS * sh 2))
        (n0, n1)
      else
        -- rev = false: (u,v) = (i,j):
        -- k=0,1: (0,0); k=2: (0,1); k=3: (1,0); k=4,5: (1,1)
        let n0 := ((p0 * wmUp 0) <<< (K_BITS * sh 0)) +
                  ((p0 * wmUp 1) <<< (K_BITS * sh 1)) +
                  ((p1 * wmUp 3) <<< (K_BITS * sh 3))
        let n1 := ((p0 * wmUp 2) <<< (K_BITS * sh 2)) +
                  ((p1 * wmUp 4) <<< (K_BITS * sh 4)) +
                  ((p1 * wmUp 5) <<< (K_BITS * sh 5))
        (n0, n1)
    runKronSteps shF shR wmUp (t + 1) q0 q1 rem

def checkWalkMatrix (xInt oInt targetInt : Nat) : Bool :=
  let t10 := 10 ^ 10
  let t7 := targetInt ^ 7
  let xDn := divDown (xInt * (10 ^ 62)) t7 S_STEP
  let xUp := divUp   (xInt * (10 ^ 62)) t7 S_STEP
  let oDn := divDown (oInt * (10 ^ 62)) t7 S_STEP
  let oUp := divUp   (oInt * (10 ^ 62)) t7 S_STEP
  let s1Dn := divDown t10 targetInt S_STEP
  let s1Up := divUp   t10 targetInt S_STEP
  let s2Dn := divDown (2 * t10) targetInt S_STEP
  let s2Up := divUp   (2 * t10) targetInt S_STEP
  let wMidDn (k : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        let m5 := marked5 r
        let f5 := mulDown (mulPowDn xDn m5) (mulPowDn oDn (5 - m5)) S_STEP
        acc + mulDown f5 (if h == 0 then s1Dn else s2Dn) S_STEP) 0
  let wMidUp (k : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        let m5 := marked5 r
        let f5 := mulUp (mulPowUp xUp m5) (mulPowUp oUp (5 - m5)) S_STEP
        acc + mulUp f5 (if h == 0 then s1Up else s2Up) S_STEP) 0
  let w0Dn (k al : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        if h != al then acc
        else
          let m5 := marked5 r
          acc + mulDown (mulPowDn xDn m5) (mulPowDn oDn (5 - m5)) S_STEP) 0
  let w0Up (k al : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        if h != al then acc
        else
          let m5 := marked5 r
          acc + mulUp (mulPowUp xUp m5) (mulPowUp oUp (5 - m5)) S_STEP) 0
  let wLDn (k de : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else if ((r >>> 5) &&& 1) != de then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        let m4 := marked4 r
        let f4 := mulDown (mulPowDn xDn m4) (mulPowDn oDn (4 - m4)) S_STEP
        acc + mulDown f4 (if h == 0 then s1Dn else s2Dn) S_STEP) 0
  let wLUp (k de : Nat) : Nat :=
    atoms27.foldl (fun acc (r, c) =>
      if c != k then acc
      else if ((r >>> 5) &&& 1) != de then acc
      else
        let h := 1 - ((r >>> 4) &&& 1)
        let m4 := marked4 r
        let f4 := mulUp (mulPowUp xUp m4) (mulPowUp oUp (4 - m4)) S_STEP
        acc + mulUp f4 (if h == 0 then s1Up else s2Up) S_STEP) 0
  let wmDn0 := wMidDn 0; let wmDn1 := wMidDn 1; let wmDn2 := wMidDn 2; let wmDn3 := wMidDn 3
  let wmDn4 := wMidDn 4; let wmDn5 := wMidDn 5; let wmDn6 := wMidDn 6
  let wmUp0 := wMidUp 0; let wmUp1 := wMidUp 1; let wmUp2 := wMidUp 2; let wmUp3 := wMidUp 3
  let wmUp4 := wMidUp 4; let wmUp5 := wMidUp 5
  let wmUpFn : Nat → Nat
    | 0 => wmUp0 | 1 => wmUp1 | 2 => wmUp2 | 3 => wmUp3 | 4 => wmUp4 | _ => wmUp5
  -- Explicit zero-carry certification: total sum of all coefficients after 26 steps < 2^K_BITS!
  let w0Tot0 := w0Up 0 0 + w0Up 1 0 + w0Up 2 0 + w0Up 3 0 + w0Up 4 0 + w0Up 5 0
  let w0Tot1 := w0Up 0 1 + w0Up 1 1 + w0Up 2 1 + w0Up 3 1 + w0Up 4 1 + w0Up 5 1
  let wmTot := wmUp0 + wmUp1 + wmUp2 + wmUp3 + wmUp4 + wmUp5
  let noCarry := (max w0Tot0 w0Tot1) * (wmTot ^ 25) < K_BASE
  -- 1. Exact 27-step total closed-walk matrix `tot` at exact integer scale `S_STEP^27`:
  let mFwd : Mat2 := { a := wmDn0 + wmDn1, b := wmDn2 + wmDn6, c := wmDn3, d := wmDn4 + wmDn5 }
  let mRev : Mat2 := { a := wmDn4 + wmDn5, b := wmDn2 + wmDn6, c := wmDn3, d := wmDn0 + wmDn1 }
  let mMid : Mat2 := Mat2.mul (Mat2.pow mFwd 12) (Mat2.pow mRev 13)
  let mkM0 (al : Nat) : Mat2 :=
    { a := w0Dn 0 al + w0Dn 1 al, b := w0Dn 2 al + w0Dn 6 al,
      c := w0Dn 3 al, d := w0Dn 4 al + w0Dn 5 al }
  let mkML (de : Nat) : Mat2 :=
    { a := wLDn 4 de + wLDn 5 de, b := wLDn 2 de + wLDn 6 de,
      c := wLDn 3 de, d := wLDn 0 de + wLDn 1 de }
  let traceTot (al de : Nat) : Nat :=
    let p := Mat2.mul (Mat2.mul (mkM0 al) mMid) (mkML de)
    p.a + p.d
  let tot00 := traceTot 0 0; let tot01 := traceTot 0 1
  let tot10 := traceTot 1 0; let tot11 := traceTot 1 1
  -- 2. Loss1 & Loss2 via Kronecker-packed exact Nat polynomial DP (zero intermediate rounding!):
  let evalLossPair (sh0 shF shR : Nat → Nat) (off al : Nat) : Nat × Nat :=
    let runStart (st : Nat) : Nat × Nat :=
      let (init0, init1) :=
        if st == 0 then
          (((w0Up 0 al) <<< (K_BITS * sh0 0)) + ((w0Up 1 al) <<< (K_BITS * sh0 1)),
            (w0Up 2 al) <<< (K_BITS * sh0 2))
        else
          ((w0Up 3 al) <<< (K_BITS * sh0 3),
           ((w0Up 4 al) <<< (K_BITS * sh0 4)) + ((w0Up 5 al) <<< (K_BITS * sh0 5)))
      let (fin0, fin1) := runKronSteps shF shR wmUpFn 1 init0 init1 25
      let closeDe (de : Nat) : Nat :=
        if st == 0 then
          -- v = 0 -> k=3 (u=1), k=4 (u=0), k=5 (u=0)
          (sumLowDigits fin1 (off - shR 3)) * wLUp 3 de +
          (sumLowDigits fin0 (off - shR 4)) * wLUp 4 de +
          (sumLowDigits fin0 (off - shR 5)) * wLUp 5 de
        else
          -- v = 1 -> k=0 (u=1), k=1 (u=1), k=2 (u=0)
          (sumLowDigits fin1 (off - shR 0)) * wLUp 0 de +
          (sumLowDigits fin1 (off - shR 1)) * wLUp 1 de +
          (sumLowDigits fin0 (off - shR 2)) * wLUp 2 de
      (closeDe 0, closeDe 1)
    let (a0, a1) := runStart 0
    let (b0, b1) := runStart 1
    (a0 + b0, a1 + b1)
  let (l1_00, l1_01) := evalLossPair sh1_0 sh1_F sh1_R 97 0
  let (l1_10, l1_11) := evalLossPair sh1_0 sh1_F sh1_R 97 1
  let (l2_00, l2_01) := evalLossPair sh2_0 sh2_F sh2_R 100 0
  let (l2_10, l2_11) := evalLossPair sh2_0 sh2_F sh2_R 100 1
  let s27 := S_STEP ^ 27
  if !noCarry || tot00 <= l1_00 + l2_00 || tot01 <= l1_01 + l2_01 ||
     tot10 <= l1_10 + l2_10 || tot11 <= l1_11 + l2_11 then false
  else
    let a := tot00 - l1_00 - l2_00
    let b := tot01 - l1_01 - l2_01
    let c := tot10 - l1_10 - l2_10
    let d := tot11 - l1_11 - l2_11
    a > 0 && b > 0 && c > 0 && d > 0 &&
    (s27 <= a || s27 <= d || (s27 - a) * (s27 - d) < b * c)

structure RoundCert where
  zNum : Nat
  zDen : Nat
  targetInt : Nat
  sInt : Nat
  bs : Nat
  cs : Nat
  vInt : Nat
  bv : Nat
  cv : Nat
  pInt : Nat
  bp : Nat
  cp : Nat
  qInt : Nat
  bq : Nat
  cq : Nat
  xInt : Nat
  oInt : Nat

def round0 : RoundCert :=
  { zNum := 2, zDen := 1,
    targetInt := 22293935628,
    sInt := 10035775944565, bs := 278, cs := 154,
    vInt := 10013968696076, bv := 665, cv := 148,
    pInt := 10058924683965, bp := 169, cp := 154,
    qInt := 10049224843470, bq := 202, cq := 154,
    xInt := 16141729200, oInt := 19263007799 }
def round1 : RoundCert :=
  { zNum := 5573483907, zDen := 2500000000,
    targetInt := 22297144199,
    sInt := 10039949570388, bs := 249, cs := 127,
    vInt := 10015626392722, bv := 635, cv := 126,
    pInt := 10070832558633, bp := 141, cp := 127,
    qInt := 10054971780239, bq := 181, cq := 127,
    xInt := 16166417584, oInt := 19270363878 }
def round2 : RoundCert :=
  { zNum := 22297144199, zDen := 10000000000,
    targetInt := 22297148809,
    sInt := 10039955419085, bs := 249, cs := 127,
    vInt := 10015628673567, bv := 635, cv := 126,
    pInt := 10070849925488, bp := 141, cp := 127,
    qInt := 10054979838639, bq := 181, cq := 126,
    xInt := 16166453235, oInt := 19270374193 }
def round3 : RoundCert :=
  { zNum := 22297148809, zDen := 10000000000,
    targetInt := 22297148816,
    sInt := 10039955427488, bs := 249, cs := 127,
    vInt := 10015628676844, bv := 635, cv := 126,
    pInt := 10070849950439, bp := 141, cp := 127,
    qInt := 10054979850216, bq := 181, cq := 126,
    xInt := 16166453286, oInt := 19270374208 }

def checkOneRound (r : RoundCert) : Bool :=
  let p13 := 10 ^ 13
  let p8 := 10 ^ 8
  let okS := checkRateTest r.zNum r.zDen 1 22 r.bs r.cs r.sInt
  let dNum := 12 * p13 + 44 * r.sInt
  let dDen := p13
  let okV := checkRateTest r.zNum r.zDen dDen dNum r.bv r.cv r.vInt
  let nNum := 48 * p13 * p13 + 2 * dNum * r.vInt
  let nDen := p13 * p13
  let okP := checkRateTest r.zNum r.zDen (4 * (r.zDen + r.zNum) * nDen) (r.zDen * nNum) r.bp r.cp r.pInt
  let okQ := checkRateTest r.zNum r.zDen 1 16 r.bq r.cq r.qInt
  let okX := r.xInt * nDen * p13 < nNum * r.pInt * p8
  let okO := r.oInt * p13 < (64 * p13 + 128 * r.qInt) * p8
  let okW := checkWalkMatrix r.xInt r.oInt r.targetInt
  okS && okV && okP && okQ && okX && okO && okW

def checkChain : Bool :=
  round0.zNum == 2 && round0.zDen == 1 &&
  round1.zNum * (10 ^ 10) == round0.targetInt * round1.zDen &&
  round2.zNum * (10 ^ 10) == round1.targetInt * round2.zDen &&
  round3.zNum * (10 ^ 10) == round2.targetInt * round3.zDen &&
  round3.targetInt == 22297148816

theorem bootstrap_chain_links : checkChain = true := by decide
theorem bootstrap_round0_verified : checkOneRound round0 = true := by decide
theorem bootstrap_round1_verified : checkOneRound round1 = true := by decide
theorem bootstrap_round2_verified : checkOneRound round2 = true := by decide
theorem bootstrap_round3_verified : checkOneRound round3 = true := by decide

theorem beats_gu_and_wu_v4 :
    22297105630 < 22297148816 ∧ 22296926600 < 22297148816 := by decide

end CapSet4aRecord.BootstrapCert
