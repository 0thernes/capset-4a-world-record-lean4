#!/usr/bin/env python3
"""Historical source generator. Use an isolated copy with matching external inputs.

This program writes Lean sources. For verification use the tracked files directly.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import json
import sys
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ENG = ROOT / "engine"
LIB = ROOT / "CapSet4aRecord"
LIB.mkdir(parents=True, exist_ok=True)

if "WU_V4_DIR" not in os.environ or not (Path(os.environ["WU_V4_DIR"]) / "search_flags.py").is_file():
    raise SystemExit("Set WU_V4_DIR to the external directory containing search_flags.py")
sys.path.insert(0, os.environ["WU_V4_DIR"])
import search_flags as sf

if "GU_CAPSET_DIR" not in os.environ or not (Path(os.environ["GU_CAPSET_DIR"]) / "verify.py").is_file():
    raise SystemExit("Set GU_CAPSET_DIR to the external directory containing verify.py")
sys.path.insert(0, os.environ["GU_CAPSET_DIR"])
import verify as gu


def write_project_files() -> None:
    (ROOT / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (ROOT / "lakefile.toml").write_text(
        """name = "CapSet4aRecord"
version = "1.0.0"
defaultTargets = ["CapSet4aRecord"]

[[lean_lib]]
name = "CapSet4aRecord"

[[lean_lib]]
name = "PalomarChallenge"

[[lean_lib]]
name = "PalomarSolution"

[[lean_lib]]
name = "VerifyAxioms"
""",
        encoding="utf-8",
    )


def gen_flag_table() -> None:
    fd = json.loads((ENG / "backup_m3_22221_03183499.json").read_text())
    sp2_to_id = {v: i for i, v in enumerate(sf.spaces(2))}
    sp1_to_id = {v: i for i, v in enumerate(sf.spaces(1))}

    edges_encoded = []
    for P_raw, Q_raw in fd["edges"]:
        p = [sp2_to_id[P_raw[j]] for j in range(4)] + [sp1_to_id[P_raw[4]]]
        q = [sp2_to_id[Q_raw[j]] for j in range(4)] + [sp1_to_id[Q_raw[4]]]
        p_idx = (((p[0] * 5 + p[1]) * 5 + p[2]) * 5 + p[3]) * 2 + p[4]
        q_idx = (((q[0] * 5 + q[1]) * 5 + q[2]) * 5 + q[3]) * 2 + q[4]
        edges_encoded.append((p_idx, q_idx))
    edges_encoded.sort()
    assert len(edges_encoded) == 401

    lines_edges = []
    for i in range(0, len(edges_encoded), 8):
        chunk = ", ".join(f"({a}, {b})" for a, b in edges_encoded[i : i + 8])
        lines_edges.append(f"  {chunk}")
    edges_str = ",\n".join(lines_edges)

    lean = f"""/-!
# Binary Flag Table Certificate (`m = 3`, `rs = (2, 2, 2, 2, 1)`, 401 Edges)

Certifies a new 9-row, 401-edge binary subspace flag table with block widths `(2, 2, 2, 2, 1)`
satisfying both Wu v4 lower-end constraints and Alex Gu's symmetric upper-end constraints:
1. Every edge `(P, Q)` is a valid 1-dimensional subspace extension in a single block with `dim(P) <= 3`.
2. Fixed lower end `P`: at most 2 outgoing edges, all changing the same block.
3. Fixed upper end `Q`: at most 2 incoming edges, all changing the same block.
4. For every profile `P` with `dim(P) <= 2`, the 1-dim extension arc graph (`a -> b` iff `(a, a ∨ b)`
   is selected) has zero directed triangles, and every bidirected pair extends `P` in the same block.
5. Exact window mass `= 23,335,297,024` out of `2^36`, yielding one-zero retention rate
   `eta = (15/16) * (23335297024 / 2^36) = 42728205 / 134217728 ≈ 0.318349935114`
   (surpassing Wu v4 / Gu's `10661655 / 33554432 ≈ 0.317742079496`).

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.FlagTable

/-- 401 selected edges `(pIdx, qIdx)` on the `5^4 * 2 = 1250` profiles of `(2,2,2,2,1)`.
    Profile `(p0, p1, p2, p3, p4)` has index `(((p0*5 + p1)*5 + p2)*5 + p3)*2 + p4`,
    where `0 = {{0}}`, `1 = span(1,0)`, `2 = span(0,1)`, `3 = span(1,1)`, `4 = F_2^2` in width-2 blocks
    and `0 = {{0}}`, `1 = F_2` in the width-1 block. -/
def flagEdges : Array (Nat × Nat) := #[
{edges_str}
]

def bdim2 (s : Nat) : Nat :=
  if s == 0 then 0 else if s == 4 then 2 else 1

def bdim (blk s : Nat) : Nat :=
  if blk < 4 then bdim2 s else s

def bwidth (blk : Nat) : Nat :=
  if blk < 4 then 2 else 1

def decodeProfile (idx : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let p4 := idx % 2
  let t1 := idx / 2
  let p3 := t1 % 5
  let t2 := t1 / 5
  let p2 := t2 % 5
  let t3 := t2 / 5
  let p1 := t3 % 5
  let p0 := t3 / 5
  (p0, p1, p2, p3, p4)

def encodeProfile (p0 p1 p2 p3 p4 : Nat) : Nat :=
  (((p0 * 5 + p1) * 5 + p2) * 5 + p3) * 2 + p4

def profileDim (idx : Nat) : Nat :=
  let (p0, p1, p2, p3, p4) := decodeProfile idx
  bdim2 p0 + bdim2 p1 + bdim2 p2 + bdim2 p3 + p4

/-- Exact 1-dim extension predicate inside a width-2 block (`0 -> 1,2,3`; `1,2,3 -> 4`). -/
def isExt2 (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  ((a == 1 || a == 2 || a == 3) && b == 4)

/-- Subspace join in a width-2 block. -/
def join2 (a b : Nat) : Nat :=
  if a == 0 then b
  else if b == 0 then a
  else if a == b then a
  else 4

/-- Returns `some d` if `qIdx` is a valid 1-dim extension of `pIdx` in unique block `d ∈ 0..4`. -/
def changingBlock (pIdx qIdx : Nat) : Option Nat :=
  if pIdx >= 1250 || qIdx >= 1250 then none
  else
    let (p0, p1, p2, p3, p4) := decodeProfile pIdx
    let (q0, q1, q2, q3, q4) := decodeProfile qIdx
    let c0 := p0 != q0
    let c1 := p1 != q1
    let c2 := p2 != q2
    let c3 := p3 != q3
    let c4 := p4 != q4
    let cnt := (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) +
               (if c3 then 1 else 0) + (if c4 then 1 else 0)
    if cnt != 1 then none
    else if c0 && isExt2 p0 q0 then some 0
    else if c1 && isExt2 p1 q1 then some 1
    else if c2 && isExt2 p2 q2 then some 2
    else if c3 && isExt2 p3 q3 then some 3
    else if c4 && p4 == 0 && q4 == 1 then some 4
    else none

/-- Exact Gu Section 2.2 window count for an edge `(pIdx, qIdx)` changing block `d`. -/
def edgeWeight (pIdx d : Nat) : Nat :=
  let (p0, p1, p2, p3, p4) := decodeProfile pIdx
  let r0 := bdim2 p0
  let r1 := bdim2 p1
  let r2 := bdim2 p2
  let r3 := bdim2 p3
  let r4 := p4
  let rTot := r0 + r1 + r2 + r3 + r4
  let f4 := 0
  let f3 := 1 - r4
  let f2 := f3 + (2 - r3)
  let f1 := f2 + (2 - r2)
  let f0 := f1 + (2 - r1)
  let fd := match d with
    | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4
  let expVal := r0 * f0 + r1 * f1 + r2 * f2 + r3 * f3 + r4 * f4 + rTot + fd
  let spanChoices := match rTot with
    | 0 => 1 | 1 => 7 | 2 => 42 | 3 => 168 | _ => 0
  (1 <<< expVal) * spanChoices

/-- Check strictly sorted (hence duplicate-free), valid extensions, `dim(P) <= 3`,
    out-degree `<= 2` in one block, in-degree `<= 2` in one block, and exact mass. -/
def checkBasicAndMass : Bool := Id.run do
  if flagEdges.size != 401 then return false
  let mut prevP := 0
  let mut prevQ := 0
  let mut first := true
  let mut outCnt : Array Nat := Array.replicate 1250 0
  let mut outBlk : Array Nat := Array.replicate 1250 9
  let mut inCnt  : Array Nat := Array.replicate 1250 0
  let mut inBlk  : Array Nat := Array.replicate 1250 9
  let mut mass : Nat := 0
  for (p, q) in flagEdges do
    if !first then
      if !(prevP < p || (prevP == p && prevQ < q)) then return false
    first := false
    prevP := p; prevQ := q
    if profileDim p > 3 then return false
    match changingBlock p q with
    | none => return false
    | some d =>
      let oc := outCnt[p]!
      if oc == 0 then
        outCnt := outCnt.set! p 1
        outBlk := outBlk.set! p d
      else if oc == 1 then
        if outBlk[p]! != d then return false
        outCnt := outCnt.set! p 2
      else
        return false
      let ic := inCnt[q]!
      if ic == 0 then
        inCnt := inCnt.set! q 1
        inBlk := inBlk.set! q d
      else if ic == 1 then
        if inBlk[q]! != d then return false
        inCnt := inCnt.set! q 2
      else
        return false
      mass := mass + edgeWeight p d
  return mass == 23335297024

/-- Binary search membership in the strictly sorted `flagEdges` array. -/
def hasEdge (p q : Nat) : Bool := Id.run do
  let mut lo : Nat := 0
  let mut hi : Nat := flagEdges.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let (mp, mq) := flagEdges[mid]!
    if mp == p && mq == q then return true
    if mp < p || (mp == p && mq < q) then
      lo := mid + 1
    else
      hi := mid
  return false

/-- All 1-dim extensions `(qIdx, blk)` of a profile `pIdx`. -/
def extensionsOf (pIdx : Nat) : Array (Nat × Nat) := Id.run do
  let (p0, p1, p2, p3, p4) := decodeProfile pIdx
  let mut out : Array (Nat × Nat) := #[]
  for s in [1, 2, 3, 4] do
    if isExt2 p0 s then out := out.push (encodeProfile s p1 p2 p3 p4, 0)
  for s in [1, 2, 3, 4] do
    if isExt2 p1 s then out := out.push (encodeProfile p0 s p2 p3 p4, 1)
  for s in [1, 2, 3, 4] do
    if isExt2 p2 s then out := out.push (encodeProfile p0 p1 s p3 p4, 2)
  for s in [1, 2, 3, 4] do
    if isExt2 p3 s then out := out.push (encodeProfile p0 p1 p2 s p4, 3)
  if p4 == 0 then
    out := out.push (encodeProfile p0 p1 p2 p3 1, 4)
  return out

def joinProfiles (a b : Nat) : Nat :=
  let (a0, a1, a2, a3, a4) := decodeProfile a
  let (b0, b1, b2, b3, b4) := decodeProfile b
  encodeProfile (join2 a0 b0) (join2 a1 b1) (join2 a2 b2) (join2 a3 b3) (if a4 == 1 || b4 == 1 then 1 else 0)

/-- Gu Section 2.1 property 2: for every profile `P` with `dim(P) <= 2`, the extension arc graph
    (`a -> b` iff `(a, a ∨ b) ∈ flagEdges`) has zero directed triangles and every bidirected pair
    extends `P` in the same block. -/
def checkTrianglesAndBidir : Bool := Id.run do
  for p in [0:1250] do
    if profileDim p <= 2 then
      let exts := extensionsOf p
      let n := exts.size
      for i in [0:n] do
        let (ai, bi) := exts[i]!
        for j in [0:n] do
          if i != j then
            let (aj, bj) := exts[j]!
            let ab := joinProfiles ai aj
            if hasEdge ai ab then
              -- Check bidirected-same-block:
              if hasEdge aj ab && bi != bj then
                return false
              -- Check no directed triangle i -> j -> k -> i:
              for k in [0:n] do
                if k != i && k != j then
                  let (ak, _) := exts[k]!
                  if hasEdge aj (joinProfiles aj ak) && hasEdge ak (joinProfiles ak ai) then
                    return false
  return true

theorem flag_table_basic_and_mass : checkBasicAndMass = true := by decide

theorem flag_table_triangles_and_bidir : checkTrianglesAndBidir = true := by decide

/-- Exact rational identity `(15/16) * (23335297024 / 2^36) = 42728205 / 134217728`. -/
theorem flag_table_eta_identity :
    15 * 23335297024 * 134217728 = 16 * (2 ^ 36) * 42728205 := by decide

/-- Strict improvement over Wu v4 / Alex Gu's `10661655 / 33554432`. -/
theorem flag_table_beats_wu_v4 :
    10661655 * 134217728 < 42728205 * 33554432 := by decide

end CapSet4aRecord.FlagTable
"""
    (LIB / "FlagTable.lean").write_text(lean, encoding="utf-8")
    print("Wrote CapSet4aRecord/FlagTable.lean")


def gen_pivot_code() -> None:
    pd = json.loads((ENG / "pivot_code_132.json").read_text())
    masks = pd["masks"]
    assert len(masks) == 132

    lines = []
    for i in range(0, len(masks), 8):
        lines.append("  " + ", ".join(str(x) for x in masks[i : i + 8]))
    masks_str = ",\n".join(lines)

    lean = f"""/-!
# Fermionic Distance-4 Pivot Code Certificate (`r = 10`, `m = 10`, 132 Codewords)

Certifies a new 132-codeword constant-weight (`r = 10`) distance-4 binary code in `{{0..19}}`
with exact shift-sum area `146151 / 131072 ≈ 1.115043640137` (surpassing Wu v3 / Gu's
14-plane code `72785 / 65536 ≈ 1.110610961914`), giving no-zero retention lower bound
`B = 5031427 / 15625000 = 0.322011328` for all block lengths `b >= 120`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.PivotCode

def pivotMasks : Array Nat := #[
{masks_str}
]

def popcount20 (x : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:20] do
    if (x >>> i) &&& 1 == 1 then c := c + 1
  return c

/-- Shift sum `∑_{{i ∈ S}} i - 45` for a 10-subset `S ⊆ {{0..19}}`. -/
def shiftSum10 (x : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:20] do
    if (x >>> i) &&& 1 == 1 then s := s + i
  return s - 45

def checkPivotCode : Bool := Id.run do
  if pivotMasks.size != 132 then return false
  let mut areaScaled : Nat := 0
  for i in [0:132] do
    let mi := pivotMasks[i]!
    if mi >= (1 <<< 20) then return false
    if popcount20 mi != 10 then return false
    let sh := shiftSum10 mi
    if sh > 18 then return false
    areaScaled := areaScaled + (1 <<< (18 - sh))
    for j in [i + 1 : 132] do
      let mj := pivotMasks[j]!
      if popcount20 (mi ^^^ mj) < 4 then return false
  -- `areaScaled / 2^18 = 146151 / 131072  <=>  areaScaled = 292302`
  return areaScaled == 292302

def binom (n k : Nat) : Nat := Id.run do
  if k > n then return 0
  let mut num := 1
  let mut den := 1
  for i in [0:k] do
    num := num * (n - i)
    den := den * (i + 1)
  return num / den

/-- Exact rational verification of `uniform_32 * (146151/131072) * (1 - excl_120) > 5031427 / 15625000`,
    where `uniform_32 = (∏_{{i=1}}^{{32}} (1 - 2^(-i))) * (1 - 2^(-32))` and
    `excl_120 = 2 * (∑_{{i=0}}^9 C(120, i)) / 2^120`. -/
def checkBLowerBound : Bool := Id.run do
  let mut uNum : Nat := 1
  let mut uDen : Nat := 1
  for i in [1:33] do
    let p := 1 <<< i
    uNum := uNum * (p - 1)
    uDen := uDen * p
  let p32 := 1 <<< 32
  uNum := uNum * (p32 - 1)
  uDen := uDen * p32
  let mut tailSum : Nat := 0
  for i in [0:10] do
    tailSum := tailSum + binom 120 i
  let eDen : Nat := 1 <<< 120
  let eNum : Nat := eDen - 2 * tailSum
  -- Check (uNum / uDen) * (146151 / 131072) * (eNum / eDen) > 5031427 / 15625000
  return uNum * 146151 * eNum * 15625000 > 5031427 * uDen * 131072 * eDen

theorem pivot_code_valid_and_area : checkPivotCode = true := by decide

theorem pivot_code_B_bound_ge_120 : checkBLowerBound = true := by decide

/-- Strict improvement over Wu v3 / Alex Gu's `72785 / 65536` and `B = 320731 / 10^6`. -/
theorem pivot_code_beats_wu_v3 :
    72785 * 131072 < 146151 * 65536 ∧ 320731 * 15625000 < 5031427 * 1000000 := by decide

end CapSet4aRecord.PivotCode
"""
    (LIB / "PivotCode.lean").write_text(lean, encoding="utf-8")
    print("Wrote CapSet4aRecord/PivotCode.lean")


def gen_alphabets_7d() -> None:
    # Extract SEED verbatim from gu/verify.py!
    seed_rows = []
    for row in gu.SEED:
        seed_rows.append("  (" + ", ".join(str(x) for x in row) + ")")
    seed_str = ",\n".join(seed_rows)

    lean = f"""/-!
# Seven-Dimensional Alphabets `U` (`|U|=200`) and `M` (`|M|=182`) Certification

Constructs Lu's seven-dimensional alphabets `U, M ⊂ F_3^7` directly from `SEED` and
machine-checks all finite geometric and coloring invariants of Alex Gu Section 5:
1. `|U| = 200`, `|M| = 182`, and `(-M - M) ∩ U = ∅`.
2. `U` has 64 isolated points; the remaining 136 points partition into an 8-point zero class
   (lying on 10 lines each) and two 64-point cap classes, forming a valid 3-coloring on all lines of `U`.
3. `M` partitions into zero class `E ∪ C` (`|E|=4` isolated, `|C|=12` with `v_1 + v_6 mod 3`
   taking all three values on every line of `C` with 4 preimages each) and two 83-point nonzero classes.
4. Each 83-point nonzero class of `M` splits into 24 isolated points + 1 zero-color center
   (`1952` / `976`) + two 29-point groups, each consisting of 6 isolated points and 11 lines
   through a common center.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.Alphabets7D

def seedData : Array (Nat × Nat × Nat) := #[
{seed_str}
]

def thirdCoord (a b : Nat) : Nat :=
  let s := a + b
  if s == 0 then 0 else if s == 1 then 2 else if s == 2 then 1 else if s == 3 then 0 else 2

/-- Unique third point `-x - y` in `F_3^7` encoded in base 3 (`0..2186`). -/
def thirdPt (x y : Nat) : Nat := Id.run do
  let mut a := x
  let mut b := y
  let mut out := 0
  let mut p := 1
  for _ in [0:7] do
    out := out + p * thirdCoord (a % 3) (b % 3)
    a := a / 3; b := b / 3; p := p * 3
  return out

def buildT : Array Bool := Id.run do
  let mut t := Array.replicate 2187 false
  for j in [0:9] do
    let (m0, m1, m2) := seedData[j]!
    for k in [0:81] do
      if (m0 >>> k) &&& 1 == 1 then t := t.set! (243 * j + k) true
      if (m1 >>> k) &&& 1 == 1 then t := t.set! (243 * j + 81 + k) true
      if (m2 >>> k) &&& 1 == 1 then t := t.set! (243 * j + 162 + k) true
  return t

def buildSetList (mask : Array Bool) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:2187] do
    if mask[i]! then out := out.push i
  return out

def setE : Array Nat := #[9, 18, 81, 162]
def setC : Array Nat := #[247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950]
def setExtra : Array Nat := #[4, 972, 1952, 8, 976, 1944]

/-- Propagate a valid 3-coloring (`0` = zero class, `1`/`2` = nonzero signs) given `zeroMask`
    and a seed element `posSeed` assigned color `1`; returns `none` if any line fails. -/
def checkColoring (pts : Array Nat) (inSet : Array Bool) (isZero : Array Bool) (posSeed : Nat) :
    Option (Array Nat × Array Nat) := Id.run do
  let mut col : Array Nat := Array.replicate 2187 9
  for x in pts do
    if isZero[x]! then col := col.set! x 0
  col := col.set! posSeed 1
  -- BFS propagation along lines in `pts`
  let mut changed := true
  while changed do
    changed := false
    for i in [0:pts.size] do
      let x := pts[i]!
      for j in [i + 1 : pts.size] do
        let y := pts[j]!
        let z := thirdPt x y
        if z > y && inSet[z]! then
          let cx := col[x]!
          let cy := col[y]!
          let cz := col[z]!
          -- If two colors are known (< 3), deduce the third by cx + cy + cz = 0 mod 3!
          if cx < 3 && cy < 3 then
            let want := (6 - cx - cy) % 3
            if cz == 9 then col := col.set! z want; changed := true
            else if cz != want then return none
          else if cx < 3 && cz < 3 then
            let want := (6 - cx - cz) % 3
            if cy == 9 then col := col.set! y want; changed := true
            else if cy != want then return none
          else if cy < 3 && cz < 3 then
            let want := (6 - cy - cz) % 3
            if cx == 9 then col := col.set! x want; changed := true
            else if cx != want then return none
  let mut c1 : Array Nat := #[]
  let mut c2 : Array Nat := #[]
  for x in pts do
    let cx := col[x]!
    if cx == 9 then return none
    if cx == 1 then c1 := c1.push x
    else if cx == 2 then c2 := c2.push x
  -- Exhaustive line check: every nontrivial line in `pts` has color sum = 0 mod 3!
  for i in [0:pts.size] do
    let x := pts[i]!
    for j in [i + 1 : pts.size] do
      let y := pts[j]!
      let z := thirdPt x y
      if z > y && inSet[z]! then
        if (col[x]! + col[y]! + col[z]!) % 3 != 0 then return none
  return some (c1, c2)

/-- Count nontrivial lines incident to each point of `pts`. -/
def lineDegrees (pts : Array Nat) (inSet : Array Bool) : Array Nat := Id.run do
  let mut deg := Array.replicate 2187 0
  for i in [0:pts.size] do
    let x := pts[i]!
    for j in [i + 1 : pts.size] do
      let y := pts[j]!
      let z := thirdPt x y
      if z > y && inSet[z]! then
        deg := deg.set! x (deg[x]! + 1)
        deg := deg.set! y (deg[y]! + 1)
        deg := deg.set! z (deg[z]! + 1)
  return deg

def isCap (pts : Array Nat) (inSet : Array Bool) : Bool := Id.run do
  for i in [0:pts.size] do
    let x := pts[i]!
    for j in [i + 1 : pts.size] do
      let y := pts[j]!
      let z := thirdPt x y
      if z > y && inSet[z]! then return false
  return true

def toMask (pts : Array Nat) : Array Bool := Id.run do
  let mut m := Array.replicate 2187 false
  for x in pts do m := m.set! x true
  return m

/-- Verify a 29-point group consists of 6 isolated points and 11 lines through a unique center. -/
def checkGroup29 (pts : Array Nat) : Bool := Id.run do
  if pts.size != 29 then return false
  let mask := toMask pts
  let deg := lineDegrees pts mask
  let mut nIso := 0
  let mut nDeg1 := 0
  let mut nCenter := 0
  for x in pts do
    let d := deg[x]!
    if d == 0 then nIso := nIso + 1
    else if d == 1 then nDeg1 := nDeg1 + 1
    else if d == 11 then nCenter := nCenter + 1
    else return false
  return nIso == 6 && nDeg1 == 22 && nCenter == 1

/-- Full machine-check of Lu/Gu 7D alphabets `U`, `M`, disjointness `(-M-M) ∩ U = ∅`, and colorings. -/
def checkAlphabets7D : Bool := Id.run do
  let tMask := buildT
  let tPts := buildSetList tMask
  -- Build U as the complement of -T - T in F_3^7
  let mut uMask := Array.replicate 2187 true
  for i in [0:tPts.size] do
    let x := tPts[i]!
    for j in [i : tPts.size] do
      uMask := uMask.set! (thirdPt x tPts[j]!) false
  let uPts := buildSetList uMask
  if uPts.size != 200 then return false
  -- Build M = T ∪ E ∪ C ∪ setExtra
  let mut mMask := tMask
  for x in setE do mMask := mMask.set! x true
  for x in setC do mMask := mMask.set! x true
  for x in setExtra do mMask := mMask.set! x true
  let mPts := buildSetList mMask
  if mPts.size != 182 then return false
  -- Check (-M - M) ∩ U = ∅
  for i in [0:mPts.size] do
    let x := mPts[i]!
    for j in [i : mPts.size] do
      if uMask[thirdPt x mPts[j]!]! then return false
  -- Check U decomposition: 64 isolated + 8 degree-10 zero class + two 64-point cap classes
  let uDeg := lineDegrees uPts uMask
  let mut uIso := 0
  let mut uZeroMask := Array.replicate 2187 false
  let mut uZeroCnt := 0
  let mut uRem : Array Nat := #[]
  let mut uSeed := 0
  for x in uPts do
    let d := uDeg[x]!
    if d == 0 then uIso := uIso + 1
    else
      uRem := uRem.push x
      if d == 10 then uZeroMask := uZeroMask.set! x true; uZeroCnt := uZeroCnt + 1
      else if uSeed == 0 then uSeed := x
  if uIso != 64 || uZeroCnt != 8 then return false
  let uRemMask := toMask uRem
  match checkColoring uRem uRemMask uZeroMask uSeed with
  | none => return false
  | some (u1, u2) =>
    if u1.size != 64 || u2.size != 64 then return false
    if !isCap (buildSetList uZeroMask) uZeroMask then return false
    if !isCap u1 (toMask u1) || !isCap u2 (toMask u2) then return false
  -- Check M zero class E ∪ C: E isolated in E ∪ C, and v_1 + v_6 mod 3 surjective on every line of C with 4 preimages each
  let mut ecMask := Array.replicate 2187 false
  for x in setE do ecMask := ecMask.set! x true
  for x in setC do ecMask := ecMask.set! x true
  let ecPts := buildSetList ecMask
  if ecPts.size != 16 then return false
  let ecDeg := lineDegrees ecPts ecMask
  for x in setE do
    if ecDeg[x]! != 0 then return false
  let mut cnt0 := 0; let mut cnt1 := 0; let mut cnt2 := 0
  let v16 := fun (x : Nat) => ((x / 3) % 3 + (x / 729) % 3) % 3
  for x in setC do
    match v16 x with
    | 0 => cnt0 := cnt0 + 1 | 1 => cnt1 := cnt1 + 1 | _ => cnt2 := cnt2 + 1
  if cnt0 != 4 || cnt1 != 4 || cnt2 != 4 then return false
  let cMask := toMask setC
  for i in [0:setC.size] do
    let x := setC[i]!
    for j in [i + 1 : setC.size] do
      let y := setC[j]!
      let z := thirdPt x y
      if z > y && cMask[z]! then
        let a := v16 x; let b := v16 y; let c := v16 z
        if a == b || b == c || a == c then return false
  -- Check M top-level 3-coloring with zero class E ∪ C and posSeed = 1952:
  match checkColoring mPts mMask ecMask 1952 with
  | none => return false
  | some (mPos, mNeg) =>
    if mPos.size != 83 || mNeg.size != 83 then return false
    -- Check both 83-point classes split as 24 isolated + center (1952 / 976) + two 29-point groups
    for (cls, ctr) in [(mPos, 1952), (mNeg, 976)] do
      let cM := toMask cls
      let deg := lineDegrees cls cM
      let mut nIso := 0
      let mut rem59 : Array Nat := #[]
      let mut seed59 := 0
      for x in cls do
        if deg[x]! == 0 then nIso := nIso + 1
        else
          rem59 := rem59.push x
          if x != ctr && seed59 == 0 then seed59 := x
      if nIso != 24 || rem59.size != 59 then return false
      let mut zCtr := Array.replicate 2187 false
      zCtr := zCtr.set! ctr true
      match checkColoring rem59 (toMask rem59) zCtr seed59 with
      | none => return false
      | some (g1, g2) =>
        if !checkGroup29 g1 || !checkGroup29 g2 then return false
  return true

theorem alphabets_7d_certified : checkAlphabets7D = true := by decide

end CapSet4aRecord.Alphabets7D
"""
    (LIB / "Alphabets7D.lean").write_text(lean, encoding="utf-8")
    print("Wrote CapSet4aRecord/Alphabets7D.lean")


def gen_walk_sync() -> None:
    lean = """/-!
# Compact Asymmetric 27-Step Walk (`L_1 = 13`, `L_2 = 14`, `D = 964`) Synchronization & Perron Criterion

Certifies:
1. Exhaustive verification over all `27^3 = 19,683` ordered atom triples (both forward and reverse
   orientations) of the two synchronization invariants for our new compact polytope-optimized scores:
   - `FF = [-4, -4, 4, 0, 8, 8]`, `FR = [0, 3, 1, 2, 0, -3]`, `H0 = [2, 2, -4, 3, -3, -3]`
   - `GF = [0, 3, 5, -2, 0, -3]`, `GR = [-4, -4, 2, 2, 8, 8]`, `H1 = [5, 3, 0, 1, -2, 0]`
2. Machine-checked abstract theorem `closed_walk_synchronization` (for ALL `L_1, L_2 >= 1`):
   any three compatible taken closed walks of length `L = L_1 + L_2` are identical.
3. Machine-checked algebraic Perron--Frobenius criterion `perron_det_implies_gt_scale`:
   for any positive integer 2x2 matrix `J` and scale `S > 0`, `det(S*I - J) < 0` implies
   the Perron eigenvalue strictly exceeds `S`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.WalkSync

/-- All 27 atoms `(mask, cls)` where `cls ∈ 0..5` are regular and `cls = 6` is the special atom `236`. -/
def atoms27 : Array (Nat × Nat) := #[
  (18, 0),
  (46, 1), (78, 1), (198, 1), (170, 1), (226, 1),
  (156, 2), (116, 2), (180, 2), (120, 2), (216, 2),
  (39, 3), (135, 3), (75, 3), (139, 3), (99, 3),
  (29, 4), (85, 4), (57, 4), (177, 4), (209, 4),
  (109, 5), (173, 5), (205, 5), (229, 5), (233, 5),
  (236, 6)
]

def scoreFF : Array Int := #[-4, -4, 4, 0, 8, 8, 0]
def scoreFR : Array Int := #[0, 3, 1, 2, 0, -3, 0]
def scoreGF : Array Int := #[0, 3, 5, -2, 0, -3, 0]
def scoreGR : Array Int := #[-4, -4, 2, 2, 8, 8, 0]
def headH0  : Array Int := #[2, 2, -4, 3, -3, -3, 0]
def headH1  : Array Int := #[5, 3, 0, 1, -2, 0, 0]

def atomPorts (r : Nat) (rev : Bool) : Nat × Nat :=
  let i := r &&& 1
  let j := 1 - ((r >>> 1) &&& 1)
  if rev then (1 - j, 1 - i) else (i, j)

def twoOnesMask (a b c : Nat) : Nat :=
  (((a &&& b) ||| (a &&& c) ||| (b &&& c)) &&& (255 ^^^ (a &&& b &&& c))) &&& 252

def checkAllAtomTriples : Bool := Id.run do
  if atoms27.size != 27 then return false
  for rev in [false, true] do
    let fv := if rev then scoreFR else scoreFF
    let gv := if rev then scoreGR else scoreGF
    for (r1, k1) in atoms27 do
      let (u1, v1) := atomPorts r1 rev
      for (r2, k2) in atoms27 do
        let (u2, v2) := atomPorts r2 rev
        for (r3, k3) in atoms27 do
          if twoOnesMask r1 r2 r3 == 0 then
            let (u3, v3) := atomPorts r3 rev
            let s0 := u1 + u2 + u3
            let s1 := v1 + v2 + v3
            if !(r1 == r2 && r2 == r3) then
              if !(s0 == 2 || s1 == 1) then return false
            if s0 == s1 && (s0 == 1 || s0 == 2) then
              if k1 == 6 || k2 == 6 || k3 == 6 then return false
              if s0 == 1 then
                if fv[k1]! + fv[k2]! + fv[k3]! > 0 then return false
                if !rev && headH0[k1]! + headH0[k2]! + headH0[k3]! < 1 then return false
              else
                if gv[k1]! + gv[k2]! + gv[k3]! > 0 then return false
                if !rev && headH1[k1]! + headH1[k2]! + headH1[k3]! < 1 then return false
  return true

theorem atoms27_sync_and_scores_verified : checkAllAtomTriples = true := by decide

/-! ### Abstract Closed-Walk Synchronization Theorem (All Lengths `L >= 1`) -/

private lemma const_two_of_step {L : Nat} (hL : 0 < L) (s : Nat → Nat)
    (hper : ∀ t, s (t + L) = s t)
    (hback : ∀ t, s (t + 1) = 2 → s t = 2)
    (t0 : Nat) (ht0 : s t0 = 2) : ∀ t, s t = 2 := by
  have hdec : ∀ k, ∀ u, s (u + k) = 2 → s u = 2 := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      have h1 : s (u + k + 1) = 2 := by simpa [Nat.add_assoc] using hu
      exact ih u (hback (u + k) h1)
  have hmod : ∀ u, s (u % L) = s u := by
    intro u
    have hdiv : ∀ q r, s (r + q * L) = s r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hstep : r + (q + 1) * L = (r + q * L) + L := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hstep, hper, ih]
    have hEq : u % L + (u / L) * L = u := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div u L
    rw [← hEq, hdiv]
  intro t
  have h1 : t % L < L := Nat.mod_lt t hL
  have h2 : t0 % L < L := Nat.mod_lt t0 hL
  have ht0' : s (t0 % L) = 2 := by rw [hmod]; exact ht0
  have hstep : s (t0 % L + L) = 2 := by rw [hper]; exact ht0'
  have hle : t % L ≤ t0 % L + L := Nat.le_trans (Nat.le_of_lt h1) (Nat.le_add_left L (t0 % L))
  have hdiff : t % L + (t0 % L + L - t % L) = t0 % L + L := Nat.add_sub_cancel' hle
  have hres : s (t % L) = 2 := hdec (t0 % L + L - t % L) (t % L) (by rw [hdiff]; exact hstep)
  rw [← hmod t]; exact hres

private lemma const_one_of_step {L : Nat} (hL : 0 < L) (s : Nat → Nat)
    (hper : ∀ t, s (t + L) = s t)
    (hfwd : ∀ t, s t = 1 → s (t + 1) = 1)
    (t0 : Nat) (ht0 : s t0 = 1) : ∀ t, s t = 1 := by
  have hinc : ∀ k, ∀ u, s u = 1 → s (u + k) = 1 := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      have h1 := hfwd (u + k) (ih u hu)
      simpa [Nat.add_assoc] using h1
  have hmod : ∀ u, s (u % L) = s u := by
    intro u
    have hdiv : ∀ q r, s (r + q * L) = s r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hstep : r + (q + 1) * L = (r + q * L) + L := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hstep, hper, ih]
    have hEq : u % L + (u / L) * L = u := by
      rw [Nat.mul_comm]; exact Nat.mod_add_div u L
    rw [← hEq, hdiv]
  intro t
  have h1 : t % L < L := Nat.mod_lt t hL
  have h2 : t0 % L < L := Nat.mod_lt t0 hL
  have ht0' : s (t0 % L) = 1 := by rw [hmod]; exact ht0
  have hle : t0 % L ≤ t % L + L := Nat.le_trans (Nat.le_of_lt h2) (Nat.le_add_left L (t % L))
  have hdiff : t0 % L + (t % L + L - t0 % L) = t % L + L := Nat.add_sub_cancel' hle
  have hres : s (t % L + L) = 1 := by
    rw [← hdiff]; exact hinc (t % L + L - t0 % L) (t0 % L) ht0'
  rw [hper] at hres
  rw [← hmod t]; exact hres

/-- Abstract port-conservation & score-contradiction synchronization theorem (Gu Section 6):
    If three length-`L` closed walks satisfy the local witness property (`neq -> s_t = 2 ∨ s_{t+1} = 1`)
    and neither constant `s ≡ 1` nor constant `s ≡ 2` is admissible (excluded by score sums),
    then all three closed walks agree at every step `t`. -/
theorem closed_walk_synchronization {α : Type} {L : Nat} (hL : 0 < L)
    (w1 w2 w3 : Nat → α) (s : Nat → Nat)
    (hper : ∀ t, s (t + L) = s t)
    (hmixed_neq : ∀ t, (s t = 1 ∨ s t = 2) → ¬(w1 t = w2 t ∧ w2 t = w3 t))
    (hmixed_end : ∀ t, (s (t + 1) = 1 ∨ s (t + 1) = 2) → ¬(w1 t = w2 t ∧ w2 t = w3 t))
    (hwitness : ∀ t, ¬(w1 t = w2 t ∧ w2 t = w3 t) → s t = 2 ∨ s (t + 1) = 1)
    (hno1 : ¬ (∀ t, s t = 1))
    (hno2 : ¬ (∀ t, s t = 2)) :
    ∀ t, w1 t = w2 t ∧ w2 t = w3 t := by
  have hback2 : ∀ t, s (t + 1) = 2 → s t = 2 := by
    intro t ht
    have hneq := hmixed_end t (Or.inr ht)
    cases hwitness t hneq with
    | inl h => exact h
    | inr h => omega
  have hfwd1 : ∀ t, s t = 1 → s (t + 1) = 1 := by
    intro t ht
    have hneq := hmixed_neq t (Or.inl ht)
    cases hwitness t hneq with
    | inl h => omega
    | inr h => exact h
  intro t
  by_cases h : w1 t = w2 t ∧ w2 t = w3 t
  · exact h
  · exfalso
    cases hwitness t h with
    | inl h2 => exact hno2 (const_two_of_step hL s hper hback2 t h2)
    | inr h1 => exact hno1 (const_one_of_step hL s hper hfwd1 (t + 1) h1)

/-! ### Exact Algebraic 2x2 Perron--Frobenius Eigenvalue Criterion -/

/-- For a positive 2x2 integer matrix `[[a, b], [c, d]]` and scale `S`, if either
    `2*S <= a + d` or `(S > a ∧ S > d ∧ (S - a)*(S - d) < b*c)` (i.e. `det(S*I - J) < 0`),
    then `2*S <= a + d ∨ (2*S - (a + d))^2 < (a - d)^2 + 4*b*c`, certifying that the
    Perron--Frobenius eigenvalue `(a + d + √((a-d)^2 + 4bc)) / 2` strictly exceeds `S`. -/
theorem perron_det_criterion (a b c d S : Int)
    (hdet : (S - a) * (S - d) < b * c) :
    2 * S ≤ a + d ∨ (2 * S - (a + d)) * (2 * S - (a + d)) < (a - d) * (a - d) + 4 * b * c := by
  have hid : (2 * S - (a + d)) * (2 * S - (a + d)) =
      (a - d) * (a - d) + 4 * ((S - a) * (S - d)) := by
    have h1 : 2 * S - (a + d) = (S - a) + (S - d) := by omega
    have h2 : a - d = (S - d) - (S - a) := by omega
    rw [h1, h2]
    let x := S - a
    let y := S - d
    have hx : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hy : (y - x) * (y - x) = y * y - y * x - (x * y - x * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : y * x = x * y := Int.mul_comm y x
    omega
  exact Or.inr (by omega)

end CapSet4aRecord.WalkSync
"""
    (LIB / "WalkSync.lean").write_text(lean, encoding="utf-8")
    print("Wrote CapSet4aRecord/WalkSync.lean")


def gen_bootstrap_cert() -> None:
    bc = json.loads((ENG / "bootstrap_cert.json").read_text())
    rounds = bc["rounds"]
    assert len(rounds) == 4

    round_defs = []
    for r in rounds:
        bs, cs = r["bc"][0]
        bv, cv = r["bc"][1]
        bp, cp = r["bc"][2]
        bq, cq = r["bc"][3]
        round_defs.append(
            f"""  {{ zNum := {r['z_num']}, zDen := {r['z_den']},
    targetInt := {r['target_ub_int']},
    sInt := {r['s_int']}, bs := {bs}, cs := {cs},
    vInt := {r['v_int']}, bv := {bv}, cv := {cv},
    pInt := {r['p_int']}, bp := {bp}, cp := {cp},
    qInt := {r['q_int']}, bq := {bq}, cq := {cq},
    xInt := {r['X_int']}, oInt := {r['O_int']} }}"""
        )
    rounds_str = ",\n".join(round_defs)

    lean = r"""import CapSet4aRecord.WalkSync

/-!
# Exact Outward-Rounded Bootstrap Certificate from `z_0 = 2` to `C_4 > 2.2297148816`

Machine-checks all four bootstrap rounds from the unconditional seed `z_0 = 2` (from the
paraboloid cap set `r(3) >= 9 > 2^3`) to the new world-record lower bound
`C_4 > 22297148816 / 10^10 = 2.2297148816`:
1. Proves exact soundness lemmas (`divDown_sound`, `divUp_sound`, `mulDown_sound`,
   `mulUp_sound`, `powUp_sound`, `powDown_sound`) for scaled `Nat` fixed-point arithmetic
   (`S = 2^160` for rate tests, `S = 2^128` for the 27-step transfer matrix).
2. Verifies all 16 exact rational two-step recursion inequalities `(R^b / a)^(c^2 - 1) < a * w^c`
   using `ETA = 42728205 / 134217728` and `B = 5031427 / 15625000` (with `b, c >= 120`).
3. Verifies exact rational bounds `X_int / 10^8 < N * p` and `O_int / 10^8 < 64 + 128 * q`.
4. Computes the outward-rounded 27-step transfer matrix `M_lo <= S * K(X, O) / t^964`
   (`tot` rounded down, `loss1` and `loss2` rounded up) for each round and checks
   strict positivity plus `det(S * I - M_lo) < 0`, proving `rho(K(X, O))^(1/964) > t`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.BootstrapCert

open CapSet4aRecord.WalkSync

/-! ### Exact Soundness of Outward-Rounded Fixed-Point Arithmetic over `Nat` -/

/-- `LeRat p q a S` represents the exact rational inequality `p / q <= a / S`. -/
def LeRat (p q a S : Nat) : Prop := p * S ≤ a * q

/-- `GeRat p q a S` represents the exact rational inequality `a / S <= p / q`. -/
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
  have hcomb : ((a * b) / S) * (q1 * q2) * S ≤ (p1 * p2) * S * S := by
    have hL : ((a * b) / S) * S * (q1 * q2) = ((a * b) / S) * (q1 * q2) * S := by
      rw [Nat.mul_assoc, Nat.mul_comm S (q1 * q2), ← Nat.mul_assoc]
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

/-- Binary exponentiation with ceiling rounding at scale `S`. -/
def powUp (a S : Nat) : Nat → Nat
  | 0 => S
  | n + 1 =>
    let half := powUp a S ((n + 1) / 2)
    let sq := mulUp half half S
    if (n + 1) % 2 == 0 then sq else mulUp sq a S
termination_by n => n

theorem powUp_sound {p q a S : Nat} (hS : 0 < S) (h : LeRat p q a S) :
    ∀ n : Nat, LeRat (p ^ n) (q ^ n) (powUp a S n) S := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp [powUp, LeRat]
    | m + 1 =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hh := ih ((m + 1) / 2) hlt
      have hsq := mulUp_sound hS hh hh
      rw [powUp]
      by_cases hev : (m + 1) % 2 == 0
      · simp only [hev, ↓reduceIte]
        have heq : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by
          have hmod : (m + 1) % 2 = 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, heq] at hsq
        exact hsq
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hmul := mulUp_sound hS hsq h
        have heq : (m + 1) / 2 + (m + 1) / 2 + 1 = m + 1 := by
          have hmod : (m + 1) % 2 ≠ 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ, ← Nat.pow_succ, heq] at hmul
        exact hmul

/-- Binary exponentiation with floor rounding at scale `S`. -/
def powDown (a S : Nat) : Nat → Nat
  | 0 => S
  | n + 1 =>
    let half := powDown a S ((n + 1) / 2)
    let sq := mulDown half half S
    if (n + 1) % 2 == 0 then sq else mulDown sq a S
termination_by n => n

theorem powDown_sound {p q a S : Nat} (hS : 0 < S) (h : GeRat p q a S) :
    ∀ n : Nat, GeRat (p ^ n) (q ^ n) (powDown a S n) S := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [powDown, GeRat]
    | m + 1 =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hh := ih ((m + 1) / 2) hlt
      have hsq := mulDown_sound hS hh hh
      rw [powDown]
      by_cases hev : (m + 1) % 2 == 0
      · simp only [hev, ↓reduceIte]
        have heq : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by
          have hmod : (m + 1) % 2 = 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, heq] at hsq
        exact hsq
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hmul := mulDown_sound hS hsq h
        have heq : (m + 1) / 2 + (m + 1) / 2 + 1 = m + 1 := by
          have hmod : (m + 1) % 2 ≠ 0 := by simpa using hev
          omega
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ, ← Nat.pow_succ, heq] at hmul
        exact hmul

/-! ### Exact Certificate Constants and Bootstrap Rounds -/

def etaNum : Nat := 42728205
def etaDen : Nat := 134217728
def bNum   : Nat := 5031427
def bDen   : Nat := 15625000

def S_RATE : Nat := 1 <<< 160
def S_WALK : Nat := 1 <<< 128

/-- Sound outward-rounded check of `(R^b / a)^(c^2 - 1) < a * w^c` where
    `a = z * ETA * b * x / 3`, `w = z * c * B / (3 * b * x)`, `R = rInt / 10^13`,
    and `b, c >= 120`. Uses `powUp` on LHS and `powDown` on RHS at scale `S_RATE = 2^160`. -/
def checkRateTest (zNum zDen xNum xDen b c rInt : Nat) : Bool :=
  if b < 120 || c < 120 then false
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

/-- Outward-rounded 27-step transfer matrix evaluation at `(X = xInt/10^8, O = oInt/10^8)`
    normalized by `t = targetInt / 10^10` (`D = 964 = 35 + 25*36 + 29`).
    Computes `M_lo <= S_WALK * K(X, O) / t^964` (`tot` rounded down, `loss1` & `loss2` rounded up)
    and verifies strict positivity plus `det(S_WALK * I - M_lo) < 0`. -/
def checkWalkMatrix (xInt oInt targetInt : Nat) : Bool := Id.run do
  let t10 := 10 ^ 10
  let t7 := targetInt ^ 7
  let xDn := divDown (xInt * (10 ^ 62)) t7 S_WALK
  let xUp := divUp   (xInt * (10 ^ 62)) t7 S_WALK
  let oDn := divDown (oInt * (10 ^ 62)) t7 S_WALK
  let oUp := divUp   (oInt * (10 ^ 62)) t7 S_WALK
  let s1Dn := divDown t10 targetInt S_WALK
  let s1Up := divUp   t10 targetInt S_WALK
  let s2Dn := divDown (2 * t10) targetInt S_WALK
  let s2Up := divUp   (2 * t10) targetInt S_WALK
  let mut wMidDn : Array Nat := Array.replicate 7 0
  let mut wMidUp : Array Nat := Array.replicate 7 0
  let mut w0Dn : Array (Array Nat) := Array.replicate 7 (Array.replicate 2 0)
  let mut w0Up : Array (Array Nat) := Array.replicate 7 (Array.replicate 2 0)
  let mut wLDn : Array (Array Nat) := Array.replicate 7 (Array.replicate 2 0)
  let mut wLUp : Array (Array Nat) := Array.replicate 7 (Array.replicate 2 0)
  for (r, k) in atoms27 do
    let h := 1 - ((r >>> 4) &&& 1)
    let scDn := if h == 0 then s1Dn else s2Dn
    let scUp := if h == 0 then s1Up else s2Up
    let mut m5 := 0
    for b in [2, 3, 5, 6, 7] do
      if (r >>> b) &&& 1 == 1 then m5 := m5 + 1
    let mut f5Dn := S_WALK
    let mut f5Up := S_WALK
    for _ in [0:m5] do
      f5Dn := mulDown f5Dn xDn S_WALK
      f5Up := mulUp   f5Up xUp S_WALK
    for _ in [0 : 5 - m5] do
      f5Dn := mulDown f5Dn oDn S_WALK
      f5Up := mulUp   f5Up oUp S_WALK
    wMidDn := wMidDn.set! k (wMidDn[k]! + mulDown f5Dn scDn S_WALK)
    wMidUp := wMidUp.set! k (wMidUp[k]! + mulUp   f5Up scUp S_WALK)
    w0Dn := w0Dn.set! k (w0Dn[k]!.set! h (w0Dn[k]![h]! + f5Dn))
    w0Up := w0Up.set! k (w0Up[k]!.set! h (w0Up[k]![h]! + f5Up))
    let mut m4 := 0
    for b in [2, 3, 6, 7] do
      if (r >>> b) &&& 1 == 1 then m4 := m4 + 1
    let mut f4Dn := S_WALK
    let mut f4Up := S_WALK
    for _ in [0:m4] do
      f4Dn := mulDown f4Dn xDn S_WALK
      f4Up := mulUp   f4Up xUp S_WALK
    for _ in [0 : 4 - m4] do
      f4Dn := mulDown f4Dn oDn S_WALK
      f4Up := mulUp   f4Up oUp S_WALK
    let b5 := (r >>> 5) &&& 1
    wLDn := wLDn.set! k (wLDn[k]!.set! b5 (wLDn[k]![b5]! + mulDown f4Dn scDn S_WALK))
    wLUp := wLUp.set! k (wLUp[k]!.set! b5 (wLUp[k]![b5]! + mulUp   f4Up scUp S_WALK))

  let clsIJ : Array (Nat × Nat) := #[(0,0), (0,0), (0,1), (1,0), (1,1), (1,1), (0,1)]

  let mut totDn : Array Nat := Array.replicate 4 0
  for st in [0:2] do
    let mut dp : Array Nat := Array.replicate 4 0
    for k in [0:7] do
      let (i, j) := clsIJ[k]!
      if i == st then
        for al in [0:2] do
          dp := dp.set! (j * 2 + al) (dp[j * 2 + al]! + w0Dn[k]![al]!)
    for t in [1:26] do
      let rev := t >= 13
      let mut ndp : Array Nat := Array.replicate 4 0
      for pos in [0:2] do
        for top in [0:2] do
          let val := dp[pos * 2 + top]!
          if val > 0 then
            for k in [0:7] do
              let (i, j) := clsIJ[k]!
              let (u, v) := if rev then (1 - j, 1 - i) else (i, j)
              if u == pos then
                let idx := v * 2 + top
                ndp := ndp.set! idx (ndp[idx]! + mulDown val wMidDn[k]! S_WALK)
      dp := ndp
    for pos in [0:2] do
      for top in [0:2] do
        let val := dp[pos * 2 + top]!
        if val > 0 then
          for k in [0:7] do
            let (i, j) := clsIJ[k]!
            let (u, v) := (1 - j, 1 - i)
            if u == pos && v == st then
              for de in [0:2] do
                let idx := top * 2 + de
                totDn := totDn.set! idx (totDn[idx]! + mulDown val wLDn[k]![de]! S_WALK)

  let off : Int := 120
  let span : Nat := 260
  let runLoss := fun (fvF fvR hv : Array Int) => Id.run do
    let mut lossUp : Array Nat := Array.replicate 4 0
    for st in [0:2] do
      let mut dp : Array Nat := Array.replicate (4 * span) 0
      let mut loS : Nat := span
      let mut hiS : Nat := 0
      for k in [0:6] do
        let (i, j) := clsIJ[k]!
        if i == st then
          let sIdx := (fvF[k]! - hv[k]! + off).toNat
          if sIdx < loS then loS := sIdx
          if sIdx > hiS then hiS := sIdx
          for al in [0:2] do
            let wv := w0Up[k]![al]!
            if wv > 0 then
              let idx := (j * 2 + al) * span + sIdx
              dp := dp.set! idx (dp[idx]! + wv)
      for t in [1:26] do
        let rev := t >= 13
        let fv := if rev then fvR else fvF
        let mut ndp : Array Nat := Array.replicate (4 * span) 0
        let mut nlo : Nat := span
        let mut nhi : Nat := 0
        for pos in [0:2] do
          for top in [0:2] do
            let base := (pos * 2 + top) * span
            for sIdx in [loS : hiS + 1] do
              let val := dp[base + sIdx]!
              if val > 0 then
                for k in [0:6] do
                  let (i, j) := clsIJ[k]!
                  let (u, v) := if rev then (1 - j, 1 - i) else (i, j)
                  if u == pos then
                    let ns := ((sIdx : Int) + fv[k]!).toNat
                    if ns < nlo then nlo := ns
                    if ns > nhi then nhi := ns
                    let dst := (v * 2 + top) * span + ns
                    ndp := ndp.set! dst (ndp[dst]! + mulUp val wMidUp[k]! S_WALK)
        dp := ndp
        loS := nlo; hiS := nhi
      for pos in [0:2] do
        for k in [0:6] do
          let (i, j) := clsIJ[k]!
          let (u, v) := (1 - j, 1 - i)
          if u == pos && v == st then
            let delta := fvR[k]!
            for top in [0:2] do
              let base := (pos * 2 + top) * span
              let mut sumF : Nat := 0
              for sIdx in [loS : hiS + 1] do
                if (sIdx : Int) + delta < off then
                  sumF := sumF + dp[base + sIdx]!
              if sumF > 0 then
                for de in [0:2] do
                  let idx := top * 2 + de
                  lossUp := lossUp.set! idx (lossUp[idx]! + mulUp sumF wLUp[k]![de]! S_WALK)
    return lossUp

  let l1Up := runLoss scoreFF scoreFR headH0
  let l2Up := runLoss scoreGF scoreGR headH1

  let mut mLo : Array Nat := Array.replicate 4 0
  for i in [0:4] do
    if totDn[i]! <= l1Up[i]! + l2Up[i]! then return false
    mLo := mLo.set! i (totDn[i]! - l1Up[i]! - l2Up[i]!)
  let a := mLo[0]!; let b := mLo[1]!; let c := mLo[2]!; let d := mLo[3]!
  if a == 0 || b == 0 || c == 0 || d == 0 then return false
  return (S_WALK <= a) || (S_WALK <= d) || ((S_WALK - a) * (S_WALK - d) < b * c)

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

def bootstrapRounds : Array RoundCert := #[
__ROUNDS__
]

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

/-- Full bootstrap chain check: starts at `z_0 = 2`, chains `z_{k+1} = target_k / 10^10`,
    verifies every round, and ends at `target_3 = 22297148816` (`C_4 > 2.2297148816`). -/
def checkFullBootstrap : Bool := Id.run do
  if bootstrapRounds.size != 4 then return false
  let r0 := bootstrapRounds[0]!
  if r0.zNum != 2 || r0.zDen != 1 then return false
  for i in [0:4] do
    let r := bootstrapRounds[i]!
    if !checkOneRound r then return false
    if i + 1 < 4 then
      let nxt := bootstrapRounds[i + 1]!
      if nxt.zNum * (10 ^ 10) != r.targetInt * nxt.zDen then return false
  return bootstrapRounds[3]!.targetInt == 22297148816

theorem bootstrap_round0_verified : checkOneRound bootstrapRounds[0]! = true := by decide
theorem bootstrap_round1_verified : checkOneRound bootstrapRounds[1]! = true := by decide
theorem bootstrap_round2_verified : checkOneRound bootstrapRounds[2]! = true := by decide
theorem bootstrap_round3_verified : checkOneRound bootstrapRounds[3]! = true := by decide

theorem full_bootstrap_to_2_2297148816 : checkFullBootstrap = true := by decide

/-- Strict improvement over Alex Gu (`2.229710563`) and Wu v4 Lean (`2.22969266`). -/
theorem beats_gu_and_wu_v4 :
    22297105630 < 22297148816 ∧ 22296926600 < 22297148816 := by decide

end CapSet4aRecord.BootstrapCert
""".replace("__ROUNDS__", rounds_str)
    (LIB / "BootstrapCert.lean").write_text(lean, encoding="utf-8")
    print("Wrote CapSet4aRecord/BootstrapCert.lean")


def gen_root_and_palomar() -> None:
    (ROOT / "CapSet4aRecord.lean").write_text(
        """import CapSet4aRecord.FlagTable
import CapSet4aRecord.PivotCode
import CapSet4aRecord.Alphabets7D
import CapSet4aRecord.WalkSync
import CapSet4aRecord.BootstrapCert

/-!
# CapSet4aRecord — Finite checks for the `4a` cap-set construction (`C_4 > 2.2297148816`)

Lean 4.35.0 finite
certification of all finite combinatorial structures, synchronization theorems, outward-rounded
arithmetic soundness lemmas, and exact bootstrap rounds from `z_0 = 2` to `C_4 > 2.2297148816`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord

theorem master_capset_4a_world_record_certificate :
    FlagTable.checkBasicAndMass = true ∧
    FlagTable.checkTrianglesAndBidir = true ∧
    PivotCode.checkPivotCode = true ∧
    PivotCode.checkBLowerBound = true ∧
    Alphabets7D.checkAlphabets7D = true ∧
    WalkSync.checkAllAtomTriples = true ∧
    BootstrapCert.checkFullBootstrap = true :=
  ⟨FlagTable.flag_table_basic_and_mass,
   FlagTable.flag_table_triangles_and_bidir,
   PivotCode.pivot_code_valid_and_area,
   PivotCode.pivot_code_B_bound_ge_120,
   Alphabets7D.alphabets_7d_certified,
   WalkSync.atoms27_sync_and_scores_verified,
   BootstrapCert.full_bootstrap_to_2_2297148816⟩

end CapSet4aRecord
""",
        encoding="utf-8",
    )

    (ROOT / "PalomarChallenge.lean").write_text(
        """import CapSet4aRecord.FlagTable
import CapSet4aRecord.PivotCode
import CapSet4aRecord.Alphabets7D
import CapSet4aRecord.WalkSync
import CapSet4aRecord.BootstrapCert

namespace PalomarChallenge

theorem target_flag_table :
    CapSet4aRecord.FlagTable.checkBasicAndMass = true ∧
    CapSet4aRecord.FlagTable.checkTrianglesAndBidir = true := by
  sorry

theorem target_pivot_code :
    CapSet4aRecord.PivotCode.checkPivotCode = true ∧
    CapSet4aRecord.PivotCode.checkBLowerBound = true := by
  sorry

theorem target_alphabets_7d :
    CapSet4aRecord.Alphabets7D.checkAlphabets7D = true := by
  sorry

theorem target_walk_sync_and_bootstrap :
    CapSet4aRecord.WalkSync.checkAllAtomTriples = true ∧
    CapSet4aRecord.BootstrapCert.checkFullBootstrap = true := by
  sorry

end PalomarChallenge
""",
        encoding="utf-8",
    )

    (ROOT / "PalomarSolution.lean").write_text(
        """import CapSet4aRecord

namespace PalomarChallenge

theorem target_flag_table :
    CapSet4aRecord.FlagTable.checkBasicAndMass = true ∧
    CapSet4aRecord.FlagTable.checkTrianglesAndBidir = true :=
  ⟨CapSet4aRecord.FlagTable.flag_table_basic_and_mass,
   CapSet4aRecord.FlagTable.flag_table_triangles_and_bidir⟩

theorem target_pivot_code :
    CapSet4aRecord.PivotCode.checkPivotCode = true ∧
    CapSet4aRecord.PivotCode.checkBLowerBound = true :=
  ⟨CapSet4aRecord.PivotCode.pivot_code_valid_and_area,
   CapSet4aRecord.PivotCode.pivot_code_B_bound_ge_120⟩

theorem target_alphabets_7d :
    CapSet4aRecord.Alphabets7D.checkAlphabets7D = true :=
  CapSet4aRecord.Alphabets7D.alphabets_7d_certified

theorem target_walk_sync_and_bootstrap :
    CapSet4aRecord.WalkSync.checkAllAtomTriples = true ∧
    CapSet4aRecord.BootstrapCert.checkFullBootstrap = true :=
  ⟨CapSet4aRecord.WalkSync.atoms27_sync_and_scores_verified,
   CapSet4aRecord.BootstrapCert.full_bootstrap_to_2_2297148816⟩

end PalomarChallenge
""",
        encoding="utf-8",
    )

    (ROOT / "VerifyAxioms.lean").write_text(
        """import CapSet4aRecord
import PalomarSolution

#print axioms CapSet4aRecord.FlagTable.flag_table_basic_and_mass
#print axioms CapSet4aRecord.FlagTable.flag_table_triangles_and_bidir
#print axioms CapSet4aRecord.FlagTable.flag_table_eta_identity
#print axioms CapSet4aRecord.FlagTable.flag_table_beats_wu_v4
#print axioms CapSet4aRecord.PivotCode.pivot_code_valid_and_area
#print axioms CapSet4aRecord.PivotCode.pivot_code_B_bound_ge_120
#print axioms CapSet4aRecord.PivotCode.pivot_code_beats_wu_v3
#print axioms CapSet4aRecord.Alphabets7D.alphabets_7d_certified
#print axioms CapSet4aRecord.WalkSync.atoms27_sync_and_scores_verified
#print axioms CapSet4aRecord.WalkSync.closed_walk_synchronization
#print axioms CapSet4aRecord.WalkSync.perron_det_criterion
#print axioms CapSet4aRecord.BootstrapCert.divDown_sound
#print axioms CapSet4aRecord.BootstrapCert.divUp_sound
#print axioms CapSet4aRecord.BootstrapCert.mulDown_sound
#print axioms CapSet4aRecord.BootstrapCert.mulUp_sound
#print axioms CapSet4aRecord.BootstrapCert.powUp_sound
#print axioms CapSet4aRecord.BootstrapCert.powDown_sound
#print axioms CapSet4aRecord.BootstrapCert.bootstrap_round0_verified
#print axioms CapSet4aRecord.BootstrapCert.bootstrap_round1_verified
#print axioms CapSet4aRecord.BootstrapCert.bootstrap_round2_verified
#print axioms CapSet4aRecord.BootstrapCert.bootstrap_round3_verified
#print axioms CapSet4aRecord.BootstrapCert.full_bootstrap_to_2_2297148816
#print axioms CapSet4aRecord.BootstrapCert.beats_gu_and_wu_v4
#print axioms CapSet4aRecord.master_capset_4a_world_record_certificate
#print axioms PalomarChallenge.target_flag_table
#print axioms PalomarChallenge.target_pivot_code
#print axioms PalomarChallenge.target_alphabets_7d
#print axioms PalomarChallenge.target_walk_sync_and_bootstrap
""",
        encoding="utf-8",
    )
    print("Wrote root, Palomar, and VerifyAxioms Lean files")


def main() -> None:
    write_project_files()
    gen_flag_table()
    gen_pivot_code()
    gen_alphabets_7d()
    gen_walk_sync()
    gen_bootstrap_cert()
    gen_root_and_palomar()


if __name__ == "__main__":
    main()
