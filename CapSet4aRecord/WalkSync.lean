/-!
# Compact Asymmetric 27-Step Walk (`L_1 = 13`, `L_2 = 14`, `D = 964`) Synchronization & Perron Criterion

Pure-structural Lean 4.35.0 certification of:
1. Exhaustive verification over all `27^3 = 19,683` ordered atom triples (forward & reverse)
   for our compact polytope-optimized integer score vectors.
2. Abstract machine-checked theorem `closed_walk_synchronization` for all `L >= 1`.
3. Abstract machine-checked algebraic 2x2 Perron--Frobenius eigenvalue criterion `perron_det_criterion`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.WalkSync

def atoms27 : List (Nat × Nat) := [
  (18, 0),
  (46, 1), (78, 1), (198, 1), (170, 1), (226, 1),
  (156, 2), (116, 2), (180, 2), (120, 2), (216, 2),
  (39, 3), (135, 3), (75, 3), (139, 3), (99, 3),
  (29, 4), (85, 4), (57, 4), (177, 4), (209, 4),
  (109, 5), (173, 5), (205, 5), (229, 5), (233, 5),
  (236, 6)
]

def scoreFF : Nat → Int
  | 0 => -4 | 1 => -4 | 2 => 4 | 3 => 0 | 4 => 8 | 5 => 8 | _ => 0

def scoreFR : Nat → Int
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => -3 | _ => 0

def scoreGF : Nat → Int
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => -2 | 4 => 0 | 5 => -3 | _ => 0

def scoreGR : Nat → Int
  | 0 => -4 | 1 => -4 | 2 => 2 | 3 => 2 | 4 => 8 | 5 => 8 | _ => 0

def headH0 : Nat → Int
  | 0 => 2 | 1 => 2 | 2 => -4 | 3 => 3 | 4 => -3 | 5 => -3 | _ => 0

def headH1 : Nat → Int
  | 0 => 5 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => -2 | 5 => 0 | _ => 0

def atomPorts (r : Nat) (rev : Bool) : Nat × Nat :=
  let i := r &&& 1
  let j := 1 - ((r >>> 1) &&& 1)
  if rev then (1 - j, 1 - i) else (i, j)

def twoOnesMask (a b c : Nat) : Nat :=
  (((a &&& b) ||| (a &&& c) ||| (b &&& c)) &&& (255 ^^^ (a &&& b &&& c))) &&& 252

def checkTriple (rev : Bool) (a1 a2 a3 : Nat × Nat) : Bool :=
  let (r1, k1) := a1; let (r2, k2) := a2; let (r3, k3) := a3
  if twoOnesMask r1 r2 r3 != 0 then true
  else
    let (u1, v1) := atomPorts r1 rev
    let (u2, v2) := atomPorts r2 rev
    let (u3, v3) := atomPorts r3 rev
    let s0 := u1 + u2 + u3
    let s1 := v1 + v2 + v3
    let witOk := (r1 == r2 && r2 == r3) || s0 == 2 || s1 == 1
    let scOk :=
      if s0 == s1 && s0 == 1 then
        let fv := if rev then scoreFR else scoreFF
        k1 != 6 && k2 != 6 && k3 != 6 &&
        fv k1 + fv k2 + fv k3 <= 0 &&
        (rev || headH0 k1 + headH0 k2 + headH0 k3 >= 1)
      else if s0 == s1 && s0 == 2 then
        let gv := if rev then scoreGR else scoreGF
        k1 != 6 && k2 != 6 && k3 != 6 &&
        gv k1 + gv k2 + gv k3 <= 0 &&
        (rev || headH1 k1 + headH1 k2 + headH1 k3 >= 1)
      else true
    witOk && scOk

def checkOrientation (rev : Bool) : Bool :=
  atoms27.all fun a1 =>
    atoms27.all fun a2 =>
      atoms27.all fun a3 => checkTriple rev a1 a2 a3

def checkAllAtomTriples : Bool :=
  atoms27.length == 27 && checkOrientation false && checkOrientation true

theorem atoms27_sync_and_scores_verified : checkAllAtomTriples = true := by decide

/-! ### Abstract Closed-Walk Synchronization Theorem (All Lengths `L >= 1`) -/

private theorem const_two_of_step {L : Nat} (hL : 0 < L) (s : Nat → Nat)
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
    calc s (u % L) = s (u % L + (u / L) * L) := (hdiv (u / L) (u % L)).symm
      _ = s u := by rw [hEq]
  intro t
  have h1 : t % L < L := Nat.mod_lt t hL
  have ht0' : s (t0 % L) = 2 := by rw [hmod]; exact ht0
  have hstep : s (t0 % L + L) = 2 := by rw [hper]; exact ht0'
  have hle : t % L ≤ t0 % L + L := Nat.le_trans (Nat.le_of_lt h1) (Nat.le_add_left L (t0 % L))
  have hdiff : t % L + (t0 % L + L - t % L) = t0 % L + L := Nat.add_sub_cancel' hle
  have hres : s (t % L) = 2 := hdec (t0 % L + L - t % L) (t % L) (by rw [hdiff]; exact hstep)
  rw [← hmod t]; exact hres

private theorem const_one_of_step {L : Nat} (hL : 0 < L) (s : Nat → Nat)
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
    calc s (u % L) = s (u % L + (u / L) * L) := (hdiv (u / L) (u % L)).symm
      _ = s u := by rw [hEq]
  intro t
  have h2 : t0 % L < L := Nat.mod_lt t0 hL
  have ht0' : s (t0 % L) = 1 := by rw [hmod]; exact ht0
  have hle : t0 % L ≤ t % L + L := Nat.le_trans (Nat.le_of_lt h2) (Nat.le_add_left L (t % L))
  have hdiff : t0 % L + (t % L + L - t0 % L) = t % L + L := Nat.add_sub_cancel' hle
  have hres : s (t % L + L) = 1 := by
    rw [← hdiff]; exact hinc (t % L + L - t0 % L) (t0 % L) ht0'
  rw [hper] at hres
  rw [← hmod t]; exact hres

/-- Abstract port-conservation & score-contradiction synchronization theorem (Gu Section 6). -/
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
    cases hwitness t (hmixed_end t (Or.inr ht)) with
    | inl h => exact h
    | inr h => omega
  have hfwd1 : ∀ t, s t = 1 → s (t + 1) = 1 := by
    intro t ht
    cases hwitness t (hmixed_neq t (Or.inl ht)) with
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

/-- For any integer 2x2 matrix `[[a, b], [c, d]]` and scale `S`, `(S - a)*(S - d) < b*c`
    algebraically implies `(2*S - (a + d))^2 < (a - d)^2 + 4*b*c`, certifying that the
    larger real eigenvalue `(a + d + √((a-d)^2 + 4bc)) / 2` strictly exceeds `S`. -/
theorem perron_det_criterion (a b c d S : Int)
    (hdet : (S - a) * (S - d) < b * c) :
    (2 * S - (a + d)) * (2 * S - (a + d)) < (a - d) * (a - d) + 4 * (b * c) := by
  have h1 : 2 * S - (a + d) = (S - a) + (S - d) := by omega
  have h2 : a - d = (S - d) - (S - a) := by omega
  have hid : ∀ x y : Int, (x + y) * (x + y) = (y - x) * (y - x) + 4 * (x * y) := by
    intro x y
    have e1 : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e2 : (y - x) * (y - x) = (y * y - y * x) - (x * y - x * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : y * x = x * y := Int.mul_comm y x
    omega
  rw [h1, h2, hid (S - a) (S - d)]
  omega

end CapSet4aRecord.WalkSync
