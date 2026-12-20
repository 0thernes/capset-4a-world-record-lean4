import CapSet4aRecord.PivotCode

/-!
The original pivot check evaluates the two-sided binomial loss at b = 120.
This module proves the same rational inequality uniformly for b ≥ 120.
All scaled quantities are natural numbers. No division is needed in the proof.
-/

namespace CapSet4aRecord.PivotCode

/-- Falling factorial, equal to k! times the number of k-subsets of n. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * falling n k

/-- k! times the sum of the coefficients of degrees 0 through k in (1+x)^n. -/
def low (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * low n k + falling n (k + 1)

private theorem shift (n k : Nat) (h : k ≤ n) :
    falling (n + 1) k = falling n k + k * falling n (k - 1) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    cases k with
    | zero => simp [falling]
    | succ k =>
      have e := ih (by omega)
      simp only [Nat.succ_sub_one] at e ⊢
      rw [falling, e]
      simp only [falling]
      rw [show n + 1 - (k + 1) = n - k by omega,
          show n - k = n - (k + 1) + 1 by omega]
      grind

/-- The two copies of the low tail lose precisely the last coefficient. -/
theorem low_step (n k : Nat) (h : k ≤ n) :
    low (n + 1) k + falling n k = 2 * low n k := by
  induction k with
  | zero => simp [low, falling]
  | succ k ih =>
    have e := ih (by omega)
    rw [low, low, shift n (k + 1) h, Nat.succ_sub_one]
    grind

def kept (n : Nat) := 2 ^ n * 362880 - 2 * low n 9

theorem kept_step (n : Nat) (h : 9 ≤ n) : 2 * kept n ≤ kept (n + 1) := by
  have e := low_step n 9 h
  unfold kept
  rw [Nat.pow_succ, Nat.mul_right_comm (2^n) 2]
  omega

def areaNum := (uniformProd 32).1 * (2^32 - 1) * 146151 * 15625000
def areaDen := (uniformProd 32).2 * 2^32 * 131072 * 5031427

theorem base_matches_table : low 120 9 = 362880 * tailSum120 := by decide

/-- Uniform rational comparison for every block length in the claimed range. -/
theorem pivot_tail_uniform (b : Nat) (hb : 120 ≤ b) :
    areaDen * (2^b * 362880) < areaNum * kept b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc]
    let n := 120 + k
    have step := Nat.mul_le_mul_left areaNum (kept_step n (by omega))
    rw [Nat.pow_succ, Nat.mul_right_comm (2^n) 2, ← Nat.mul_assoc]
    rw [Nat.mul_comm 2 (kept n), ← Nat.mul_assoc] at step
    dsimp [n] at step ⊢
    omega

end CapSet4aRecord.PivotCode
