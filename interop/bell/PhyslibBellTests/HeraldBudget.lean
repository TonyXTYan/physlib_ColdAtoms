/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.HeraldRate
import PhyslibBellTests.RepeaterWait

/-!
# Attempt budgets for heralded CHSH tests

The fixed stake is 1/6 and the assumed conditional win probability
is at least 81%. Each budget is the least number of independent
attempts for which the sufficient bound in `power` reaches 5%.
The actual miss probability may cross 5% earlier.

The remote-pair count uses a herald probability of 101/1000. For the
repeater one attempt is one four-tick epoch with storage, or one tick
without storage. Swapping and reset time are neglected.
-/

namespace PhyslibBellTests.HeraldRate

-- Bound a block of j attempts outwards, repeat k times and evaluate the
-- last r attempts exactly. Check both sides of the threshold so that
-- only the powers up to the block size need expanding.
private theorem crossing (n : ℕ) (a : ℝ) (j k r : ℕ) (lo hi : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hp : 0 ≤ lo) (hl : lo ≤ a^j) (hu : a^j ≤ hi)
    (before : 1/20 < 20 * (lo^k * a^r)) (after : 20 * (hi^k * a^(r+1)) ≤ 1/20) :
    20 * a^n ≤ 1/20 ↔ j*k + r + 1 ≤ n := by
  have h₁ : 1/20 < 20 * a^(j*k + r) := by
    rw [pow_add, pow_mul]
    exact before.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hl k) (pow_nonneg ha.1 r)) (by norm_num))
  have h₂ : 20 * a^(j*k + r + 1) ≤ 1/20 := by
    rw [Nat.add_assoc, pow_add, pow_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg ha.1 _) hu k)
        (pow_nonneg ha.1 _)) (by norm_num)) after
  constructor
  · intro hn
    by_contra! h
    exact hn.not_gt (h₁.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ha.1 ha.2 (Nat.le_of_lt_succ h)) (by norm_num)))
  · intro h
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.1 ha.2 h) (by norm_num)).trans h₂

/-- Minimum for the sufficient bound, in remote-pair attempts. -/
theorem remote_budget (n : ℕ) :
    20 * rate (101/1000) ^ n ≤ 1/20 ↔ 11281 ≤ n := by
  apply crossing n _ 120 94 0 0.9382550175 0.9382550176 <;> norm_num [rate]

/-- Minimum in four-tick epochs with perfect storage. -/
theorem stored_budget (n : ℕ) :
    20 * rate (RepeaterWait.success 4) ^ n ≤ 1/20 ↔ 2879 ≤ n := by
  rw [RepeaterWait.epoch]
  apply crossing n _ 53 54 16 0.8955524381 0.8955524382 <;> norm_num [rate]

/-- Minimum in single ticks with no storage. -/
theorem single_budget (n : ℕ) :
    20 * rate (RepeaterWait.success 1) ^ n ≤ 1/20 ↔ 35613 ≤ n := by
  rw [RepeaterWait.single]
  apply crossing n _ 200 178 12 0.9669112710 0.9669112711 <;> norm_num [rate]

end PhyslibBellTests.HeraldRate
