/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-!
# The numbers `ζ(d)` that set the critical temperature

`zetaSum d = ∑ₖ 1/kᵈ` over `k ≥ 1`, as a real number. It is `riemannZeta d`, equals `π²/6` for
`d = 2`, and lies between `1.2002` and `1.2036` for `d = 3`.
-/

namespace PhyslibColdAtoms

open Finset

/-- `ζ(d) = 1 + 1/2ᵈ + 1/3ᵈ + …` as a real number. -/
noncomputable def zetaSum (d : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d

theorem summable_zeta {d : ℕ} (hd : 2 ≤ d) : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ d := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (show 1 < d by omega))
  simpa using h

theorem one_le_zetaSum {d : ℕ} (hd : 2 ≤ d) : 1 ≤ zetaSum d := by
  have h := (summable_zeta hd).le_tsum 0 fun k _ => by positivity
  simpa [zetaSum] using h

theorem zetaSum_pos {d : ℕ} (hd : 2 ≤ d) : 0 < zetaSum d := one_pos.trans_le (one_le_zetaSum hd)

/-- `zetaSum d` is the Riemann zeta function at `d`. -/
theorem riemannZeta_eq_zetaSum {d : ℕ} (hd : 2 ≤ d) : riemannZeta d = zetaSum d := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega), zetaSum, Complex.ofReal_tsum]
  have hs : Summable fun n : ℕ => 1 / (n : ℂ) ^ d := by
    have h : Summable fun n : ℕ => ((1 / (n : ℝ) ^ d : ℝ) : ℂ) :=
      Complex.summable_ofReal.2 (Real.summable_one_div_nat_pow.2 (show 1 < d by omega))
    simpa using h
  rw [hs.tsum_eq_zero_add]
  simp [show d ≠ 0 by omega]

/-- In the plane the number is `π²/6`. -/
theorem zetaSum_two : zetaSum 2 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp [zetaSum]

private theorem partial_tail_le (m n : ℕ) (hm : 0 < m) :
    ∑ k ∈ range n, 1 / (((k + m : ℕ) : ℝ) + 1) ^ 3 ≤
      1 / (2 * (m : ℝ) * (m + 1)) - 1 / (2 * ((n : ℝ) + m) * (n + m + 1)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hy : (0 : ℝ) < n + m := by positivity
    have key : 1 / (((n : ℝ) + m) + 1) ^ 3 ≤
        1 / (2 * ((n : ℝ) + m) * (n + m + 1)) - 1 / (2 * ((n : ℝ) + m + 1) * (n + m + 2)) := by
      generalize (n : ℝ) + m = y at hy
      have e : 1 / (2 * y * (y + 1)) - 1 / (2 * (y + 1) * (y + 2)) =
          1 / (y * (y + 1) * (y + 2)) := by field_simp; ring
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast at ih ⊢
    have e2 : 1 / (2 * ((n : ℝ) + 1 + m) * (n + 1 + m + 1)) =
        1 / (2 * ((n : ℝ) + m + 1) * (n + m + 2)) := by ring_nf
    rw [e2]
    linarith

/-- Numerical value of `ζ(3)`, from its first 17 terms and a bound on the rest. -/
theorem zetaSum_three_bounds : 1.2002 < zetaSum 3 ∧ zetaSum 3 < 1.2036 := by
  have hs := summable_zeta (d := 3) (by norm_num)
  have h := hs.sum_add_tsum_nat_add 17
  have h0 : 0 ≤ ∑' k : ℕ, 1 / (((k + 17 : ℕ) : ℝ) + 1) ^ 3 := tsum_nonneg fun k => by positivity
  have h1 : ∑' k : ℕ, 1 / (((k + 17 : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / (2 * ((17 : ℕ) : ℝ) * ((17 : ℕ) + 1)) := by
    refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun n => ?_
    have h2 := partial_tail_le 17 n (by norm_num)
    have h3 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + (17 : ℕ)) * (n + (17 : ℕ) + 1)) := by positivity
    linarith
  rw [zetaSum, ← h]
  norm_num [sum_range_succ] at h0 h1 ⊢
  constructor <;> linarith

end PhyslibColdAtoms
