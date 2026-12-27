/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# A quadratic bound for conditional sign errors

## Overview

Let x be the expected number of disagreements and t = (M − x)/x.
When M is at least 95% of x, compare the conditional miss probability
with a binomial upper tail at a cut-off that depends on t. Cap the
cut-off at its value for t = 0.05. The resulting tail estimate lies
below a single quadratic in t. Its linear term will average to zero,
retaining the benefit of runs with more disagreements than expected.

## Key results

* `BellLaw.sign_gap` supplies the cut-off from the signed bias.
* `BellLaw.sign_envelope` bounds the exponential times the rational
  tail factor by the quadratic.

## Hypotheses

The expected count x is positive, the relative deviation is at least
−0.05 and the bias d satisfies d² x ≥ 3.325² and d ≥ 0. These algebraic
estimates do not assume a normal approximation.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Set Real
noncomputable section

/-- Centred threshold used to bound the chance of a missed signal. -/
def missCut (t : ℝ) : ℝ := 1.6618 + 1.6625 * min 0.05 t

/-- Range in which the sharp binomial bound applies. -/
theorem missCut_mem {t : ℝ} (ht : -0.05 ≤ t) : missCut t ∈ Icc 1.57 1.76 := by
  unfold missCut
  have hl : -0.05 ≤ min 0.05 t := le_min (by norm_num) ht
  constructor <;> linarith only [hl, min_le_left (0.05 : ℝ) t]

/-- The chosen cut-off plus the test threshold fits within the bias
measured on the actual number of disagreements. -/
theorem sign_gap {x d : ℝ} {m : ℕ} (hx : 0 < x) (hd : 0 ≤ d)
    (hy : 3.325 ^ 2 ≤ d ^ 2 * x) (hm : 0.95 * x ≤ m) :
    1.662 + missCut ((m - x) / x) ≤ d * √m := by
  let s := min 0.05 ((m - x) / x)
  have hl : -0.05 ≤ s := le_min (by norm_num) ((le_div_iff₀ hx).mpr (by linarith only [hm]))
  have hu : s ≤ 0.05 := min_le_left _ _
  have hs : x * (1 + s) ≤ m := by
    have h := (le_div_iff₀ hx).mp (show s ≤ (m - x) / x from min_le_right _ _)
    linarith only [h]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  calc
    (1.662 + (1.6618 + 1.6625 * s)) ^ 2 ≤ (3.325 : ℝ) ^ 2 * (1 + s) := by
      linarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    _ ≤ d ^ 2 * x * (1 + s) :=
      mul_le_mul_of_nonneg_right hy (by linarith only [hl])
    _ ≤ d ^ 2 * m := by rw [mul_assoc]; gcongr

private lemma exp_centre : 1 ≤ exp (1.6618 ^ 2 / 2) * 0.2514 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (by norm_num) 9) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

-- A first-order lower bound on the positive exponential becomes a
-- rational upper bound on the negative exponential.
private theorem envelope_exp {s : ℝ} (hl : -0.05 ≤ s) :
    exp (-(1.6618 + 1.6625 * s) ^ 2 / 2) ≤ 0.2514 / (1 + 1.6618 * 1.6625 * s) := by
  have hd : 0 < 1 + 1.6618 * 1.6625 * s := by linarith only [hl]
  rw [neg_div, exp_neg, ← one_div, div_le_div_iff₀ (by positivity) hd, one_mul]
  calc
    _ ≤ (exp (1.6618 ^ 2 / 2) * 0.2514) * (1 + 1.6618 * 1.6625 * s) :=
      le_mul_of_one_le_left hd.le exp_centre
    _ ≤ (exp (1.6618 ^ 2 / 2) * 0.2514) * exp (1.6618 * 1.6625 * s) := by
      rw [add_comm 1]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact exp_le_exp.mpr (by linarith only [sq_nonneg s])

private theorem envelope_poly {s : ℝ} (hl : -0.05 ≤ s) :
    let a := 1.6618 + 1.6625 * s
    0.2514 * 0.406 * (a + 0.85) ≤
      (0.0498 - 0.17 * s + s ^ 2) * (1 + 1.6618 * 1.6625 * s) * (a * (a + 0.85) + 0.981) := by
  dsimp only
  have hs : 0 ≤ s + 0.05 := by linarith only [hl]
  linarith only [sq_nonneg (s + 0.004), sq_nonneg s, sq_nonneg (s ^ 2),
    mul_nonneg (sq_nonneg s) hs, mul_nonneg (sq_nonneg (s ^ 2)) hs]

private theorem centre_cap {s : ℝ} (hl : -0.05 ≤ s) :
    let a := 1.6618 + 1.6625 * s
    exp (-a ^ 2 / 2) * 0.406 * ((a + 0.85) / (a * (a + 0.85) + 0.981)) ≤
      0.0498 - 0.17 * s + s ^ 2 := by
  have ha : 0 < 1.6618 + 1.6625 * s := by linarith only [hl]
  have hd : 0 < 1 + 1.6618 * 1.6625 * s := by linarith only [hl]
  dsimp only
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (envelope_exp hl) (by norm_num : (0 : ℝ) ≤ 0.406))
    (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_iff₀ (by positivity), ← mul_assoc]
  exact envelope_poly hl

/-- The conditional binomial tail estimate at a given relative deviation
is bounded by a quadratic all the way to arbitrarily large counts. -/
theorem sign_envelope {t : ℝ} (ht : -0.05 ≤ t) :
    let a := missCut t
    exp (-a ^ 2 / 2) * 0.406 * ((a + 0.85) / (a * (a + 0.85) + 0.981)) ≤
      0.0498 - 0.17 * t + t ^ 2 := by
  rcases le_total t 0.05 with h|h
  · simpa only [missCut, min_eq_right h] using centre_cap ht
  · have he := envelope_exp (by norm_num : (-0.05 : ℝ) ≤ 0.05)
    simp only [missCut, min_eq_left h]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 0.406))
      (by positivity)).trans ?_
    linarith only [sq_nonneg (t - 0.085)]

end
end PhyslibColdAtoms.Scattering.BellLaw
