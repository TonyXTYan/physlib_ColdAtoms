/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial

/-!
# A finite Mills bound for the binomial upper tail

## Overview

The ratio of a tail probability to its first point mass can be bounded
by a rational function. At a count `k`, write `d = 2 / √n`,
`y = d * (k - n*q)` and `A = d² * q * (n - k)`. Multiply the point mass
by `d * (1 - q) * k * millsRatio y A b`. The resulting quantity drops by
at least the point mass at each step. The upper tail bound follows by
telescoping over the finite support.

## Key results

* `BellLaw.binMean_upper_shifted` permits any shift satisfying
  `BellLaw.millsCondition` at the first count.
* `BellLaw.binMean_upper_ratio` bounds any statistic dominated by an
  upper tail indicator in terms of one point mass.

## Hypotheses

The success probability is at most one half, the step size is positive
and at most 0.025, and the first scaled deviation is positive. The
shift 0.83 works from 1.66 onwards. The shift 0.85 also covers 1.57.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Finset
noncomputable section

/-- Rational factor for the discrete upper tail. The default shift 0.83
makes the one-step inequality valid down to a scaled deviation of 1.66. -/
def millsRatio (y A : ℝ) (b : ℝ := 0.83) : ℝ := (y + b) / (y * (y + b) + A)

/-- A sufficient condition on the shift at the start of the upper tail.
The step size is at most 0.025 and the success probability at most 0.5. -/
def millsCondition (y b : ℝ) : Prop :=
  0 < y ∧ 0.025 ≤ b ∧ 2 ≤ (b - 0.025) * y + b^2 - 0.0125 * b - 0.025^2

/-- A shift valid at one count remains valid at all larger counts. -/
theorem millsCondition.mono {y z b : ℝ} (h : millsCondition y b) (hy : y ≤ z) :
    millsCondition z b := by
  refine ⟨h.1.trans_le hy, h.2.1, h.2.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h.2.1)]

private theorem mills_residual {q d y b : ℝ} (hq : q ∈ Set.Icc 0 0.5)
    (hd : d ∈ Set.Ioc 0 0.025) (hy : millsCondition y b) :
    0 ≤ (b - (1 - q) * d) * y + b^2 - q * d * b - (1 - q) * d^2 -
      8 * q * (1 - q) := by
  have hu : 1 - q ≤ 1 := sub_le_self _ hq.1
  have ht : (1 - q) * d ≤ 0.025 := by
    simpa using mul_le_mul hu hd.2 hd.1.le zero_le_one
  have hm := mul_le_mul_of_nonneg_right ht hy.1.le
  have hb : (1 - q) * d^2 ≤ 1 * 0.025^2 :=
    mul_le_mul hu (pow_le_pow_left₀ hd.1.le hd.2 2) (sq_nonneg _) zero_le_one
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul hq.2 hd.2 hd.1.le (by norm_num))
    (show 0 ≤ b by linarith only [hy.2.1])
  linarith only [hy.2.2, hm, hb, ha, sq_nonneg (2 * q - 1)]

private theorem mills_step {q d y A b : ℝ} (hq : q ∈ Set.Icc 0 0.5)
    (hd : d ∈ Set.Ioc 0 0.025) (hy : millsCondition y b) (hA : 0 ≤ A)
    (he : A = 4 * q * (1 - q) - q * d * y) :
    1 + A / d * millsRatio (y + d) (A - q * d^2) b ≤ (y + A / d) * millsRatio y A b := by
  have hy₀ := hy.1
  have hb₀ : 0 < b := by linarith only [hy.2.1]
  have hd₀ := hd.1
  have hq₁ : 0 < 1 - q := by linarith only [hq.2]
  let D := y * (y + b) + A
  let E := (y + d) * (y + d + b) + (A - q * d^2)
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by
    rw [show E = D + d * (2 * y + b) + (1 - q) * d^2 by unfold D E; ring]
    positivity
  have hr := mills_residual hq hd hy
  apply sub_nonneg.mp
  calc
    0 ≤ A * ((b - (1 - q) * d) * y + b^2 - q * d * b - (1 - q) * d^2 -
          8 * q * (1 - q)) / (D * E) := div_nonneg (mul_nonneg hA hr) (by positivity)
    _ = _ := by
      change _ = (y + A / d) * ((y + b) / D) - (1 + A / d * ((y + d + b) / E))
      field_simp
      unfold D E
      rw [he]
      ring

private theorem adjacent_mass {n k : ℕ} (hk : k ≤ n) (q : ℝ) :
    binMass n q (k + 1) * ((1 - q) * (↑k + 1)) = binMass n q k * (q * (↑n - ↑k)) := by
  rcases hk.eq_or_lt with rfl | h
  · simp [binMass]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk] at hc
  rw [binMass, binMass, pow_succ]
  have hp : (1 - q)^(n - k) = (1 - q)^(n - (k + 1)) * (1 - q) := by
    rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
  rw [hp]
  linear_combination q^k * q * (1 - q)^(n - (k + 1)) * (1 - q) * hc

private def millsPotential (n : ℕ) (q d b : ℝ) (k : ℕ) : ℝ :=
  binMass n q k * (d * (1 - q) * k) *
    millsRatio (d * (k - n * q)) (d^2 * q * (n - k : ℝ)) b

private theorem millsPotential_step {n k : ℕ} {q d b : ℝ} (hk : k ≤ n)
    (hq : q ∈ Set.Icc 0 0.5) (hd : d ∈ Set.Ioc 0 0.025)
    (hn : d^2 * n = (4 : ℝ)) (hy : millsCondition (d * (k - n * q)) b) :
    binMass n q k ≤ millsPotential n q d b k - millsPotential n q d b (k + 1) := by
  let y := d * (k - n * q)
  let A := d^2 * q * (n - k : ℝ)
  have hd₀ := hd.1
  have hp := binMass_nonneg (q := q) ⟨hq.1, by linarith only [hq.2]⟩ n k
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (sq_nonneg _) hq.1)
    (sub_nonneg.mpr (by exact_mod_cast hk))
  have he : A = 4 * q * (1 - q) - q * d * y := by
    unfold A y
    rw [← hn]
    ring
  have hj : A / d = d * (q * (↑n - ↑k)) := by unfold A; field_simp
  have hnext : millsPotential n q d b (k + 1) =
      binMass n q k * (A / d) * millsRatio (y + d) (A - q * d^2) b := by
    unfold millsPotential
    push_cast
    rw [show d * ((↑k + 1) - ↑n * q) = y + d by unfold y; ring,
      show d^2 * q * (↑n - (↑k + 1)) = A - q * d^2 by unfold A; ring, hj]
    have hc := adjacent_mass hk q
    linear_combination d * millsRatio (y + d) (A - q * d^2) b * hc
  have hcur : millsPotential n q d b k =
      binMass n q k * (y + A / d) * millsRatio y A b := by
    rw [hj, show y + d * (q * (↑n - ↑k)) = d * (1 - q) * k by unfold y; ring]
    rfl
  rw [hcur, hnext]
  have hm := mul_le_mul_of_nonneg_left (mills_step hq hd hy hA he) hp
  linarith only [hm]

/-- The binomial upper tail from `r` onwards, controlled by its first
mass times an explicit rational factor. Setting `d = 2 / √n` gives the
required scaling identity as soon as `n` is positive. -/
theorem binMean_upper_shifted {n r : ℕ} {q d b : ℝ} (hr : r ≤ n)
    (hq : q ∈ Set.Icc 0 0.5) (hd : d ∈ Set.Ioc 0 0.025)
    (hn : d^2 * n = (4 : ℝ)) (hy : millsCondition (d * (r - n * q)) b)
    {g : ℕ → ℝ} (h : ∀ k, k ≤ n → g k ≤ if r ≤ k then 1 else 0) :
    binMean n q g ≤ binMass n q r * (d * (1 - q) * r) *
      millsRatio (d * (r - n * q)) (d^2 * q * (n - r : ℝ)) b := by
  let P := fun k => millsPotential n q d b (max r k)
  have hstep (k : ℕ) (hk : k ∈ range (n + 1)) :
      binMass n q k * g k ≤ P k - P (k + 1) := by
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hg := h k hkn
    have hp := binMass_nonneg (q := q) ⟨hq.1, by linarith only [hq.2]⟩ n k
    by_cases h₀ : r ≤ k
    · rw [ite_eq_left h₀] at hg
      have h₁ : r ≤ k + 1 := Nat.le_succ_of_le h₀
      have hy' : millsCondition (d * (k - n * q)) b :=
        hy.mono (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast h₀) _) hd.1.le)
      dsimp only [P]
      rw [max_eq_right h₀, max_eq_right h₁]
      exact (mul_le_of_le_one_right hp hg).trans (millsPotential_step hkn hq hd hn hy')
    · rw [ite_eq_right h₀] at hg
      have h₁ := lt_of_not_ge h₀
      dsimp only [P]
      rw [max_eq_left h₁.le, max_eq_left (Nat.succ_le_of_lt h₁), sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos hp hg
  have hend : P (n + 1) = 0 := by
    dsimp only [P]
    rw [max_eq_right (Nat.le_succ_of_le hr)]
    simp [millsPotential, binMass]
  unfold binMean
  refine (sum_le_sum hstep).trans_eq ?_
  rw [sum_range_sub' P, hend, sub_zero]
  dsimp only [P]
  rw [max_eq_left (Nat.zero_le r)]
  rfl

/-- At scaled deviations of at least 1.66 the default shift suffices. -/
theorem binMean_upper_ratio {n r : ℕ} {q d : ℝ} (hr : r ≤ n)
    (hq : q ∈ Set.Icc 0 0.5) (hd : d ∈ Set.Ioc 0 0.025)
    (hn : d^2 * n = (4 : ℝ)) (hy : 1.66 ≤ d * (r - n * q))
    {g : ℕ → ℝ} (h : ∀ k, k ≤ n → g k ≤ if r ≤ k then 1 else 0) :
    binMean n q g ≤ binMass n q r * (d * (1 - q) * r) *
      millsRatio (d * (r - n * q)) (d^2 * q * (n - r : ℝ)) := by
  have hc : millsCondition 1.66 0.83 := by norm_num [millsCondition]
  exact binMean_upper_shifted hr hq hd hn (hc.mono hy) h

end
end PhyslibColdAtoms.Scattering.BellLaw
