/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BinomialMass
import PhyslibColdAtoms.Scattering.BinomialMills
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite one-sided binomial evidence bounds

## Overview

An upper event starts at the first count whose deviation is at least
`a * √m / 2`. Rounding up adds less than one count. Combining the local
mass estimate with the discrete Mills bound at that count controls the
entire upper tail without evaluating a sum with thousands of terms.
Reflection gives the corresponding test for negative deviations.

## Key results

* `BellLaw.binMean_upper_scaled` combines a rational Mills factor with
  a bound on the displacement caused by rounding the count.
* `BellLaw.binMean_upper_central` gives an explicit bound as a function
  of the scaled cut-off between 1.66 and 1.7.
* `BellLaw.binMean_upper_five` gives the one-sided 5% bound at 1.662.
* `BellLaw.binMean_upper_margin` gives 4.9% at 1.675, leaving 0.1% for
  a separate low-count event.
* `BellLaw.binMean_upper_fine` covers cut-offs from 1.57 to 1.76 for
  samples of at least 11400 trials.

## Hypotheses

The count has a binomial law with at least 6400 independent trials.
The numerical bounds assume a success probability between 0.47 and 0.5.
The finer estimate requires at least 11400 trials and a probability between
0.48 and 0.5. The scale is half the square root of the trial count, an
upper bound on the standard deviation.
A statistic need only be bounded above by the specified indicator.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Real
noncomputable section

private theorem central_prefactor_sq {q x z c : ℝ} (hq : q ≤ 0.5) (hx₁ : x ≤ 1)
    (hx : x ≤ q + z) (hz : 0 ≤ z) (hc : 1 + 2 * z ≤ 2 * π * c^2 * (1 - 2 * z)) :
    4 * (1 - q)^2 * x ≤ 2 * π * c^2 * (1 - x) := by
  have hq₁ : 0 ≤ 1 - q := by linarith only [hq]
  have hl : (1 - 2 * z) * (1 - q) ≤ 1 - x := by
    linarith only [hx, mul_nonneg hz (sub_nonneg.mpr hq)]
  have hc₁ : 1 ≤ 2 * π * c^2 := by
    linarith only [hc, hz, mul_nonneg hz (show 0 ≤ π * c^2 by positivity)]
  calc
    _ ≤ 1 - x + 4 * z * (1 - q) := by
      linarith only [mul_nonneg (sq_nonneg (1 - 2 * q)) (sub_nonneg.mpr hx₁),
        mul_nonneg (sub_nonneg.mpr hx) hq₁]
    _ ≤ _ := by
      linarith only [mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hl),
        mul_le_mul_of_nonneg_right hc hq₁]

private theorem central_prefactor {n k : ℕ} {q x d z c : ℝ} (hn₀ : 0 < (n : ℝ))
    (hk : k < n) (he : (k : ℝ) = n * x) (hn : d^2 * n = (4 : ℝ))
    (hq : q ≤ 0.5) (hx : x ≤ q + z) (hz : 0 ≤ z) (hd : 0 < d) (hc : 0 ≤ c)
    (hC : 1 + 2 * z ≤ 2 * π * c^2 * (1 - 2 * z)) :
    d * (1 - q) * k ≤ √(2 * π * k * ((n : ℝ) - k) / n) * c := by
  have hl : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have hx₁ : x ≤ 1 := le_of_mul_le_mul_left (by rw [← he, mul_one]; exact_mod_cast hk.le) hn₀
  have hq₁ : 0 ≤ 1 - q := by linarith only [hq]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]
  have hdk : d^2 * k = 4 * x := by rw [he, ← mul_assoc, hn]
  calc
    _ = 4 * (1 - q)^2 * x * k := by linear_combination (1 - q)^2 * k * hdk
    _ ≤ _ := mul_le_mul_of_nonneg_right (central_prefactor_sq hq hx₁ hx hz hC)
      (Nat.cast_nonneg k)
    _ = _ := by rw [he]; field_simp

private theorem central_ratio {a y A b t : ℝ} (ha : 1 ≤ a) (hy : a ≤ y)
    (hb : 0 < b) (ht : t ∈ Set.Ioc 0 1) (hA : t ≤ A) :
    millsRatio y A b ≤ millsRatio a t b := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hy₀ := ha₀.trans_le hy
  have hA₀ := ht.1.trans_le hA
  have ht₀ := ht.1
  have h₁ : t ≤ (y + b) * (a + b) :=
    ht.2.trans (one_le_mul_of_one_le_of_one_le (by linarith only [ha, hy, hb])
      (by linarith only [ha, hb]))
  unfold millsRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h₁),
    mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ a + b by positivity)]

/-- A finite upper tail estimate with adjustable constants. The maximum
step size `d` bounds `2 / √m` and `z` bounds the rise of the success
fraction above `q` at the first admissible count. The shift `b` controls
the Mills bound. The constants `t` and `c` bound its denominator term
and the local Gaussian prefactor, respectively. -/
theorem binMean_upper_scaled {m : ℕ} {q a b d z t c : ℝ}
    (hd : d ∈ Set.Ioc 0 0.025) (hm : 4 ≤ d^2 * m)
    (hq : q ∈ Set.Ioc 0 0.5) (ha : 1 ≤ a) (hb : millsCondition a b)
    (hz : d * (a + d) ≤ 4 * z) (ht : t ∈ Set.Ioc 0 1)
    (hl : t ≤ 4 * q * (1 - q - z)) (hc : 0 ≤ c)
    (hC : 1 + 2 * z ≤ 2 * π * c^2 * (1 - 2 * z)) {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if a * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ exp (-a^2 / 2) * c * millsRatio a t b := by
  have hm₀ : 0 < (m : ℝ) := pos_of_mul_pos_right (by linarith only [hm]) (sq_nonneg d)
  have hs₀ : 0 < √(m : ℝ) := by positivity
  have hd₀ := hd.1
  let u := 2 / √(m : ℝ)
  have hu : u ≤ d := by
    rw [show u = 2 / √(m : ℝ) by rfl, div_le_iff₀ hs₀]
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, sq_sqrt hm₀.le]
    linarith only [hm]
  have hu₀ : 0 < u := by unfold u; positivity
  have he : u^2 * m = (4 : ℝ) := by
    unfold u
    rw [div_pow, sq_sqrt hm₀.le]
    field_simp
    norm_num
  let w := m * q + a * √(m : ℝ) / 2
  let r := ⌈w⌉₊
  have ha₀ := hb.1
  have hq₀ := hq.1
  have hb₀ : 0 < b := by linarith only [hb.2.1]
  have hw : 0 < w := by unfold w; positivity
  have hlo : w ≤ (r : ℝ) := Nat.le_ceil w
  have hhi : (r : ℝ) < w + 1 := Nat.ceil_lt_add_one hw.le
  have hr₀ : 0 < r := by exact_mod_cast hw.trans_le hlo
  unfold w at hlo hhi
  let y := u * (r - m * q)
  have hy : y ∈ Set.Icc a (a + d) := by
    unfold y u
    rw [div_mul_eq_mul_div]
    refine ⟨(le_div_iff₀ hs₀).mpr (by linarith only [hlo]), ?_⟩
    refine le_trans ?_ (add_le_add_right hu a)
    rw [div_le_iff₀ hs₀, add_mul, div_mul_cancel₀ _ hs₀.ne']
    linarith only [hhi]
  let x : ℝ := r / (m : ℝ)
  have hx : (r : ℝ) = m * x := by dsimp [x]; field_simp
  have hxy : x = q + u * y / 4 := by
    unfold y
    rw [hx]
    linear_combination (q - x) / 4 * he
  have hy₀ := ha₀.trans_le hy.1
  have hxl : q ≤ x := by rw [hxy]; exact le_add_of_nonneg_right (by positivity)
  have hxu : x ≤ q + z := by
    linarith only [hxy, hz, mul_le_mul hu hy.2 hy₀.le hd₀.le]
  have hz₀ : 0 ≤ z := by linarith only [hxl, hxu]
  have hr : r < m := by
    have hj := pos_of_mul_pos_right (ht.1.trans_le hl) (show 0 ≤ 4 * q by positivity)
    have hx₁ : x < 1 := by linarith only [hj, hxu]
    have hr' : (r : ℝ) < m := by rw [hx]; exact mul_lt_of_lt_one_right hm₀ hx₁
    exact_mod_cast hr'
  have hg (k : ℕ) (hk : k ≤ m) : g k ≤ if r ≤ k then 1 else 0 := by
    have hi : r ≤ k ↔ a * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) := by
      unfold r w
      rw [Nat.ceil_le]
      constructor <;> intro hh <;> linarith only [hh]
    simp only [hi]
    exact h k hk
  refine (binMean_upper_shifted hr.le ⟨hq₀.le, hq.2⟩ ⟨hu₀, hu.trans hd.2⟩
    he (hb.mono hy.1) hg).trans ?_
  let A := u^2 * q * (m - r : ℝ)
  have hA : t ≤ A := by
    have hj : A = 4 * q * (1 - x) := by
      unfold A
      rw [hx]
      linear_combination q * (1 - x) * he
    rw [hj]
    linarith only [hl, mul_nonneg hq₀.le (sub_nonneg.mpr hxu)]
  have hp := binMass_nonneg (q := q) ⟨hq₀.le, by linarith only [hq.2]⟩ m r
  have hmass : binMass m q r * (u * (1 - q) * r) ≤ exp (-a^2 / 2) * c := by
    have hfactor := central_prefactor hm₀ hr hx he hq.2 hxu hz₀ hu₀ hc hC
    refine (mul_le_mul_of_nonneg_left hfactor hp).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((binMass_gaussian hr₀ hr hq₀ hxl).trans ?_) hc
    have hs := pow_le_pow_left₀ ha₀.le hy.1 2
    change y^2 ≥ _ at hs
    change exp (-y^2 / 2) ≤ _
    exact exp_le_exp.mpr (by linarith only [hs])
  have hratio : 0 ≤ millsRatio y A b := by
    have hA₀ := ht.1.trans_le hA
    unfold millsRatio
    positivity
  exact mul_le_mul hmass (central_ratio ha hy.1 hb₀ ht hA) hratio (by positivity)

/-- A one-sided finite binomial bound for a range of central cut-offs.
Rounding the real threshold up to the next attainable count is included. -/
theorem binMean_upper_central {m : ℕ} {q a : ℝ} (hm : 6400 ≤ m)
    (hq : q ∈ Set.Icc 0.47 0.5) (ha : a ∈ Set.Icc 1.66 1.7) {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if a * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ exp (-a^2 / 2) * 0.4083 * millsRatio a 0.974 := by
  have hm₁ : (6400 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : millsCondition 1.66 0.83 := by norm_num [millsCondition]
  refine binMean_upper_scaled (d := 0.025) (z := 0.0108) (by norm_num [Set.mem_Ioc])
    (by linarith only [hm₁]) ⟨by linarith only [hq.1], hq.2⟩ (by linarith only [ha.1])
    (hb.mono ha.1) (by linarith only [ha.2]) (by norm_num [Set.mem_Ioc]) ?_
    (by norm_num) (by linarith only [pi_gt_d4]) h
  linarith only [mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2), hq.1]

/-- For a larger minimum sample size and success probabilities closer to
one half the rounded threshold admits a smaller prefactor. The shift
0.85 covers a wider range of cut-offs, down to 1.57. -/
theorem binMean_upper_fine {m : ℕ} {q a : ℝ} (hm : 11400 ≤ m)
    (hq : q ∈ Set.Icc 0.48 0.5) (ha : a ∈ Set.Icc 1.57 1.76) {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if a * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ exp (-a^2 / 2) * 0.406 * ((a + 0.85) / (a * (a + 0.85) + 0.981)) := by
  have hm₁ : (11400 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : millsCondition 1.57 0.85 := by norm_num [millsCondition]
  refine binMean_upper_scaled (d := 0.01875) (z := 0.00834) (t := 0.981)
    (by norm_num [Set.mem_Ioc]) (by linarith only [hm₁]) ⟨by linarith only [hq.1], hq.2⟩
    (by linarith only [ha.1]) (hb.mono ha.1) (by linarith only [ha.2])
    (by norm_num [Set.mem_Ioc]) ?_ (by norm_num) (by linarith only [pi_gt_d4]) h
  linarith only [mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2), hq.1]

/-- A rational certificate for a chosen cut-off and error target.
Any lower Taylor sum for the positive exponential suffices. -/
theorem binMean_upper_central_le {m : ℕ} {q a p : ℝ} (hm : 6400 ≤ m)
    (hq : q ∈ Set.Icc 0.47 0.5) (ha : a ∈ Set.Icc 1.66 1.7) (hp : 0 ≤ p)
    (t : ℕ) (ht : 0.4083 * millsRatio a 0.974 ≤
      (∑ i ∈ Finset.range t, (a^2 / 2)^i / i.factorial) * p)
    {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if a * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ p := by
  refine (binMean_upper_central hm hq ha h).trans ?_
  rw [neg_div, exp_neg, mul_assoc, inv_mul_le_iff₀ (exp_pos _)]
  exact ht.trans (mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg (by positivity) t) hp)

/-- A one-sided 5% guarantee for a deviation of 1.662 on the upper scale. -/
theorem binMean_upper_five {m : ℕ} {q : ℝ} (hm : 6400 ≤ m)
    (hq : q ∈ Set.Icc 0.47 0.5) {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if 1.662 * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ 0.05 := by
  refine binMean_upper_central_le (a := 1.662) hm hq
    (by norm_num [Set.mem_Icc]) (by norm_num) 8 ?_ h
  norm_num [millsRatio, Finset.sum_range_succ, Nat.factorial]

/-- A one-sided 4.9% guarantee, leaving a margin of 0.1 percentage points
for a separate exceptional event. -/
theorem binMean_upper_margin {m : ℕ} {q : ℝ} (hm : 6400 ≤ m)
    (hq : q ∈ Set.Icc 0.47 0.5) {g : ℕ → ℝ}
    (h : ∀ k, k ≤ m → g k ≤ if 1.675 * √(m : ℝ) ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ 0.049 := by
  refine binMean_upper_central_le (a := 1.675) hm hq
    (by norm_num [Set.mem_Icc]) (by norm_num) 8 ?_ h
  norm_num [millsRatio, Finset.sum_range_succ, Nat.factorial]

end
end PhyslibColdAtoms.Scattering.BellLaw
