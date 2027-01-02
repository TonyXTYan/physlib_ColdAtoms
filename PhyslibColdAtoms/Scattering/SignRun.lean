/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidRun
import PhyslibColdAtoms.Scattering.SignDesign

/-!
# Minimum certified run for the Bragg sign test

## Overview

Use one strip at time 1137.88 with phase half-width 0.003555875.
The sign test needs 333,885,285,084 incident pairs under the stated
inequalities. This saves 390,926,459,346 pairs compared with the
product rule at the same geometry. Choosing time 1166.16 instead
raises the guaranteed CHSH excess slightly.

A smaller integer satisfying the separation condition would put the
product-test threshold below its known minimum. This comparison
uses only the second sign-budget inequality. The exhibited design
also meets the first one.

## Key results

* `StripDesign.sign_minimum` proves minimality across four analytic
  estimates, including the two tuned flight allowances.
* `StripDesign.sign_single` rules out multiple strips throughout the
  lower range of sufficient counts.
* `StripDesign.Tuned.multi_sign_count` gives a stronger lower bound
  for a tuned estimate with three or more strips.
* `StripDesign.sign_trial` attains the count at time 1137.88.
* `StripDesign.sign_signal` gives 333,887,758,169 pairs at time 1166.16.

## Hypotheses

The comparison covers positive times and centred symmetric strips of
phase half-width h in (0,0.3], with outer turn M obeying 2πM + h ≤ t/320000.
It concerns these sufficient inequalities alone. Use the correlated
shell input with at most 10⁻⁹ L² error, distinguishable unit masses,
unit sphere, ℏ = 1, and the stated momentum box. Fix one coherent
filter and one calibration per arm. The square pulses drive the full
ladders without further interaction or emission. Each detector is
independently 85% efficient. Keep every incident pair. Prespecify n
and the sign rule, with independent identically distributed trials,
independent fair settings and a local hidden-variable null.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

/-- The earlier single strip meets both sign conditions at this count. -/
theorem sign_count :
    SignBudget 333885285084 rapidTrialEstimate.fraction rapidTrialEstimate.z
      rapidTrialEstimate.v := by
  norm_num [SignBudget, Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]

-- The ratio 707.56/1536 maps the previous lower bound strictly above
-- 333885285083. Retain exact integer endpoints throughout.
private lemma product_comparison {n m : ℕ} (hm : 1536 * (n : ℝ) ≤ 707.56 * m)
    {f z v : ℝ} (hv : 0 < v) (h : SignBudget n f z v) :
    1536 * v ≤ (m : ℝ) * f * z ^ 2 := by
  have hpos : 0 < (n : ℝ) * (f * z ^ 2) := by
    rw [← mul_assoc]
    exact lt_of_lt_of_le (by positivity) h.2
  have hf := pos_of_mul_pos_right hpos (Nat.cast_nonneg n)
  linarith only [h.2, mul_le_mul_of_nonneg_right hm hf.le, hv]

private lemma compare_designs {n m : ℕ} {D : StripDesign}
    (h : D.MeetsSignBudget n) (hle : 1536 * (n : ℝ) ≤ 707.56 * m) :
    ((D.Eligible ∧ 1536 ≤ (m : ℝ) * D.rate) ∨
      (D.Ready ∧ 1536 ≤ (m : ℝ) * D.shortRate) ∨
      (∃ E : Tuned D, 1536 * E.v ≤ (m : ℝ) * E.fraction * E.z ^ 2)) ∨
      (∃ E : Tuned D D.rapid, 1536 * E.v ≤ (m : ℝ) * E.fraction * E.z ^ 2) := by
  rcases h with ⟨he, h⟩ | ⟨hr, h⟩ | ⟨E, h⟩ | ⟨E, h⟩
  · refine Or.inl (Or.inl ⟨he, ?_⟩)
    have hv := moment_pos D.positive.le
    rw [rate, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hv, ← mul_assoc]
    exact product_comparison hle hv h
  · refine Or.inl (Or.inr (Or.inl ⟨hr, ?_⟩))
    rw [shortRate, ← mul_div_assoc, le_div_iff₀ (by norm_num), ← mul_assoc]
    exact product_comparison hle (by norm_num) h
  · exact Or.inl (Or.inr (Or.inr ⟨E, product_comparison hle
      (by linarith only [E.moment_le]) h⟩))
  · exact Or.inr ⟨E, product_comparison hle (by linarith only [E.moment_le]) h⟩

/-- The least integer meeting the sign-test inequalities for any
eligible geometry with any of the four estimates. This is a minimum
of sufficient counts. Physical necessity is outside this comparison. -/
theorem sign_minimum :
    IsLeast {n : ℕ | ∃ D : StripDesign, D.MeetsSignBudget n} 333885285084 := by
  refine ⟨⟨rapidTrialPlan, Or.inr (Or.inr (Or.inr ⟨rapidTrialEstimate, sign_count⟩))⟩, ?_⟩
  rintro n ⟨D, h⟩
  by_contra! hn
  have hle : n ≤ 333885285083 := by omega
  have hn' : (n : ℝ) ≤ 333885285083 := by exact_mod_cast hle
  apply (by decide : ¬ 724811744430 ≤ (724811744429 : ℕ))
  exact rapid_minimum.2 ⟨D, compare_designs h (by push_cast; linarith only [hn'])⟩

/-- Any geometry clearing the sign conditions at this count or below,
including every optimal one, has just the central strip. -/
theorem sign_single {D : StripDesign} {n : ℕ} (h : D.MeetsSignBudget n)
    (hn : n ≤ 360372980986) : D.radius = 0 := by
  have hn' : (n : ℝ) ≤ 360372980986 := by exact_mod_cast hn
  rcases compare_designs h (m := 782312311035) (by push_cast; linarith only [hn']) with
    h | ⟨E, h⟩
  · have := tuned_minimum.2 ⟨D, h⟩
    omega
  · by_contra hr
    have := E.multi_count hr h
    omega

/-- With any tuned allowance and three or more strips the count
inequalities require more than 2.20 trillion incident pairs. -/
theorem Tuned.multi_sign_count {D : StripDesign} {J : D.Allowance} (E : Tuned D J)
    (hr : D.radius ≠ 0) {n : ℕ} (h : SignBudget n E.fraction E.z E.v) :
    2206518489583 < n := by
  by_contra! hn
  have hn' : (n : ℝ) ≤ 2206518489583 := by exact_mod_cast hn
  have := E.multi_count hr (n := 4790000000000)
    (product_comparison (by push_cast; linarith only [hn']) (by linarith only [E.moment_le]) h)
  omega

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
include hl

private lemma sign_early {t : ℝ} {ht : t ∈ Icc 1000 2000}
    (E : Tuned (earlyAt t ht) (earlyAt t ht).rapid)
    {f e : ℝ} {n : ℕ} (hf : f ≤ E.fraction) (he : e < E.fraction * E.z)
    (hn : SignBudget n E.fraction E.z E.v) :
    let Q := earlyLaw ht ν p q hs hg
    f ≤ short.jointFraction ν (sphereMeasurement t g) ∧
    2 + e < Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  have hs' : ∀ᵐ s ∂ν, (earlyAt t ht).Allowed s :=
    hs.mono fun _ h => ((early_filter ht).2 _).mpr h
  obtain ⟨hj, hc, htest⟩ := E.sign_run ν p q hs' hg L hl hn
  rw [jointFraction, (early_filter ht).1] at hj
  rw [earlyLaw_eq ht ν p q hs hg hs']
  exact ⟨hf.trans hj, (add_lt_add_right he 2).trans_le hc, htest⟩

/-- One strip attains the minimum certified count while retaining
the same joint admission and all-pair excess as the product test. -/
theorem sign_trial :
    let Q := earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg
    0.000000140373411654389 ≤ short.jointFraction ν (sphereMeasurement 1137.88 g) ∧
    2 + 0.00000001048660250826 < Q.chsh ∧
    L.ControlsErrors Q (signReject 333885285084) := by
  refine sign_early ν p q hs hg L hl rapidTrialEstimate ?_ ?_ sign_count
  · norm_num [Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]
  · norm_num [Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]

/-- The design tuned for the higher excess floor uses the same
physical width and decision rule at a slightly later time. -/
theorem sign_signal :
    let Q := earlyLaw (t := 1166.16) (by norm_num) ν p q hs hg
    0.000000140375352201986 ≤ short.jointFraction ν (sphereMeasurement 1166.16 g) ∧
    2 + 0.00000001048664301192 < Q.chsh ∧
    L.ControlsErrors Q (signReject 333887758169) := by
  refine sign_early ν p q hs hg L hl rapidSignalEstimate ?_ rapid_signal_bounds.1 ?_
  · norm_num [Tuned.fraction, rapidSignalEstimate, rapidSignalPlan, earlyAt, share]
  · norm_num [SignBudget, Tuned.fraction, rapidSignalEstimate, rapidSignalPlan, earlyAt, share]

end
end PhyslibColdAtoms.Scattering.StripDesign
