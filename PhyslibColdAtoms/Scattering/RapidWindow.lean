/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidOptimum
import PhyslibColdAtoms.Scattering.TunedBell
import PhyslibColdAtoms.Scattering.FlightInterval

/-!
# A fixed physical filter for earlier flights

## Overview

For any flight time between 1000 and 2000 a single full strip has the
same laboratory width and admits the same source box. The phase half-width
is t/320000. One common set of parameters covers the entire interval
by using the largest flight error at 1000 and the widest phase interval
at 2000.

## Key results

* `StripDesign.early_filter` identifies the fixed laboratory filter.
* `StripDesign.early_cost` tests rational bounds on the cost without
  evaluating any square root numerically.
* `StripDesign.wideEstimate` covers strips between 96% and 100% of full width.
* `StripDesign.windowEstimate` gives a common budget at full width.
* `StripDesign.earlyLaw` records the nine outcomes at the four settings.

## Hypotheses

Time in [1000,2000], unit masses and sphere radius, ℏ = 1.
A single coherent strip, the common relative preparation within
10⁻⁹ in L² of the correlated shell and any distribution of half total
momentum supported in the box for the chosen width. Square pulses scan two
phases on each arm with fixed calibration per arm, full ladders, no
further interaction or emission, and independent 85% detection.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

/-- One strip filling the detuning interval at the indicated earlier time. -/
def earlyAt (t : ℝ) (ht : t ∈ Icc 1000 2000) : StripDesign where
  time := t
  width := t / 320000
  radius := 0
  positive := by linarith only [ht.1]
  narrow := by linarith only [ht.2]
  fits := by simp

variable {t : ℝ} (ht : t ∈ Icc 1000 2000)

/-- The first-input volume is 5 × 10⁻⁹ throughout the time interval. -/
lemma early_share : (earlyAt t ht).share = 1 := by
  rw [share_eq_iff]
  simp [earlyAt]
  ring

/-- Both local selections preserve their physical dimensions as the
flight time changes. The admissible half total momenta also agree. -/
theorem early_filter :
    (earlyAt t ht).selection = short.selection ∧
    ∀ s : Space3, (earlyAt t ht).Allowed s ↔ short.Allowed s :=
  ⟨full_selection _ (early_share ht), fun _ => full_allowed _ (early_share ht)⟩

/-- To check a rational cost x, bound the cross term of the two root
errors by squaring a nonnegative difference. A smaller positive time
can be used to establish the same bound at every later time in range. -/
theorem early_cost {a x : ℝ} (hp : 0 < a) (ha : a ≤ t)
    (hs : 0 ≤ x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10)
    (hc : 4 * (33280000000000 / a ^ 7) * (2 / 10 ^ 10) ≤
      (x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10) ^ 2) :
    (earlyAt t ht).rapid.cost ≤ x := by
  let b := 33280000000000 / a ^ 7
  let c := (2 : ℝ) / 10 ^ 10
  have hb : 0 ≤ b := by unfold b; positivity
  have hd : 0 ≤ c := by unfold c; positivity
  have hu : 2 * √b * √c ≤ x - b - c := by
    apply le_of_sq_le_sq _ hs
    rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hd]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hc
  rw [rapid_at_full _ (early_share ht) ht.1]
  refine le_trans (b := (√b + √c) ^ 2) ?_ ?_
  · change (√(33280000000000 / t ^ 7) + √c) ^ 2 ≤ _
    unfold b
    gcongr
  · rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt hd]
    linarith only [hu]

private lemma window_cost : (earlyAt t ht).rapid.cost ≤ 0.00000003864 :=
  early_cost ht (by norm_num) ht.1 (by norm_num) (by norm_num)

/-- For a strip covering at least 96% of the detuning interval, the
local allowance increases by a factor of at most 25/24 compared with
the full strip at the same time. -/
theorem wide_cost (D : StripDesign) (h : D.time ∈ Icc 1000 2000) (hu : 0.96 ≤ D.share) :
    D.rapid.cost ≤ 0.00000004025 := by
  have he : D.rapid.cost * D.share = (earlyAt D.time h).rapid.cost := by
    have hs := D.share_pos
    rw [rapid_at_full _ (early_share h) h.1]
    simp only [rapid, flightRoot, inputRoot, radialFactor, ite_eq_left h.1]
    change (_ + _) ^ 2 * D.share = (√(33280000000000 / D.time ^ 7) + √(2 / 10 ^ 10)) ^ 2
    have ht := D.time_pos
    conv_lhs => rhs; rw [← Real.sq_sqrt hs.le]
    rw [← mul_pow, add_mul, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← div_div, ← div_div,
      div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  have hc := window_cost h
  rw [← he] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hu D.rapid.nonneg]

/-- Common coefficients for the whole range of nearly full strips.
The same four error parameters and the same product multiplier work
at every time from 1000 to 2000. -/
def wideEstimate (D : StripDesign) (h : D.time ∈ Icc 1000 2000)
    (hu : 0.96 ≤ D.share) : Tuned D D.rapid where
  T := 1.91169
  δ := 0.0000083
  ρ := 0.00631
  z := 0.07451
  v := 0.07451 / (16 * 0.01259)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨7000, by norm_num, ?_⟩
    linarith only [D.wide_cost h hu]
  mismatch := by
    refine ⟨12, by norm_num, ?_⟩
    have hw : D.width ≤ 0.00625 := by linarith only [D.width_le, h.2]
    linarith only [D.wide_cost h hu, hw, pow_le_pow_left₀ D.positive.le hw 2]
  solo := by
    refine ⟨400, by norm_num, ?_⟩
    linarith only [D.wide_cost h hu]
  scan := ⟨0.00204, by norm_num, by norm_num⟩

/-- The same estimate at full coverage. -/
def windowEstimate : Tuned (earlyAt t ht) (earlyAt t ht).rapid :=
  wideEstimate _ ht (by rw [early_share ht]; norm_num)

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)

/-- Observed law at the given time, written with the same fixed selection
for every time in the interval. -/
def earlyLaw : BellLaw :=
  short.selection.mixedBellLaw (sphereMeasurement t g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => short.overlap h) ((earlyAt t ht).full_weight hg).1

/-- The time-dependent phase half-width is only a different description
of the same laboratory window. -/
lemma earlyLaw_eq (hs' : ∀ᵐ s ∂ν, (earlyAt t ht).Allowed s) :
    earlyLaw ht ν p q hs hg = (earlyAt t ht).presetLaw ν p q hs' hg := by
  unfold earlyLaw presetLaw observedLaw
  simp only [(early_filter ht).1]
  rfl

end
end PhyslibColdAtoms.Scattering.StripDesign
