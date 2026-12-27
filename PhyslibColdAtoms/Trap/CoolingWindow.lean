/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.MovingRates

/-!
# Fourth-order errors in the fastest six-beam setting

## Overview

Put ħ = k = Γ = 1, use per-beam saturation 1/3 and detuning −1/2.
At rest the scattering rate is 1/4, recoil heating is 1/6 and the
linear damping coefficient is 1/12. The change in scattering rate is
quadratic in the velocity u to leading order, as is the change in
heating. Keeping this correction leaves an error of order u⁴ with
explicit constants throughout the interval `u² ≤ 1/24`.

## Key results

* `rate_correction` bounds the relative increase in scattering above
  the rate at rest by `2u²/3`, with remainder at most `3u⁴`.
* `heating_correction` gives `u²` and `5u⁴` for the random heating.
* `friction_correction` bounds the error of linear friction by
  `5u²/3` times the exact force magnitude and gives a correction
  reducing that factor to `14u⁴`.

## Hypotheses

Use the stationary six-beam line shape with shared saturation, axial
motion and zero magnetic field. The heating calculation assumes
isotropic emission. These results give the instantaneous response at
a given velocity. They do not assume a thermal velocity distribution.
-/

namespace PhyslibColdAtoms.Doppler

noncomputable section

-- Mean of the two axial denominators, divided by its value at rest.
private def centre (u : ℝ) := (2 + shared (1 / 3) u 0 + 4 * u ^ 2) / 4

private theorem centre_bounds {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    u ^ 2 / 3 - 20 / 3 * u ^ 4 ≤ 1 - centre u ∧
    1 - centre u ≤ u ^ 2 / 3 - 10 / 3 * u ^ 4 := by
  have aux (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 8) :
      c / 2 ≤ c / (1 + c * u ^ 2) ∧ c / (1 + c * u ^ 2) ≤ c := by
    have h : c * u ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg u)]
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [mul_nonneg hc (sq_nonneg u)]
  have he : centre u - 1 + u ^ 2 / 3 =
      2 / 3 * u ^ 4 * (8 / (1 + 8 * u ^ 2) + 2 / (1 + 2 * u ^ 2)) := by
    simp only [centre, shared, part, sub_zero, add_zero]
    field_simp
    ring
  have h₁ := aux 8 (by norm_num) le_rfl
  have h₂ := aux 2 (by norm_num) (by norm_num)
  constructor
  · linarith [mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2)
      (by positivity : 0 ≤ 2 / 3 * u ^ 4)]
  · linarith [mul_le_mul_of_nonneg_left (add_le_add h₁.1 h₂.1)
      (by positivity : 0 ≤ 2 / 3 * u ^ 4)]

private theorem product_bounds {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    let P := centre u ^ 2 - u ^ 2
    0 < P ∧ 0 ≤ 1 - P ∧ 0 ≤ 5 / 3 * u ^ 2 - (1 - P) ∧
      5 / 3 * u ^ 2 - (1 - P) ≤ 14 * u ^ 4 := by
  intro P
  have h := centre_bounds hu
  have h0 : 0 ≤ 1 - centre u := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  have h1 : 1 - centre u ≤ u ^ 2 / 3 := by linarith [sq_nonneg (u ^ 2)]
  have h2 := pow_le_pow_left₀ h0 h1 2
  unfold P
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [sq_nonneg (1 - centre u)]
  · nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  · linarith [sq_nonneg (1 - centre u)]
  · linarith [sq_nonneg (u ^ 2)]

private theorem product_eq (u : ℝ) :
    pair (-1 / 2) u (shared (1 / 3) u 0) = 16 * (centre u ^ 2 - u ^ 2) := by
  rw [pair_eq, centre]
  ring

private theorem axial_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    let r := 24 * axialMean 1 (-1 / 2) (1 / 3) u
    0 ≤ 4 / 3 * u ^ 2 - (r - 1) ∧ 4 / 3 * u ^ 2 - (r - 1) ≤ 7 * u ^ 4 := by
  intro r
  let P := centre u ^ 2 - u ^ 2
  obtain ⟨hp, hmax, hmin, _⟩ := product_bounds hu
  have hr : P * r = centre u := by
    unfold r
    rw [axialMean_eq (by norm_num) (by norm_num)]
    simp only [div_one, product_eq]
    unfold P
    field_simp
    unfold centre
    ring
  have he : P * (r - 1) = u ^ 2 + (1 - centre u) - (1 - centre u) ^ 2 := by
    rw [mul_sub, hr]
    unfold P
    ring
  have h := centre_bounds hu
  have h0 : 0 ≤ 1 - centre u := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  have h1 : 1 - centre u ≤ u ^ 2 / 3 := by linarith [sq_nonneg (u ^ 2)]
  have h2 := pow_le_pow_left₀ h0 h1 2
  have hx : 0 ≤ u ^ 2 - 1 / 3 * u ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  change 0 ≤ 1 - P at hmax
  change 0 ≤ 5 / 3 * u ^ 2 - (1 - P) at hmin
  have hr1 : 0 ≤ r - 1 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < P from hp)
    linarith [sq_nonneg (u ^ 2)]
  constructor
  · apply nonneg_of_mul_nonneg_right _ (show 0 < P from hp)
    rw [mul_sub, he]
    linarith [mul_nonneg (sq_nonneg u) hmin, sq_nonneg (1 - centre u), sq_nonneg (u ^ 2)]
  · linarith [mul_nonneg hmax hr1, sq_nonneg (u ^ 2)]

private theorem transverse_correction (u : ℝ) :
    let r := 24 * transverseRate 1 (-1 / 2) (1 / 3) u
    0 ≤ u ^ 2 / 3 - (r - 1) ∧ u ^ 2 / 3 - (r - 1) ≤ u ^ 4 := by
  intro r
  have he : r - 1 = u ^ 2 / (3 + 5 * u ^ 2) := by
    unfold r transverseRate line part
    field_simp
    ring
  rw [he, show u ^ 2 / 3 - u ^ 2 / (3 + 5 * u ^ 2) =
      5 * u ^ 4 / (3 * (3 + 5 * u ^ 2)) by field_simp; ring]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (u ^ 2), sq_nonneg (u ^ 3)]

/-- At maximum damping the relative increase of the scattering rate
over its zero-speed value is `2u²/3` up to a loss at most `3u⁴`. -/
theorem rate_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    let r := 4 * movingRate 1 (-1 / 2) (1 / 3) u
    0 ≤ 2 / 3 * u ^ 2 - (r - 1) ∧ 2 / 3 * u ^ 2 - (r - 1) ≤ 3 * u ^ 4 := by
  intro r
  unfold r movingRate
  obtain ⟨ha, hb⟩ := axial_correction hu
  obtain ⟨hc, hd⟩ := transverse_correction u
  constructor <;> linarith

/-- The heating due to absorption and isotropic emission increases
relative to its value at rest by `u²` up to a loss at most `5u⁴`. -/
theorem heating_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    let r := 6 * movingDiffusion 1 1 1 (-1 / 2) (1 / 3) u
    0 ≤ u ^ 2 - (r - 1) ∧ u ^ 2 - (r - 1) ≤ 5 * u ^ 4 := by
  intro r
  unfold r movingDiffusion movingRate
  obtain ⟨ha, hb⟩ := axial_correction hu
  obtain ⟨hc, hd⟩ := transverse_correction u
  constructor <;> linarith

/-- Error relative to the full force, before and after a second-order
correction to the ratio. The statement still holds at zero speed. -/
theorem friction_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
    let F := force 1 1 1 (-1 / 2) (1 / 3) u
    |F + u / 12| ≤ 5 / 3 * u ^ 2 * |F| ∧
    |(1 - 5 / 3 * u ^ 2) * F + u / 12| ≤ 14 * u ^ 4 * |F| := by
  intro F
  let P := centre u ^ 2 - u ^ 2
  obtain ⟨hp, hmax, hmin, hrem⟩ := product_bounds hu
  have hF : P * F = -u / 12 := by
    unfold F
    rw [force_eq (by norm_num) (by norm_num)]
    simp only [one_mul, div_one, product_eq]
    unfold P
    field_simp
    ring
  constructor
  · rw [show F + u / 12 = (1 - P) * F by linarith,
      abs_mul, abs_of_nonneg hmax]
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hmin) (abs_nonneg _)
  · rw [show (1 - 5 / 3 * u ^ 2) * F + u / 12 =
        -(5 / 3 * u ^ 2 - (1 - P)) * F by linarith,
      abs_mul, abs_neg, abs_of_nonneg hmin]
    exact mul_le_mul_of_nonneg_right hrem (abs_nonneg _)

/-- The three local errors throughout the observation interval. Rate
and heating errors are relative to rest. The force comparison uses
the full force as denominator and also applies at zero velocity. -/
theorem cooling_window {u : ℝ} (hu : |u| ≤ 1 / 30) :
    |4 * movingRate 1 (-1 / 2) (1 / 3) u - 1| ≤ 1 / 1350 ∧
    |6 * movingDiffusion 1 1 1 (-1 / 2) (1 / 3) u - 1| ≤ 1 / 900 ∧
    540 * |force 1 1 1 (-1 / 2) (1 / 3) u + u / 12| ≤
      |force 1 1 1 (-1 / 2) (1 / 3) u| := by
  have hu2 : u ^ 2 ≤ 1 / 900 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h
    linarith
  have hx : u ^ 2 ≤ 1 / 24 := by linarith
  have hu4 := mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)
  obtain ⟨ha, hb⟩ := rate_correction hx
  obtain ⟨hc, hd⟩ := heating_correction hx
  obtain ⟨hf, _⟩ := friction_correction hx
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [sq_nonneg u]
  · linarith
  · linarith [sq_nonneg u]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hu2
      (abs_nonneg (force 1 1 1 (-1 / 2) (1 / 3) u))]

end
end PhyslibColdAtoms.Doppler
