/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignGains

/-!
# How many strips fit best at a fixed phase width?

## Overview

At width h, a radius M needs time at least 320000(2πM + h).
Up to radius 49, the earliest flight time already suffices. From
radius 50 onwards the best possible ratio of count to time decreases
with M. The first 101-strip flight beats the 99-strip flight for
coverage, but gives up a little momentum tolerance.

## Key results

* `StripDesign.density_le` bounds coverage for every real time and
  every natural radius. `StripDesign.density_eq_iff` locates equality.
* `StripDesign.dominated` reduces the simultaneous comparison of
  coverage and momentum tolerance to two choices at each width.
* `StripDesign.widest` achieves the maximum absolute shear tolerance.

## Hypotheses

Time is at least 10⁸. All turns from −M through M use the same phase
half-width h in (0, 0.3], with the full outer edge inside the detuning
range. The comparison is geometric and independent of the source.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

/-- Earliest flight at which 101 strips fit, including the outer edges. -/
def packingTime (h : ℝ) : ℝ := 320000 * (100 * Real.pi + h)

/-- The first 101-strip design uses the entire detuning allowance. -/
def packed (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) : StripDesign where
  time := packingTime h
  width := h
  radius := 50
  positive := hl
  narrow := hu
  fits := by unfold packingTime; push_cast; linarith

/-- The shortest flight in the long-time comparison admits 99 strips at every width. -/
def earliest (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) : StripDesign where
  time := 100000000
  width := h
  radius := 49
  positive := hl
  narrow := hu
  fits := by push_cast; linarith only [hu, Real.pi_lt_d4]

/-- At the widest setting the earliest flight retains 99 strips. -/
def widest : StripDesign := earliest 0.3 (by norm_num) le_rfl

variable (D : StripDesign)

private lemma smaller (ht : 100000000 ≤ D.time) (hr : D.radius < 50) :
    D.density ≤ (earliest D.width D.positive D.narrow).density := by
  have h : (D.radius : ℝ) ≤ 49 := by exact_mod_cast Nat.le_of_lt_succ hr
  simp only [density, earliest, Nat.cast_ofNat]
  rw [div_le_div_iff₀ D.time_pos (by norm_num)]
  linarith only [h, ht]

private lemma larger (hr : 50 ≤ D.radius) : packingTime D.width ≤ D.time := by
  have h : (50 : ℝ) ≤ D.radius := by exact_mod_cast hr
  unfold packingTime
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le, D.fits]

private lemma before_fifty :
    (earliest D.width D.positive D.narrow).density <
      (packed D.width D.positive D.narrow).density := by
  have ht : 0 < packingTime D.width := (packed D.width D.positive D.narrow).time_pos
  simp only [density, earliest, packed, Nat.cast_ofNat]
  rw [div_lt_div_iff₀ (by norm_num) ht]
  unfold packingTime
  linarith only [D.narrow, Real.pi_lt_d4]

private lemma after_fifty (hr : 50 < D.radius) :
    D.density < (packed D.width D.positive D.narrow).density := by
  have h : (50 : ℝ) < D.radius := by exact_mod_cast hr
  have ht : 0 < packingTime D.width := (packed D.width D.positive D.narrow).time_pos
  simp only [density, packed, Nat.cast_ofNat]
  rw [div_lt_div_iff₀ D.time_pos ht]
  unfold packingTime
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr
    (show D.width < Real.pi by linarith only [Real.pi_gt_three, D.narrow]))
  linarith only [D.fits, hp]

/-- At fixed phase width the 101-strip choice maximises label volume
over all permitted flight times and integer turn ranges. -/
theorem density_le (ht : 100000000 ≤ D.time) : D.density ≤ (packed D.width D.positive D.narrow).density := by
  rcases lt_trichotomy D.radius 50 with h | h | h
  · exact ((D.smaller ht h).trans_lt D.before_fifty).le
  · simp only [density, packed, h]
    exact div_le_div_of_nonneg_left (by positivity)
      (packed D.width D.positive D.narrow).time_pos (D.larger h.ge)
  · exact (D.after_fifty h).le

/-- The optimum in time and count at a fixed width is unique. -/
theorem density_eq_iff (htime : 100000000 ≤ D.time) :
    D.density = (packed D.width D.positive D.narrow).density ↔
      D.radius = 50 ∧ D.time = packingTime D.width := by
  have ht : 0 < packingTime D.width := (packed D.width D.positive D.narrow).time_pos
  constructor
  · intro he
    have hr : D.radius = 50 := by
      rcases lt_trichotomy D.radius 50 with h | h | h
      · exact (((D.smaller htime h).trans_lt D.before_fifty).ne he).elim
      · exact h
      · exact ((D.after_fifty h).ne he).elim
    simp only [density, packed, hr, Nat.cast_ofNat] at he
    rw [div_eq_div_iff D.time_pos.ne' ht.ne'] at he
    exact ⟨hr, by linarith only [he]⟩
  · rintro ⟨hr, ht'⟩
    simp only [density, packed, hr, ht']

/-- For every design, one of the 99- and 101-strip designs at the
same width is at least as good for both coverage and shear tolerance. -/
theorem dominated (ht : 100000000 ≤ D.time) :
    let A := earliest D.width D.positive D.narrow
    let B := packed D.width D.positive D.narrow
    (D.density ≤ A.density ∧ D.tolerance ≤ A.tolerance) ∨
      (D.density ≤ B.density ∧ D.tolerance ≤ B.tolerance) := by
  have hw := D.positive
  rcases lt_or_ge D.radius 50 with hr | hr
  · exact .inl ⟨D.smaller ht hr, div_le_div_of_nonneg_left (by positivity)
      (by norm_num : (0 : ℝ) < 100000000) ht⟩
  · exact .inr ⟨D.density_le ht, div_le_div_of_nonneg_left (by positivity)
      (packed D.width D.positive D.narrow).time_pos (D.larger hr)⟩

/-- No long-flight design in this family allows more than 1.2 × 10⁻¹¹ for
the absolute difference of the first two total momentum components. -/
theorem tolerance_le (ht : 100000000 ≤ D.time) :
    D.tolerance ≤ widest.tolerance ∧ widest.tolerance = 12 / 10 ^ 12 := by
  have he : widest.tolerance = 12 / 10 ^ 12 := by norm_num [tolerance, widest, earliest]
  refine ⟨?_, he⟩
  rw [he, tolerance, div_le_iff₀ D.time_pos]
  linarith only [D.narrow, ht]

end
end PhyslibColdAtoms.Scattering.StripDesign
