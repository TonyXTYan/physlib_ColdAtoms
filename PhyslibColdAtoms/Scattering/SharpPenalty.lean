/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Sharp bounds on the combined phase and flight penalties

## Overview

Replacing the occupied share by one gives a lower bound on the root
flight error per unit share. If that error is small, a counterexample
can only occur in a short interval of phase widths. There a polynomial
inequality certifies each comparison using exact rational constants.

## Key results

* `StripDesign.sharp_penalty` uses the coefficients for the trial rate.
* `StripDesign.excess_penalty` uses those for the all-pair excess.

Both keep the negative quadratic correction to the root flight penalty.

## Hypotheses

The square root of the local flight cost is at most one. The comparison
concerns the specified analytic bound on the cost of finite flight and
preparation.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

-- Clearing the denominator after squaring gives a polynomial of degree
-- eight on a common interval of possible phase widths.
private def PolynomialBound (b c k : ℝ) : Prop :=
  ∀ {h : ℝ}, 0.01 ≤ h → h ≤ 0.046 →
    ((k - b * h) * h ^ 3 + (1 / 10 ^ 10 + 102 / 10 ^ 10 * h ^ 3)) ^ 2 <
      c ^ 2 * h ^ 3 * (1 / 10 ^ 10 + 102 / 10 ^ 10 * h ^ 3)

-- Expand in nonnegative terms with a double root near the minimum.
private lemma penalty_terms {h : ℝ} (hl : 0.01 ≤ h) (hu : h ≤ 0.046) (a : ℝ) :
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * (h ^ n * (h - 0.01))) ∧
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * h ^ n) ∧
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * (h ^ n * (0.046 - h))) := by
  have hp : 0 ≤ h := by linarith only [hl]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hu
  exact ⟨fun _ => by positivity, fun _ => by positivity, fun _ => by positivity⟩

private lemma rate_poly :
    PolynomialBound 2.16927377866280 15.26019072824279 0.09281533500235 := by
  intro h hl hu
  obtain ⟨low, mid, high⟩ := penalty_terms hl hu 0.025652508701
  linarith only [hl, hu, low 0, low 1, low 2, mid 3, mid 4, high 4, high 5]

private lemma excess_poly :
    PolynomialBound 1.01995678025458 8.10339968664318 0.04581690340947 := by
  intro h hl hu
  obtain ⟨low, mid, high⟩ := penalty_terms hl hu 0.02692779113434
  linarith only [hl, hu, low 0, low 1, low 2, mid 3, mid 4, high 4, high 5]

private lemma penalty_unit {b c k h z : ℝ} (hb : 0 < b) (hc : 2 ≤ c)
    (hk : k + 0.0001 ≤ b * 0.046) (hpoly : PolynomialBound b c k)
    (hh : 0 < h) (hz : 0 ≤ z) (hu : z ≤ 0.01)
    (he : h ^ 3 * z ^ 2 = 1 / 10 ^ 10 + 102 / 10 ^ 10 * h ^ 3) :
    k < b * h + c * z - z ^ 2 := by
  have hs := pow_le_pow_left₀ hz hu 2
  have hlo : 0.01 ≤ h := by
    by_contra! hsmall
    have hp := pow_lt_pow_left₀ hsmall hh.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith only [he, hp, mul_le_mul_of_nonneg_left hs (pow_nonneg hh.le 3)]
  by_contra! hbad
  have hcz := mul_nonneg (by linarith only [hc] : 0 ≤ c) hz
  have hhi : h ≤ 0.046 := le_of_mul_le_mul_left (by linarith only [hs, hk, hcz, hbad]) hb
  have hp := hpoly hlo hhi
  rw [← he] at hp
  have hbound : c * z ≤ k - b * h + z ^ 2 := by linarith only [hbad]
  linarith only [hp, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcz hbound 2)
    (pow_nonneg hh.le 6)]

private lemma penalty_of_poly (D : StripDesign) (hy : Real.sqrt (flightCost D.width D.share) ≤ 1)
    {b c k : ℝ} (hb : 0 < b) (hc : 2 ≤ c)
    (hk : k + 0.0001 ≤ b * 0.046) (ht : k ≤ (c - 1) * 0.01) (hpoly : PolynomialBound b c k) :
    let y := Real.sqrt (flightCost D.width D.share)
    k * D.share < b * D.width + c * y - y ^ 2 := by
  intro y
  change y ≤ 1 at hy
  have hw := D.positive
  have hu := D.share_pos
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  by_cases h : 0.01 * D.share ≤ y
  · have h₁ := mul_le_mul_of_nonneg_left h (by linarith only [hc] : 0 ≤ c - 1)
    have h₂ := mul_le_mul_of_nonneg_right ht hu.le
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hy hy₀, mul_pos hb hw]
  let z := Real.sqrt (flightCost D.width 1)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : z ^ 2 = flightCost D.width 1 := Real.sq_sqrt (by unfold flightCost; positivity)
  have hlo : D.share * z ≤ y := by
    apply le_of_sq_le_sq _ hy₀
    rw [mul_pow, he, show y ^ 2 = flightCost D.width D.share from
      Real.sq_sqrt (by unfold flightCost; positivity)]
    unfold flightCost
    rw [one_pow, mul_one, div_one, mul_add]
    apply add_le_add
    · exact le_of_eq (by ring)
    · rw [le_div_iff₀ hu]
      linarith only [show D.share ^ 3 ≤ 1 from pow_le_one₀ hu.le D.share_le]
  have hhi : z ≤ 0.01 := le_of_mul_le_mul_left (by linarith only [hlo, h]) hu
  have he' : D.width ^ 3 * z ^ 2 = 1 / 10 ^ 10 + 102 / 10 ^ 10 * D.width ^ 3 := by
    rw [he, flightCost]
    field_simp
  have hp := mul_lt_mul_of_pos_left (penalty_unit hb hc hk hpoly hw hz hhi he') hu
  have hm := mul_nonneg (sub_nonneg.mpr hlo)
    (show 0 ≤ c - y - D.share * z by linarith only [hc, hy, hlo])
  have hc := mul_nonneg (sub_nonneg.mpr D.share_le)
    (show 0 ≤ b * D.width + D.share * z ^ 2 by positivity)
  linarith only [hp, hm, hc]

/-- Lower bound on the combined penalty with the trial-rate coefficients. -/
theorem sharp_penalty (D : StripDesign) (hy : Real.sqrt (flightCost D.width D.share) ≤ 1) :
    let y := Real.sqrt (flightCost D.width D.share)
    0.09281533500235 * D.share <
      2.16927377866280 * D.width + 15.26019072824279 * y - y ^ 2 :=
  penalty_of_poly D hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) rate_poly

/-- Lower bound on the combined penalty with the all-pair excess coefficients. -/
theorem excess_penalty (D : StripDesign) (hy : Real.sqrt (flightCost D.width D.share) ≤ 1) :
    let y := Real.sqrt (flightCost D.width D.share)
    0.04581690340947 * D.share <
      1.01995678025458 * D.width + 8.10339968664318 * y - y ^ 2 :=
  penalty_of_poly D hy (by norm_num) (by norm_num) (by norm_num) (by norm_num) excess_poly

end PhyslibColdAtoms.Scattering.StripDesign
