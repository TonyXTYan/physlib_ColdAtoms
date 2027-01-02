/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Combined penalties for the inverse seventh power flight bound

## Overview

The root flight error at full coverage scales as the inverse seven-halves
power of phase width. A constant preparation error adds to this term.
After shifting out that constant, squaring the comparison on a short
interval of possible widths gives a degree-sixteen polynomial. Exact
rational inequalities certify its sign there. The result extends to
partial coverage by concavity of the quadratic penalty.

## Key results

* `StripDesign.rapid_penalty` controls the trial-rate coefficients.
* `StripDesign.rapid_excess_penalty` controls the all-pair excess coefficients.

## Hypotheses

The error parameter is at most one and at least the cube of the occupied
share times the stated sum of the flight and preparation terms.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

-- Rounded down from the square root of the preparation term.
private def prep : ℝ := 0.00001414213562373095

private def RapidBound (b c k : ℝ) : Prop :=
  ∀ {h : ℝ}, 0.0018 ≤ h → h ≤ 0.00469 →
    ((k - b * h) * h ^ 7 + 33280000000000 / 320000 ^ 7) ^ 2 <
      c ^ 2 * h ^ 7 * (33280000000000 / 320000 ^ 7)

-- Use a common basis of nonnegative terms centred near the minimum.
private lemma rapid_terms {h : ℝ} (hl : 0.0018 ≤ h) (hu : h ≤ 0.00469) (a : ℝ) :
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * (h ^ n * (h - 0.0018))) ∧
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * h ^ n) ∧
    (∀ n : ℕ, 0 ≤ (h - a) ^ 2 * (h ^ n * (0.00469 - h))) := by
  have hp : 0 ≤ h := by linarith only [hl]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hu
  exact ⟨fun _ => by positivity, fun _ => by positivity, fun _ => by positivity⟩

private lemma rapid_rate_poly :
    RapidBound 1.48723805460214 (13.01706806047770 - 2 * prep)
      (0.00698351435381 - prep * (13.01706806047770 - prep)) := by
  intro h hl hu
  obtain ⟨low, mid, high⟩ := rapid_terms hl hu 0.00355587425232551
  unfold prep
  linarith only [hl, hu, low 0, low 1, low 2, low 3, low 4, low 5, low 6,
    mid 7, mid 8, mid 9, mid 10, high 10, high 11, high 12, high 13]

private lemma rapid_excess_poly :
    RapidBound 0.72733910828250 (7.10981430037458 - 2 * prep)
      (0.00350848858407 - prep * (7.10981430037458 - prep)) := by
  intro h hl hu
  obtain ⟨low, mid, high⟩ := rapid_terms hl hu 0.00364425862233148
  unfold prep
  linarith only [hl, hu, low 0, low 1, low 2, low 3, low 4, low 5, low 6,
    mid 7, mid 8, mid 9, mid 10, high 10, high 11, high 12, high 13]

private lemma rapid_unit {b c k h z : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hk : k + 0.000001 ≤ b * 0.00469) (hpoly : RapidBound b c k)
    (hh : 0 < h) (hz : 0 ≤ z) (hu : z ≤ 0.001)
    (he : h ^ 7 * z ^ 2 = 33280000000000 / 320000 ^ 7) :
    k < b * h + c * z - z ^ 2 := by
  have hs := pow_le_pow_left₀ hz hu 2
  have hlo : 0.0018 ≤ h := by
    by_contra! hsmall
    have hp := pow_lt_pow_left₀ hsmall hh.le (by norm_num : (7 : ℕ) ≠ 0)
    linarith only [he, hp, mul_le_mul_of_nonneg_left hs (pow_nonneg hh.le 7)]
  by_contra! hbad
  have hcz := mul_nonneg hc hz
  have hhi : h ≤ 0.00469 := le_of_mul_le_mul_left (by linarith only [hs, hk, hcz, hbad]) hb
  have hp := hpoly hlo hhi
  rw [← he] at hp
  have hbound : c * z ≤ k - b * h + z ^ 2 := by linarith only [hbad]
  linarith only [hp, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcz hbound 2)
    (pow_nonneg hh.le 14)]

private lemma rapid_of_poly (D : StripDesign) {y b c k : ℝ} (hy : y ≤ 1)
    (hz : D.share ^ 3 * (Real.sqrt (33280000000000 / (320000 * D.width) ^ 7) +
      Real.sqrt (2 / 10 ^ 10)) ≤ y)
    (hb : 0 < b) (hc : 2 ≤ c) (hk : k - prep * (c - prep) + 0.000001 ≤ b * 0.00469)
    (ht : k ≤ (c - 1) * 0.001) (hpoly : RapidBound b (c - 2 * prep) (k - prep * (c - prep))) :
    k * D.share ^ 3 < b * D.width + c * y - y ^ 2 := by
  let u := D.share ^ 3
  let z := Real.sqrt (33280000000000 / (320000 * D.width) ^ 7)
  have hu : 0 < u := pow_pos D.share_pos _
  have hu' : u ≤ 1 := pow_le_one₀ D.share_pos.le D.share_le
  have hw := D.positive
  have hp : 0 < prep := by norm_num [prep]
  have hprep : prep ≤ Real.sqrt (2 / 10 ^ 10) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [prep]
  have hlo : u * (z + prep) ≤ y :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hprep z) hu.le).trans hz
  by_cases h : 0.001 * u ≤ y
  · have hy₀ : 0 ≤ y := by linarith only [h, hu]
    have h₁ := mul_le_mul_of_nonneg_left h (by linarith only [hc] : 0 ≤ c - 1)
    have h₂ := mul_le_mul_of_nonneg_right ht hu.le
    change k * u < _
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hy hy₀, mul_pos hb hw]
  have hhi : z ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hlo, h, mul_pos hu hp]
  have he : D.width ^ 7 * z ^ 2 = 33280000000000 / 320000 ^ 7 := by
    unfold z
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hc' : 0 ≤ c - 2 * prep := by unfold prep; linarith only [hc]
  have hunit := rapid_unit hb hc' hk hpoly hw (Real.sqrt_nonneg _) hhi he
  have hm := mul_nonneg (sub_nonneg.mpr hlo)
    (show 0 ≤ c - y - u * (z + prep) by linarith only [hc, hy, hlo])
  have hv := mul_nonneg (sub_nonneg.mpr hu')
    (show 0 ≤ b * D.width + u * (z + prep) ^ 2 by positivity)
  change k * u < _
  linarith only [mul_lt_mul_of_pos_left hunit hu, hm, hv]

/-- Combined penalty for the trial-rate bound, including the quadratic
correction in the root error parameter. -/
theorem rapid_penalty (D : StripDesign) {y : ℝ} (hy : y ≤ 1)
    (hz : D.share ^ 3 * (Real.sqrt (33280000000000 / (320000 * D.width) ^ 7) +
      Real.sqrt (2 / 10 ^ 10)) ≤ y) :
    0.00698351435381 * D.share ^ 3 < 1.48723805460214 * D.width + 13.01706806047770 * y - y ^ 2 :=
  rapid_of_poly D hy hz (by norm_num) (by norm_num) (by norm_num [prep])
    (by norm_num) rapid_rate_poly

/-- Combined penalty for the all-pair excess bound with its own coefficients. -/
theorem rapid_excess_penalty (D : StripDesign) {y : ℝ} (hy : y ≤ 1)
    (hz : D.share ^ 3 * (Real.sqrt (33280000000000 / (320000 * D.width) ^ 7) +
      Real.sqrt (2 / 10 ^ 10)) ≤ y) :
    0.00350848858407 * D.share ^ 3 < 0.72733910828250 * D.width + 7.10981430037458 * y - y ^ 2 :=
  rapid_of_poly D hy hz (by norm_num) (by norm_num) (by norm_num [prep])
    (by norm_num) rapid_excess_poly

end PhyslibColdAtoms.Scattering.StripDesign
