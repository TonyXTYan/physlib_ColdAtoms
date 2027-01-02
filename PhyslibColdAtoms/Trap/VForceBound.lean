/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.VForce

/-!
# A uniform error bound for the two-beam force

## Overview

Compare the common-saturation force with the stationary three-level
Bloch force of `VAtom`. At every detuning and every axial speed the
absolute error is at most the per-beam saturation `s` times the
magnitude of the Bloch force. For example, with `s = 0.01` this is
one per cent of the force at the velocity in question.

The two force laws have a common factor that vanishes at zero detuning
or speed. After cancelling it away from these zeros, positive polynomial
bounds control the ratio everywhere. The factor one in front of
`s` is sharp. At low intensity, small velocity and detuning approaching
resonance, the fractional error can approach `s` to first order.

## Key results

* `multiplier_bounds` encloses the ratio, including its continuous
  extension through zero force.
* `force_error` gives the uniform bound. It is informative at low intensity.
* `sharp_constant` proves that any smaller universal coefficient fails,
  even when restricted to red detunings and positive speeds.

## Hypotheses

Take two counterpropagating beams driving distinct excited states as in
`VAtom`. Here `r = s/2`, `d = Δ/Γ` and `u = kv/Γ`. The bounds compare
the specified two-beam interpolation to the stationary model. They
do not concern a six-beam trap or a time-varying velocity.
-/

namespace PhyslibColdAtoms.Doppler.VAtom

open Filter Topology
noncomputable section

/- The variables t = 4d² and w = 4u² are nonnegative. L is the product
of the two bare line denominators. A common saturation B raises that
product to P. D is the exact Bloch denominator. -/

private def L (t w : ℝ) : ℝ := 1 + 2 * (t + w) + (t - w) ^ 2

private def P (t w B : ℝ) : ℝ := L t w + 2 * B * (1 + t + w) + B ^ 2

private def D (r t w : ℝ) : ℝ :=
  (1 + w) * L t w + 2 * r * (1 + w) * (3 * t + w + 3) +
    r ^ 2 * (t + 5 * w + 9 + 4 * r)

private theorem values (r d u B : ℝ) :
    pair d u B = P (4 * d ^ 2) (4 * u ^ 2) B ∧
    denominator r d u = D r (4 * d ^ 2) (4 * u ^ 2) := by
  unfold pair line denominator D P L
  constructor <;> ring

private theorem overlap_loss {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    4 * r - overlap r u = 8 * r * (4 * u ^ 2) / (1 + 2 * r + 4 * (4 * u ^ 2)) := by
  unfold overlap
  field_simp
  ring

private theorem product_bounds {r t w B : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hl : 4 * r - B = 8 * r * w / (1 + 2 * r + 4 * w)) :
    P t w (2 * r) ≤ P t w B ∧
    (2 * r < 1 → P t w B + 2 * r * w ≤ P t w (4 * r)) := by
  have h0 : 2 * r ≤ B := by
    have hu : 8 * r * w / (1 + 2 * r + 4 * w) ≤ 2 * r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h1 : B ≤ 4 * r := by
    apply sub_nonneg.mp
    rw [hl]
    positivity
  constructor
  · unfold P
    gcongr
  · intro hr'
    have h2 : 2 * r * w ≤ 2 * (1 + t + w) * (4 * r - B) := by
      rw [hl, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h : 1 + 2 * r + 4 * w ≤ 8 * (1 + t + w) := by linarith
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r * w by positivity)]
    unfold P
    have hB : 0 ≤ B := by linarith
    linarith [pow_le_pow_left₀ hB h1 2]

private theorem upper {r t w : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    D r t w ≤ (1 + 2 * r) * ((1 + w) * P t w (2 * r)) := by
  have he : (1 + 2 * r) * ((1 + w) * P t w (2 * r)) - D r t w =
      2 * r * (1 + w) * ((t - w) ^ 2 + t + 3 * w) +
      r ^ 2 * (3 + 7 * t + 15 * w + 8 * (t + w) * w) +
      4 * r ^ 3 * (1 + 2 * w) := by
    unfold P D L
    ring
  rw [← sub_nonneg, he]
  positivity

private theorem lower {r t w : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    (1 + w) * P t w (4 * r) ≤
      D r t w + 2 * r * ((1 + w) * P t w (2 * r)) + (1 + w) * (2 * r * w) := by
  have he : D r t w + 2 * r * ((1 + w) * P t w (2 * r)) + (1 + w) * (2 * r * w) -
      (1 + w) * P t w (4 * r) =
      2 * r * (1 + w) * ((t - w) ^ 2 + t) +
      r ^ 2 * (1 + 9 * t + 5 * w + 8 * (t + w) * w) +
      4 * r ^ 3 * (3 + 2 * w) := by
    unfold P D L
    ring
  rw [← sub_nonneg, he]
  positivity

/-- The rate multiplier is positive and within `2r = s` of one. -/
theorem multiplier_bounds {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
    1 - 2 * r ≤ multiplier r d u ∧ multiplier r d u ≤ 1 + 2 * r := by
  have hp := mul_pos (show 0 < 1 + 4 * u ^ 2 by positivity)
    (pair_pos (overlap_nonneg hr u) d u)
  have hd := denominator_pos hr d u
  rw [multiplier, le_div_iff₀ hp, div_le_iff₀ hp]
  obtain ⟨hP, hD⟩ := values r d u (overlap r u)
  rw [hP] at hp
  rw [hD] at hd
  rw [hP, hD]
  have ht : 0 ≤ 4 * d ^ 2 := by positivity
  have hw : 0 ≤ 4 * u ^ 2 := by positivity
  obtain ⟨h0, h1⟩ := product_bounds hr ht hw (overlap_loss hr u)
  have hA : 0 ≤ 1 + 4 * u ^ 2 := by positivity
  have hlo := mul_le_mul_of_nonneg_left h0 hA
  constructor
  · by_cases hr' : 2 * r < 1
    · have hhi := mul_le_mul_of_nonneg_left (h1 hr') hA
      linarith only [lower hr ht hw, hhi, mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2 * r by positivity)]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le) hd.le
  · exact (upper hr ht hw).trans (mul_le_mul_of_nonneg_left hlo (by positivity))

/-- Uniform bound in units of `ħkΓ` for each detuning and velocity,
including zeros of the exact force. -/
theorem force_error {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
    |interpolated r d u - imbalance r d u| ≤ 2 * r * |imbalance r d u| := by
  rw [interpolated_eq hr, ← sub_one_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [multiplier_bounds hr d u]

/-- No smaller constant works uniformly, even on red detunings and strictly
positive velocities. First send velocity to zero, then take `d = -r` as
the intensity tends to zero. -/
theorem sharp_constant {C : ℝ}
    (h : ∀ r d u : ℝ, 0 < r → d < 0 → 0 < u →
      |interpolated r d u - imbalance r d u| ≤ C * (2 * r) * |imbalance r d u|) :
    1 ≤ C := by
  have h₀ (r : ℝ) (hr : 0 < r) : 1 - multiplier r (-r) 0 ≤ C * (2 * r) := by
    have hlim := (multiplier_cont hr.le (-r) 0).continuousWithinAt (s := Set.Ioi 0)
    apply le_of_tendsto (tendsto_const_nhds.sub hlim.tendsto)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    have hv := h r (-r) u hr (neg_neg_of_pos hr) hu'
    rw [interpolated_eq hr.le, ← sub_one_mul, abs_mul] at hv
    have hn : imbalance r (-r) u ≠ 0 := by
      unfold imbalance
      refine div_ne_zero ?_ (denominator_pos hr.le (-r) u).ne'
      rw [mul_neg, neg_mul, neg_mul, neg_mul, neg_ne_zero]
      positivity
    have hs := le_of_mul_le_mul_right hv (abs_pos.mpr hn)
    change 1 - multiplier r (-r) u ≤ _
    linarith [(abs_le.mp hs).1]
  have h₁ (r : ℝ) (hr : 0 < r) : 2 - r ≤ C * (2 * (1 + 4 * r + 4 * (-r) ^ 2)) := by
    have hv := h₀ r hr
    rw [slope_bias hr.le] at hv
    have he : 1 - (1 + r * (r - 2) / (1 + 4 * r + 4 * (-r) ^ 2)) =
        r * (2 - r) / (1 + 4 * r + 4 * (-r) ^ 2) := by ring
    rw [he, div_le_iff₀ (by positivity)] at hv
    apply le_of_mul_le_mul_left _ hr
    linarith
  have hc : ContinuousAt (fun r : ℝ => C * (2 * (1 + 4 * r + 4 * (-r) ^ 2)) - (2 - r)) 0 := by
    fun_prop
  have he : 0 ≤ C * (2 * (1 + 4 * 0 + 4 * (-0) ^ 2)) - (2 - 0) := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_nonneg.mpr (h₁ r hr)
  linarith

end
end PhyslibColdAtoms.Doppler.VAtom
