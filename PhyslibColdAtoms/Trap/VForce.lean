/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.Doppler
import PhyslibColdAtoms.Trap.VAtom

/-!
# Friction from two optical Bloch transitions and from a rate model

## Overview

Use the two-beam geometry of `VAtom`, where the two beams have opposite
circular polarisations and each drives a distinct excited state.
In units of `ħkΓ` the stationary force is the population difference
`imbalance`. The rate model instead lets each beam saturate the other
with a weight falling with their frequency difference. Both predict
the same counting rates at rest. Their friction coefficients can
nevertheless differ to first order in velocity.

## Key results

* `at_rest` gives the exact zero-speed rate in each beam.
* `interpolated_eq` compares the signed forces at any velocity, including zero.
* `imbalance_deriv` and `interpolated_deriv` give both slopes.
* `slope_bias` gives the fractional discrepancy of their slopes.
* `underestimate_iff` identifies the crossover at saturation four per beam.

## Hypotheses

Here `r = s/2 = 4g²`, where `s` is the saturation of each of **two**
beams. The linewidth sets the frequency unit. Use stationary optical
Bloch dynamics for a three-level atom, independent decay to the ground
state and no mean emission recoil. The comparison concerns this line
geometry. Additional transverse beams or levels change the equations.
-/

namespace PhyslibColdAtoms.Doppler.VAtom

open Filter Topology
noncomputable section

/-- Two equally bright beams separated by `2u` linewidths. -/
def overlap (r u : ℝ) : ℝ := 2 * r + 2 * r / (1 + 16 * u ^ 2 / (1 + 2 * r))

/-- Two beams with nonnegative saturation have nonnegative effective overlap. -/
theorem overlap_nonneg {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : 0 ≤ overlap r u := by
  unfold overlap
  positivity

/-- Interpolated radiation force in units of `ħkΓ`. -/
def interpolated (r d u : ℝ) : ℝ := excess d (2 * r) u (overlap r u)

/-- Multiplier taking the stationary Bloch force to that of the common
saturation model. It is defined even where the force vanishes. -/
def multiplier (r d u : ℝ) : ℝ :=
  denominator r d u / ((1 + 4 * u ^ 2) * pair d u (overlap r u))

/-- Ratio of the two signed forces off the zeros, extended through them. -/
theorem interpolated_eq {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
    interpolated r d u = multiplier r d u * imbalance r d u := by
  rw [interpolated, excess_eq (overlap_nonneg hr u), multiplier, imbalance]
  have hD := denominator_pos hr d u
  have hp := pair_pos (overlap_nonneg hr u) d u
  field_simp
  ring

/-- At zero velocity the denominator factors into the line denominator
and a coherence term. -/
theorem denominator_zero (r d : ℝ) :
    denominator r d 0 = (1 + 4 * r + 4 * d ^ 2) * ((1 + r) ^ 2 + 4 * d ^ 2) := by
  unfold denominator
  ring

/-- At rest each axial rate in units of `Γ` is exactly that of the
common-saturation rule. -/
theorem at_rest {g d : ℝ} (hg : 0 < g) {ρ : Coords} (h : Stationary g d 0 ρ) :
    let r := 4 * g ^ 2
    ρ.p = r / line d 0 (overlap r 0) ∧ ρ.q = r / line d 0 (overlap r 0) := by
  intro r
  obtain ⟨hP, hZ, _⟩ := populations hg h
  have h₁ : total r d 0 = 2 * (r / line d 0 (overlap r 0)) := by
    have hr : 0 ≤ r := by unfold r; positivity
    rw [total, denominator_zero, overlap, line]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero, sub_zero, div_one, mul_one]
    field_simp
    ring
  have h₂ : imbalance r d 0 = 0 := by simp [imbalance]
  change ρ.p + ρ.q = total r d 0 at hP
  change ρ.p - ρ.q = imbalance r d 0 at hZ
  constructor <;> linarith

/-- Slope of the dimensionless Bloch force at rest. -/
def slope (r d : ℝ) : ℝ :=
  16 * d * r / ((1 + 4 * r + 4 * d ^ 2) * ((1 + r) ^ 2 + 4 * d ^ 2))

/-- The derivative of the population difference gives the force slope at rest. -/
theorem imbalance_deriv {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
    HasDerivAt (imbalance r d) (slope r d) 0 := by
  have h : ContinuousAt (fun u => 16 * d * r * (1 + 4 * u ^ 2) / denominator r d u) 0 := by
    have hn : ContinuousAt (fun u : ℝ => 16 * d * r * (1 + 4 * u ^ 2)) 0 := by fun_prop
    have hd : ContinuousAt (denominator r d) 0 := by
      unfold denominator
      fun_prop
    exact hn.div hd (denominator_pos hr d 0).ne'
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [denominator_zero] at ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, mul_one] at ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [imbalance, zero_add, mul_zero, zero_mul, zero_div, sub_zero, smul_eq_mul]
  field_simp

private theorem overlap_cont {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    ContinuousAt (overlap r) u := by
  change ContinuousAt (fun x => 2 * r + 2 * r / (1 + 16 * x ^ 2 / (1 + 2 * r))) u
  exact continuousAt_const.add (continuousAt_const.div (continuousAt_const.add
    ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const _))
    (show 1 + 16 * u ^ 2 / (1 + 2 * r) ≠ 0 by positivity))

/-- The force multiplier is continuous in velocity, including at zero force. -/
theorem multiplier_cont {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
    ContinuousAt (multiplier r d) u := by
  have hb := overlap_cont hr u
  have hp := pair_pos (overlap_nonneg hr u) d u
  have hn : ContinuousAt (denominator r d) u := by
    unfold denominator
    fun_prop
  have hd : ContinuousAt (fun x => (1 + 4 * x ^ 2) * pair d x (overlap r x)) u := by
    have hl {f : ℝ → ℝ} (hf : ContinuousAt f u) :
        ContinuousAt (fun x => line d (f x) (overlap r x)) u :=
      (continuousAt_const.add hb).add
        (continuousAt_const.mul ((continuousAt_const.sub hf).pow 2))
    exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).mul
      ((hl continuousAt_id).mul (hl continuousAt_id.neg))
  exact hn.div hd (mul_ne_zero (show 1 + 4 * u ^ 2 ≠ 0 by positivity) hp.ne')

/-- The rate model's friction multiplier at zero velocity. -/
theorem slope_bias {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
    multiplier r d 0 = 1 + r * (r - 2) / (1 + 4 * r + 4 * d ^ 2) := by
  rw [multiplier, denominator_zero]
  simp [pair, line, overlap]
  field_simp
  ring

/-- The rate force has this derivative for any detuning and intensity. -/
theorem interpolated_deriv {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
    HasDerivAt (interpolated r d) (multiplier r d 0 * slope r d) 0 := by
  have h := excess_deriv (overlap_nonneg hr) (overlap_cont hr 0) d (2 * r) 1
  simp only [one_mul] at h
  refine h.congr_deriv ?_
  rw [slope_bias hr, slope]
  simp [overlap]
  field_simp
  ring

/-- At nonzero detuning and positive intensity, the rate model
underestimates the magnitude of friction precisely for `s < 4`. -/
theorem underestimate_iff {r d : ℝ} (hr : 0 < r) (hd : d ≠ 0) :
    |multiplier r d 0 * slope r d| < |slope r d| ↔ 2 * r < 4 := by
  have h : 0 < multiplier r d 0 := by
    unfold multiplier
    exact div_pos (denominator_pos hr.le _ _)
      (mul_pos (by positivity) (pair_pos (overlap_nonneg hr.le _) _ _))
  have hs : slope r d ≠ 0 := by unfold slope; positivity
  rw [abs_mul, abs_of_pos h, mul_lt_iff_lt_one_left (abs_pos.mpr hs), slope_bias hr.le,
    add_lt_iff_neg_left, div_lt_iff₀ (by positivity), zero_mul,
    ← mul_zero r, mul_lt_mul_iff_right₀ hr]
  constructor <;> intro hlt <;> linarith

end
end PhyslibColdAtoms.Doppler.VAtom
