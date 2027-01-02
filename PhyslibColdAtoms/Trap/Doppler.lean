/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radiation pressure, friction and the spring in six beams

## Overview

One absorbed photon gives an atom momentum `ħk` along the beam. Assume
that spontaneous emission has zero mean recoil. The force is then `ħk`
times the scattering rate. Frequencies are angular, `Γ` is the decay
rate, `Δ` is laser frequency minus atomic frequency and `s` is the
saturation parameter **of one beam**.

For six equal beams take an atom on the axis of the coils, moving along
that axis. In units of the linewidth, write `u` for the sum of Doppler
and Zeeman shifts and `w` for the Zeeman shift alone. Relative to the
forward beam the other axial beam is displaced by `2u`. The four
transverse beams together have powers `s, 2s, s` at offsets
`u-w, u, u+w`. The reverse beam sees the same set of squared offsets.
Each part counts towards saturation with a Lorentzian weight.

## Key results

* `rate_rabi` changes from Rabi frequency to saturation.
* `six_rates` relates the total rate at rest to a single drive.
* `axialRate_rabi` and `axial_eq` express the push as a difference of
  weighted stationary responses at shifted detunings.
* `force_eq` factors the force at the centre for every axial velocity.
* `force_cools` gives its sign for red detuning, even at large velocities.
* `axial_deriv` gives the spring and friction coefficients together.
  Only the common saturation at the origin enters this derivative.

## Hypotheses

The single-beam rate is the stationary two-level line shape. The six-beam
rule is a model for mutual saturation, with equal plane waves, axial
motion, linear Zeeman shift and no coherent interference between beams.
It interpolates between overlapping and separated lines. Its use away
from the centre or at finite velocity is an assumption. Friction by
itself says nothing about the recoil temperature or capture in a finite
beam.
-/

namespace PhyslibColdAtoms.Doppler

open Filter Topology
noncomputable section

/-- Scattered photons per unit time under a single stationary drive. -/
def rate (Γ Δ s : ℝ) : ℝ := Γ / 2 * s / (1 + s + 4 * (Δ / Γ) ^ 2)

/-- A photon absorbed from one beam contributes its incident momentum. -/
def pressure (ħ k Γ Δ s : ℝ) : ℝ := ħ * k * rate Γ Δ s

/-- The saturation parameter of a two-level drive is `2(Ω/Γ)²`. -/
theorem rate_rabi (Γ Δ Ω : ℝ) (hΓ : 0 < Γ) :
    rate Γ Δ (2 * (Ω / Γ) ^ 2) = Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2) := by
  unfold rate
  field_simp

/-- Radiation pressure in a single beam stays below the saturation bound. -/
theorem pressure_bounds {ħ k Γ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 ≤ s) (Δ : ℝ) :
    0 ≤ pressure ħ k Γ Δ s ∧ pressure ħ k Γ Δ s < ħ * k * (Γ / 2) := by
  unfold pressure rate
  constructor
  · positivity
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by nlinarith [sq_nonneg (Δ / Γ)]) (by positivity)

/-- A real drive realising any specified nonnegative saturation. -/
theorem rabi_of_saturation {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) :
    s = 2 * (Γ * Real.sqrt (s / 2) / Γ) ^ 2 := by
  rw [mul_div_cancel_left₀ _ hΓ.ne', Real.sq_sqrt (by positivity)]
  ring

/-- Rate per beam with six equal beams at rest at the centre. -/
def restRate (Γ Δ s : ℝ) : ℝ := rate Γ Δ (6 * s) / 6

/-- All six beams share the saturation at the centre. The effective drive
has the sum of their squared Rabi frequencies. -/
theorem six_rates (Γ Δ Ω s : ℝ) (hΓ : 0 < Γ) (hΩ : 6 * s = 2 * (Ω / Γ) ^ 2) :
    6 * restRate Γ Δ s = Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2) := by
  rw [restRate, hΩ, rate_rabi Γ Δ Ω hΓ]
  ring

/-- Contribution of light of saturation `a`, shifted by `x` linewidths.
The squared width is broadened by half the total saturation. -/
def part (s a x : ℝ) : ℝ := a / (1 + 4 * x ^ 2 / (1 + 3 * s))

/-- The shared saturation for the two axial beams. -/
def shared (s u w : ℝ) : ℝ :=
  s + part s s (2 * u) + part s s (u - w) + part s (2 * s) u + part s s (u + w)

/-- Adding the contributions from all six beams preserves nonnegative saturation. -/
theorem shared_nonneg {s : ℝ} (hs : 0 ≤ s) (u w : ℝ) : 0 ≤ shared s u w := by
  unfold shared part
  positivity

/-- When all shifts vanish the six saturations add in full. -/
@[simp] theorem shared_zero (s : ℝ) : shared s 0 0 = 6 * s := by
  simp [shared, part]
  ring

/-- Dimensionless denominator of an axial beam, for effective saturation
`B`, detuning `d` and shift `u` in linewidths. -/
def line (d u B : ℝ) : ℝ := 1 + B + 4 * (d - u) ^ 2

/-- The single-beam line denominator is positive at every detuning. -/
theorem line_pos {B : ℝ} (hB : 0 ≤ B) (d u : ℝ) : 0 < line d u B := by
  unfold line
  positivity

/-- Product of the two axial line denominators. -/
def pair (d u B : ℝ) : ℝ := line d u B * line d (-u) B

/-- Both opposite-shift denominators are strictly positive. -/
theorem pair_pos {B : ℝ} (hB : 0 ≤ B) (d u : ℝ) : 0 < pair d u B :=
  mul_pos (line_pos hB d u) (line_pos hB d (-u))

/-- Excess rate from the positive side of the axis, in units of `Γ`.
The two beams have the same saturation denominator apart from detuning. -/
def excess (d s u B : ℝ) : ℝ :=
  s / 2 / line d u B - s / 2 / line d (-u) B

/-- Factoring the rate difference exposes the sign of the axial force. -/
theorem excess_eq {B : ℝ} (hB : 0 ≤ B) (d s u : ℝ) :
    excess d s u B = 8 * d * s * u / pair d u B := by
  unfold excess pair
  rw [div_sub_div _ _ (line_pos hB d u).ne' (line_pos hB d (-u)).ne']
  unfold line
  ring

/-- Axial force for total shift `u` and magnetic shift `w`, both in linewidths. -/
def axial (ħ k Γ Δ s u w : ℝ) : ℝ :=
  ħ * k * Γ * excess (Δ / Γ) s u (shared s u w)

/-- Rate due to the axial beam in the forward direction. With the same
signed shifts reversed this is the backward beam's rate. -/
def axialRate (Γ Δ s u w : ℝ) : ℝ :=
  Γ / 2 * s / line (Δ / Γ) u (shared s u w)

/-- Simultaneously reversing both shifts leaves their saturation overlap unchanged. -/
theorem shared_neg (s u w : ℝ) : shared s (-u) (-w) = shared s u w := by
  rw [shared, shared, show -u - -w = -(u - w) by ring, show -u + -w = -(u + w) by ring, mul_neg]
  simp only [part, neg_sq]

/-- All six beams have the same rate at rest in the centre. -/
theorem axialRate_zero (Γ Δ s : ℝ) : axialRate Γ Δ s 0 0 = restRate Γ Δ s := by
  rw [axialRate, shared_zero, line, sub_zero, restRate, rate]
  ring

/-- Each axial rate is a weighted stationary line shape. The effective
drive is determined by the assumed mutual saturation rule. -/
theorem axialRate_rabi (Γ Δ s u w Ω : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
    (hΩ : shared s u w = 2 * (Ω / Γ) ^ 2) :
    axialRate Γ Δ s u w = s / shared s u w *
      (Γ * Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2 + 4 * (Δ - Γ * u) ^ 2)) := by
  have hb : 0 < shared s u w := by unfold shared part; positivity
  rw [← rate_rabi Γ (Δ - Γ * u) Ω hΓ, ← hΩ, rate, axialRate, line,
    show (Δ - Γ * u) / Γ = Δ / Γ - u by field_simp]
  field_simp

/-- The axial force is incident momentum times the net rate. -/
theorem axial_eq (ħ k Γ Δ s u w : ℝ) :
    axial ħ k Γ Δ s u w = ħ * k * (axialRate Γ Δ s u w - axialRate Γ Δ s (-u) (-w)) := by
  rw [axial, excess, axialRate, axialRate, shared_neg]
  ring

/-- Force at the centre on an atom with signed axial velocity `v`. -/
def force (ħ k Γ Δ s v : ℝ) : ℝ := axial ħ k Γ Δ s (k * v / Γ) 0

/-- The opposing beams balance at zero speed at the trap centre. -/
@[simp] theorem force_zero (ħ k Γ Δ s : ℝ) : force ħ k Γ Δ s 0 = 0 := by
  simp [force, axial, excess]

/-- The full nonlinear force has an explicit factor of velocity. -/
theorem force_eq {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ) :
    force ħ k Γ Δ s v = 8 * ħ * k ^ 2 * s * (Δ / Γ) * v /
      pair (Δ / Γ) (k * v / Γ) (shared s (k * v / Γ) 0) := by
  rw [force, axial, excess_eq (shared_nonneg hs _ _)]
  field_simp

/-- Red detuning removes kinetic energy at every nonzero speed in this model. -/
theorem force_cools {ħ k Γ Δ s v : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 < s) (hv : v ≠ 0) :
    force ħ k Γ Δ s v * v < 0 ↔ Δ < 0 := by
  rw [force_eq hΓ hs.le]
  have hp := pair_pos (shared_nonneg hs.le (k * v / Γ) 0) (Δ / Γ) (k * v / Γ)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp, zero_mul,
    show 8 * ħ * k ^ 2 * s * (Δ / Γ) * v * v =
      8 * ħ * k ^ 2 * s * v ^ 2 / Γ * Δ by ring,
    ← mul_lt_mul_iff_right₀ (show 0 < 8 * ħ * k ^ 2 * s * v ^ 2 / Γ by positivity) (b := Δ) (c := 0), mul_zero]

/-- Friction coefficient, with the sign convention `F ≃ -α v`. -/
def damping (ħ k Γ Δ s : ℝ) : ℝ :=
  -8 * ħ * k ^ 2 * s * (Δ / Γ) / (1 + 6 * s + 4 * (Δ / Γ) ^ 2) ^ 2

/-- A red detuning and positive intensity give positive linear damping. -/
theorem damping_pos {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k)
    (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0) : 0 < damping ħ k Γ Δ s := by
  have he : damping ħ k Γ Δ s =
      8 * ħ * k ^ 2 * s * (-Δ / Γ) / (1 + 6 * s + 4 * (Δ / Γ) ^ 2) ^ 2 := by
    unfold damping
    ring
  rw [he]
  have := neg_pos.mpr hΔ
  positivity

/-- Axial stiffness for magnetic moment `μ` and field gradient `b`. -/
def stiffness (ħ k Γ Δ s μ b : ℝ) : ℝ := damping ħ k Γ Δ s * μ * b / (ħ * k)

/-- For any continuous common saturation the small-shift response depends
only on its central value. -/
theorem excess_deriv {B : ℝ → ℝ} (hB : ∀ t, 0 ≤ B t) (hc : ContinuousAt B 0)
    (d s a : ℝ) :
    HasDerivAt (fun t => excess d s (a * t) (B t))
      (8 * d * s * a / (1 + B 0 + 4 * d ^ 2) ^ 2) 0 := by
  have hp : ContinuousAt (fun t => pair d (a * t) (B t)) 0 := by
    unfold pair line
    fun_prop
  have hn := (pair_pos (hB 0) d (a * 0)).ne'
  have ht : Tendsto (fun t => 8 * d * s * a / pair d (a * t) (B t))
      (𝓝[≠] 0) (𝓝 (8 * d * s * a / pair d (a * 0) (B 0))) :=
    (tendsto_const_nhds.div hp.tendsto hn).mono_left nhdsWithin_le_nhds
  rw [show (1 + B 0 + 4 * d ^ 2) ^ 2 = pair d (a * 0) (B 0) by simp [pair, line, sq]]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  rw [zero_add, excess_eq (hB _), excess_eq (hB _), smul_eq_mul]
  simp only [mul_zero, zero_div, sub_zero]
  field_simp

private theorem shared_cont {s : ℝ} (hs : 0 ≤ s) {u w : ℝ → ℝ}
    (hu : ContinuousAt u 0) (hw : ContinuousAt w 0) :
    ContinuousAt (fun t => shared s (u t) (w t)) 0 := by
  have aux (a : ℝ) {x : ℝ → ℝ} (hx : ContinuousAt x 0) :
      ContinuousAt (fun t => part s a (x t)) 0 := by
    exact continuousAt_const.div (continuousAt_const.add
      ((continuousAt_const.mul (hx.pow 2)).div_const _)) (show 1 + 4 * (x 0) ^ 2 / (1 + 3 * s) ≠ 0 by positivity)
  exact (((continuousAt_const.add (aux s (continuousAt_const.mul hu))).add
    (aux s (hu.sub hw))).add (aux (2 * s) hu)).add (aux s (hu.add hw))

/-- Along a line of positions `t z` and velocities `t v`, friction and
the restoring force add to first order at the centre. -/
theorem axial_deriv {ħ k Γ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 ≤ s) (Δ μ b z v : ℝ) :
    let w := μ * b * z / (ħ * Γ)
    let u := k * v / Γ + w
    HasDerivAt (fun t => axial ħ k Γ Δ s (u * t) (w * t))
      (-damping ħ k Γ Δ s * v - stiffness ħ k Γ Δ s μ b * z) 0 := by
  intro w u
  have hc : ContinuousAt (fun t => shared s (u * t) (w * t)) 0 := by
    exact shared_cont hs (continuousAt_const.mul continuousAt_id) (continuousAt_const.mul continuousAt_id)
  have h := (excess_deriv (fun t => shared_nonneg hs (u * t) (w * t)) hc
    (Δ / Γ) s u).const_mul (ħ * k * Γ)
  refine h.congr_deriv ?_
  simp only [mul_zero, shared_zero]
  unfold stiffness damping u w
  field_simp
  ring

/-- At the centre the velocity derivative is minus the friction coefficient. -/
theorem force_deriv {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ : ℝ) :
    HasDerivAt (force ħ k Γ Δ s) (-damping ħ k Γ Δ s) 0 := by
  have hc : ContinuousAt (fun t => shared s (k / Γ * t) 0) 0 := by
    exact shared_cont hs (continuousAt_const.mul continuousAt_id) continuousAt_const
  have h := (excess_deriv (fun t => shared_nonneg hs (k / Γ * t) 0) hc
    (Δ / Γ) s (k / Γ)).const_mul (ħ * k * Γ)
  rw [show force ħ k Γ Δ s = fun t => axial ħ k Γ Δ s (k / Γ * t) 0 by
    ext t
    rw [force, div_mul_eq_mul_div]]
  refine h.congr_deriv ?_
  simp only [mul_zero, shared_zero]
  unfold damping
  field_simp

end
end PhyslibColdAtoms.Doppler
