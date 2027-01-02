/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.Doppler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Recoil and the Doppler limit

## Overview

Measure the component of momentum along one pair of beams. Absorbing a
photon adds `ħk` times the incident direction cosine. Assume the emitted
photon has the same momentum magnitude and an isotropic direction, so
its direction cosine is uniform on `[-1,1]`. Squaring the new momentum
and integrating separates the work of the force from recoil heating.

In the slow-atom approximation take linear friction and freeze the
diffusion at zero velocity. The friction removes `2α⟨p²⟩/m` per unit
time. Equating the two rates gives the energy `k_B T = ⟨p²⟩/m` of
the balance. The detuning penalty is exactly a square divided by
twice the red detuning magnitude.

## Key results

* `moment_change` accounts for both axial beams and transverse light.
* `diffusion_eq` gives the contribution of all six beams at rest.
* `balance` and `balance_iff` give the stationary energy.
* `relaxation_eq` gives exponential cooling or heating from any initial
  energy in the linear model.
* `energy_gap` and `optimal_iff` quantify the unique red optimum.
* `above_limit` and `faint_light` give a strict bound at positive
  intensity and its limit as the beams fade.

## Hypotheses

Treat scattering cycles as independent photon kicks, with no other noise
or damping. The per-beam saturation is `s`, the linewidth `Γ` is positive
and the detuning `Δ` is laser frequency minus atomic frequency. The
temperature calculation assumes six equal beams at the centre and the
linear friction model. A solution at the minimum for `s > 0` need not
describe the whole velocity distribution. At zero light there is
neither cooling nor heating.
-/

namespace PhyslibColdAtoms.Doppler

open Real Filter Topology
noncomputable section

/-- Change in the squared axial momentum per cycle, averaged over an
isotropic emitted direction. `q` is photon momentum, `a` the cosine of
the incident direction and `p` the initial atomic momentum. -/
def kick (q a p : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (-1 : ℝ)..1, (p + q * (a - x)) ^ 2 - p ^ 2

/-- The emitted photon contributes one third of its squared momentum. -/
theorem kick_eq (q a p : ℝ) :
    kick q a p = 2 * p * q * a + q ^ 2 * (a ^ 2 + 1 / 3) := by
  let A := (p + q * a) ^ 2 - p ^ 2
  let B := -2 * q * (p + q * a)
  have he : (fun x : ℝ => (p + q * (a - x)) ^ 2 - p ^ 2) =
      fun x => A + B * x + q ^ 2 * x ^ 2 := by
    ext x
    unfold A B
    ring
  have h₁ : Continuous (fun x : ℝ => A + B * x) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => q ^ 2 * x ^ 2) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => B * x) := by fun_prop
  rw [kick, he, intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _), intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
  unfold A B
  norm_num
  ring

/-- At fixed momentum the first term is twice momentum times force. The
remaining two terms come from axial absorption and all emission events.
`R₁` and `R₂` are the axial rates and `Rₜ` sums the transverse rates. -/
theorem moment_change (q p R₁ R₂ Rₜ : ℝ) :
    R₁ * kick q 1 p + R₂ * kick q (-1) p + Rₜ * kick q 0 p =
      2 * p * (q * (R₁ - R₂)) + q ^ 2 * (R₁ + R₂ + (R₁ + R₂ + Rₜ) / 3) := by
  simp only [kick_eq]
  ring

/-- Growth rate of mean squared momentum due to recoil, evaluated at
rest. This convention is twice the diffusion coefficient in an equation
with term `D ∂²f/∂p²`. -/
def diffusion (ħ k Γ Δ s : ℝ) : ℝ :=
  restRate Γ Δ s * kick (ħ * k) 1 0 + restRate Γ Δ s * kick (ħ * k) (-1) 0 +
    4 * restRate Γ Δ s * kick (ħ * k) 0 0

/-- Equal axial absorption and emission contributions in six beams. -/
theorem diffusion_eq (ħ k Γ Δ s : ℝ) :
    diffusion ħ k Γ Δ s = 4 * (ħ * k) ^ 2 * restRate Γ Δ s := by
  rw [diffusion, moment_change]
  ring

/-- Equilibrium value of `⟨p²⟩/m` for a red beam pair in six-beam molasses. -/
def energy (ħ Γ Δ s : ℝ) : ℝ :=
  ħ * Γ * (1 + 6 * s + 4 * (Δ / Γ) ^ 2) / (-8 * (Δ / Γ))

/-- Recoil and friction balance at the Doppler temperature. -/
theorem balance {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) (ħ k : ℝ) :
    diffusion ħ k Γ Δ s = 2 * damping ħ k Γ Δ s * energy ħ Γ Δ s := by
  rw [diffusion_eq, restRate, rate, damping, energy]
  have := hΔ.ne
  field_simp
  ring

/-- Positive brightness and red detuning fix the equilibrium energy uniquely. -/
theorem balance_iff {ħ k Γ Δ s : ℝ} (hħ : 0 < ħ) (hk : 0 < k)
    (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0) (E : ℝ) :
    diffusion ħ k Γ Δ s = 2 * damping ħ k Γ Δ s * E ↔ E = energy ħ Γ Δ s := by
  have h := damping_pos hħ hk hΓ hs hΔ
  rw [balance hΓ hs.le hΔ, mul_right_inj' (by positivity : 2 * damping ħ k Γ Δ s ≠ 0), eq_comm]

/-- With the light off, energy balance alone fixes no temperature. -/
theorem no_light (ħ k Γ Δ : ℝ) :
    diffusion ħ k Γ Δ 0 = 0 ∧ damping ħ k Γ Δ 0 = 0 := by
  simp [diffusion_eq, restRate, rate, damping]

/-- Detuning that minimises the equilibrium energy at given intensity. -/
def bestDetuning (Γ s : ℝ) : ℝ := -Γ * √(1 + 6 * s) / 2

/-- Minimum equilibrium energy for a positive saturation, continued to
zero saturation by its faint-light limit. -/
def minimumEnergy (ħ Γ s : ℝ) : ℝ := ħ * Γ * √(1 + 6 * s) / 2

/-- The temperature-minimising detuning lies on the red side of the line. -/
theorem best_red {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) : bestDetuning Γ s < 0 := by
  rw [bestDetuning, neg_mul, neg_div, neg_neg_iff_pos]
  positivity

/-- Exact excess over the optimum for any red detuning. -/
theorem energy_gap {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) (ħ : ℝ) :
    energy ħ Γ Δ s - minimumEnergy ħ Γ s =
      ħ * (Δ - bestDetuning Γ s) ^ 2 / (-2 * Δ) := by
  rw [energy, minimumEnergy, bestDetuning]
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + 6 * s)
  have := hΔ.ne
  field_simp
  nlinarith [congrArg (fun x => ħ * Γ ^ 2 * x) h]

/-- At any other red detuning the equilibrium energy is higher. -/
theorem minimum_le {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) :
    minimumEnergy ħ Γ s ≤ energy ħ Γ Δ s := by
  rw [← sub_nonneg, energy_gap hΓ hs hΔ]
  exact div_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hΔ.le)

/-- Among red detunings, the minimum occurs at exactly one setting. -/
theorem optimal_iff {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0) :
    energy ħ Γ Δ s = minimumEnergy ħ Γ s ↔ Δ = bestDetuning Γ s := by
  rw [← sub_eq_zero, energy_gap hΓ hs hΔ]
  simp [div_eq_zero_iff, hΔ.ne, hħ.ne', sub_eq_zero]

/-- The minimum is attained by the displayed red detuning. -/
theorem at_best {ħ Γ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 ≤ s) :
    energy ħ Γ (bestDetuning Γ s) s = minimumEnergy ħ Γ s :=
  (optimal_iff hħ hΓ hs (best_red hΓ hs)).mpr rfl

/-- Every strictly positive intensity lies above the faint-light limit. -/
theorem above_limit {ħ Γ Δ s : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0) :
    ħ * Γ / 2 < energy ħ Γ Δ s := by
  apply lt_of_lt_of_le _ (minimum_le hħ hΓ hs.le hΔ)
  have h : 1 < √(1 + 6 * s) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  unfold minimumEnergy
  linarith [mul_lt_mul_of_pos_left h (show 0 < ħ * Γ by positivity)]

/-- The best attainable balance approaches `ħΓ/2` as the beams fade. -/
theorem faint_light {ħ Γ : ℝ} (hħ : 0 < ħ) (hΓ : 0 < Γ) :
    Tendsto (fun s => energy ħ Γ (bestDetuning Γ s) s) (𝓝[>] 0) (𝓝 (ħ * Γ / 2)) := by
  have h : ContinuousAt (minimumEnergy ħ Γ) 0 := by
    unfold minimumEnergy
    fun_prop
  have ht := (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  rw [show minimumEnergy ħ Γ 0 = ħ * Γ / 2 by simp [minimumEnergy]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (at_best hħ hΓ (show 0 < s from hs).le).symm

/-- Solution of the second-moment equation. Here `E₀` is the initial
value of `⟨p²⟩/m`. -/
def relaxation (ħ k Γ Δ s m E₀ t : ℝ) : ℝ :=
  energy ħ Γ Δ s + (E₀ - energy ħ Γ Δ s) * exp (-(2 * damping ħ k Γ Δ s / m) * t)

/-- The relaxation curve starts at the specified initial energy. -/
@[simp] theorem relaxation_zero (ħ k Γ Δ s m E₀ : ℝ) :
    relaxation ħ k Γ Δ s m E₀ 0 = E₀ := by simp [relaxation]

/-- The displayed trajectory solves the linear second-moment equation. -/
theorem relaxation_deriv {Γ Δ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0)
    (ħ k m E₀ t : ℝ) :
    HasDerivAt (relaxation ħ k Γ Δ s m E₀)
      ((diffusion ħ k Γ Δ s - 2 * damping ħ k Γ Δ s * relaxation ħ k Γ Δ s m E₀ t) / m) t := by
  let α := damping ħ k Γ Δ s
  let E := energy ħ Γ Δ s
  have h := (((hasDerivAt_id t).const_mul (-(2 * α / m))).exp.const_mul (E₀ - E)).const_add E
  refine h.congr_deriv ?_
  rw [balance hΓ hs hΔ]
  simp only [id, mul_one]
  unfold relaxation α E
  ring

/-- Every trajectory obeying the linear balance law at nonnegative times
has this exponential form. -/
theorem relaxation_eq {ħ k Γ Δ s m : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (hΔ : Δ < 0)
    {Y : ℝ → ℝ} (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y
      ((diffusion ħ k Γ Δ s - 2 * damping ħ k Γ Δ s * Y t) / m) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = relaxation ħ k Γ Δ s m (Y 0) t := by
  let a := 2 * damping ħ k Γ Δ s / m
  let E := energy ħ Γ Δ s
  let f := fun x => (Y x - E) * exp (a * x)
  have hf (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt f 0 (Set.Ici 0) x := by
    have h := ((hY x hx).sub_const E).mul
      (((hasDerivAt_id x).const_mul a).exp.hasDerivWithinAt (s := Set.Ici 0))
    refine h.congr_deriv ?_
    rw [balance hΓ hs hΔ]
    simp only [id, mul_one]
    unfold a E
    ring
  have hd : DifferentiableOn ℝ f (Set.Ici 0) := fun x hx => (hf x hx).differentiableWithinAt
  have hz (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      fderivWithin ℝ f (Set.Ici 0) x = 0 := by
    rw [(hf x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)]
    simp
  have he := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hd hz (show t ∈ Set.Ici 0 from ht) (show (0 : ℝ) ∈ Set.Ici 0 by simp)
  change (Y t - E) * exp (a * t) = (Y 0 - E) * exp (a * 0) at he
  simp only [mul_zero, exp_zero, mul_one] at he
  change Y t = E + (Y 0 - E) * exp (-a * t)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← sub_eq_iff_eq_add', eq_div_iff (exp_pos _).ne']
  exact he

/-- Positive light and red detuning make the memory of the initial energy vanish. -/
theorem relaxation_tendsto {ħ k Γ Δ s m : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 < s) (hΔ : Δ < 0) (hm : 0 < m) (E₀ : ℝ) :
    Tendsto (relaxation ħ k Γ Δ s m E₀) atTop (𝓝 (energy ħ Γ Δ s)) := by
  have ha := damping_pos hħ hk hΓ hs hΔ
  have h : Tendsto (fun t : ℝ => exp (-(2 * damping ħ k Γ Δ s / m) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)))
  change Tendsto (fun t => energy ħ Γ Δ s + (E₀ - energy ħ Γ Δ s) * exp (-(2 * damping ħ k Γ Δ s / m) * t)) atTop _
  simpa only [mul_zero, add_zero] using (h.const_mul (E₀ - energy ħ Γ Δ s)).const_add (energy ħ Γ Δ s)

end
end PhyslibColdAtoms.Doppler
