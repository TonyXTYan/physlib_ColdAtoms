/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PhyslibColdAtoms.Condensate.Bogoliubov

/-!
# The core of a vortex

## Overview

A vortex with `d` quanta of circulation in a uniform condensate is the state
`ψ = √n₀ f(r/ξ) e^{idθ}`, with the healing length `ξ = ħ/√(m g n₀)`. The Gross-Pitaevskii equation
turns into an ordinary equation for the profile `f`,

  `f'' + f'/r - d² f/r² + 2 (1 - f²) f = 0`,  `f(0) = 0`,  `f → 1` far away.

The profile has no closed form. The integral over its core has one:

  `∫ (1 - f²)² d²r = π d²`, in units of `ξ²`.

It holds because the function `d²f² + r²(1 - f²)² - (r f')²` has the derivative `2r(1 - f²)²`.
Physically it fixes the interaction energy of the core, `½g ∫ (|ψ|² - n₀)² = d² π n₀ ħ²/(2m)`.

## Key results

* `hasDerivAt_balance` : the derivative just named.
* `IsVortexProfile.integral_core` : `∫₀^∞ r (1 - f²)² dr = d²/2`, and the integral converges.
* `IsVortexProfile.integral_core_plane` : `∫ (1 - f²)² d²r = π d²` over the plane.
* `IsVortexProfile.interaction_energy` : the same in physical units.

## What is assumed

That a profile exists, with the behaviour at the centre and far away that `IsVortexProfile` lists.

## References

* H. Brezis, F. Merle, T. Rivière, *Quantization effects for -Δu = u(1 - |u|²) in ℝ²*,
  Arch. Rational Mech. Anal. 126, 35 (1994). Their lengths are `√2` times shorter.
* C. J. Pethick, H. Smith, *Bose-Einstein Condensation in Dilute Gases*, chapter on vortices.
-/

namespace PhyslibColdAtoms.VortexCore

open MeasureTheory Set Filter Topology Real Constants

/-- The radial profile `f` of a vortex with `d` quanta, with the slope `f'`; lengths in units of the
healing length `ħ/√(m g n₀)`. The equation is written for `r f'`. -/
structure IsVortexProfile (d : ℝ) (f f' : ℝ → ℝ) : Prop where
  /-- `f'` is the slope of `f`. -/
  slope : ∀ r, 0 < r → HasDerivAt f (f' r) r
  /-- `(r f')' = d² f/r - 2 r (1 - f²) f`. -/
  equation : ∀ r, 0 < r →
    HasDerivAt (fun r => r * f' r) (d ^ 2 * f r / r - 2 * r * (1 - f r ^ 2) * f r) r
  /-- No atoms at the centre. -/
  centre : f 0 = 0
  /-- The profile is continuous at the centre. -/
  centre_cont : ContinuousWithinAt f (Ici 0) 0
  /-- `r f' → 0` at the centre. -/
  centre_slope : ContinuousWithinAt (fun r => r * f' r) (Ici 0) 0
  /-- Far away the density is that of the uniform gas, with an error smaller than `1/r`. -/
  far : Tendsto (fun r => r * (1 - f r ^ 2)) atTop (𝓝 0)
  /-- `r f' → 0` far away. -/
  far_slope : Tendsto (fun r => r * f' r) atTop (𝓝 0)

/-- The function whose growth is the integral over the core. -/
noncomputable def balance (d : ℝ) (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  d ^ 2 * f r ^ 2 + (r * (1 - f r ^ 2)) ^ 2 - (r * f' r) ^ 2

variable {d : ℝ} {f f' : ℝ → ℝ}

/-- **The terms with the slope cancel**, and only the integrand of the core is left. -/
theorem hasDerivAt_balance (h : IsVortexProfile d f f') {r : ℝ} (hr : 0 < r) :
    HasDerivAt (balance d f f') (2 * (r * (1 - f r ^ 2) ^ 2)) r := by
  have h1 := h.slope r hr
  have h2 := h.equation r hr
  have h3 := (((h1.pow 2).const_mul (d ^ 2)).add
    (((hasDerivAt_id r).mul ((h1.pow 2).const_sub 1)).pow 2)).sub (h2.pow 2)
  refine h3.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

namespace IsVortexProfile

theorem continuousWithinAt_balance (h : IsVortexProfile d f f') :
    ContinuousWithinAt (balance d f f') (Ici 0) 0 :=
  ((((h.centre_cont.pow 2).const_mul (d ^ 2))).add
    ((continuousWithinAt_id.mul (continuousWithinAt_const.sub (h.centre_cont.pow 2))).pow 2)).sub
      (h.centre_slope.pow 2)

theorem balance_zero (h : IsVortexProfile d f f') : balance d f f' 0 = 0 := by
  simp [balance, h.centre]

/-- The density tends to that of the uniform gas. -/
theorem tendsto_density (h : IsVortexProfile d f f') : Tendsto (fun r => f r ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r => 1 - r⁻¹ * (r * (1 - f r ^ 2))) atTop (𝓝 (1 - 0 * 0)) :=
    (tendsto_inv_atTop_zero.mul h.far).const_sub 1
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  field_simp
  ring

theorem tendsto_balance (h : IsVortexProfile d f f') :
    Tendsto (balance d f f') atTop (𝓝 (d ^ 2)) := by
  have := ((h.tendsto_density.const_mul (d ^ 2)).add (h.far.pow 2)).sub (h.far_slope.pow 2)
  rw [show d ^ 2 * 1 + 0 ^ 2 - 0 ^ 2 = d ^ 2 by ring] at this
  exact this

theorem integrableOn_core (h : IsVortexProfile d f f') :
    IntegrableOn (fun r => r * (1 - f r ^ 2) ^ 2) (Ioi 0) := by
  have h1 := integrableOn_Ioi_deriv_of_nonneg h.continuousWithinAt_balance
    (fun r hr => hasDerivAt_balance h hr)
    (fun r hr => by have : (0 : ℝ) < r := hr; positivity) h.tendsto_balance
  have h2 : IntegrableOn (fun r => 1 / 2 * (2 * (r * (1 - f r ^ 2) ^ 2))) (Ioi 0) := h1.const_mul _
  exact h2.congr_fun (fun r _ => by simp only; ring) measurableSet_Ioi

/-- **The integral over the core**, without knowing the profile. -/
theorem integral_core (h : IsVortexProfile d f f') :
    ∫ r in Ioi (0 : ℝ), r * (1 - f r ^ 2) ^ 2 = d ^ 2 / 2 := by
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg h.continuousWithinAt_balance
    (fun r hr => hasDerivAt_balance h hr)
    (fun r hr => by have : (0 : ℝ) < r := hr; positivity) h.tendsto_balance
  rw [integral_const_mul, h.balance_zero, sub_zero] at h1
  linarith

/-- **The same over the plane**: `∫ (1 - f²)² d²r = π d²`, in units of the healing length squared. -/
theorem integral_core_plane (h : IsVortexProfile d f f') :
    ∫ x : EuclideanSpace ℝ (Fin 2), (1 - f ‖x‖ ^ 2) ^ 2 = π * d ^ 2 := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (fun r => (1 - f r ^ 2) ^ 2)
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = π := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, pi_pos.le]
  rw [h1, h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, h.integral_core]
  ring

/-- **Interaction energy of the core**, `½g ∫ (|ψ|² - n₀)² = d² π n₀ ħ²/(2m)`, for the density
`n₀ f(r/ξ)²` with `ξ = ħ/√(m g n₀)`. -/
theorem interaction_energy (h : IsVortexProfile d f f') {m g n₀ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hn : 0 < n₀) :
    g / 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (n₀ * f (‖x‖ / (ℏ / √(m * g * n₀))) ^ 2 - n₀) ^ 2 =
      d ^ 2 * (π * n₀ * ℏ ^ 2 / (2 * m)) := by
  have hξ : 0 < ℏ / √(m * g * n₀) := div_pos ℏ_pos (sqrt_pos.2 (by positivity))
  set ξ := ℏ / √(m * g * n₀) with hdef
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), (n₀ * f (‖x‖ / ξ) ^ 2 - n₀) ^ 2 =
      n₀ ^ 2 * (fun y : EuclideanSpace ℝ (Fin 2) => (1 - f ‖y‖ ^ 2) ^ 2) (ξ⁻¹ • x) := fun x => by
    simp only [norm_smul, norm_inv, norm_eq_abs, abs_of_pos hξ, div_eq_inv_mul]
    ring
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : EuclideanSpace ℝ (Fin 2) => (1 - f ‖y‖ ^ 2) ^ 2) hξ.le, h.integral_core_plane]
  have h2 : ξ ^ 2 = ℏ ^ 2 / (m * g * n₀) := by
    rw [hdef, div_pow, sq_sqrt (by positivity)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, h2]
  field_simp

end IsVortexProfile

end PhyslibColdAtoms.VortexCore
