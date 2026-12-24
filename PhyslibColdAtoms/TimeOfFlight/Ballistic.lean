/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Moments.Variance
import PhyslibColdAtoms.TimeOfFlight.Rescale
import PhyslibColdAtoms.Trap.Levels

/-!
# Classical atoms in flight

## Overview

Atoms that do not collide move as `x(t) = X + U t + ½ a t²`, with the position `X` and the velocity `U`
at the release random.

## Key results

* `mean_flight`, `variance_flight`, `variance_flight_of_uncorrelated` : the mean falls as `½ a t²`, and
  `Var x(t) = Var X + 2t Cov(X,U) + t² Var U`, whatever the distribution. `variance_two_times` : two
  pictures give `Var U`, which is `k_BT/m` for a thermal cloud, and the size at the release drops out.
* `velocity_error` : for any average of a function with slope at most `K`, the picture `x(t)/t` gives the
  velocity distribution up to `K E|X|/t`.
* `cloudDensity_eq` : for **any** distribution that depends only on the energy in a harmonic trap, the
  released density only changes its scale, by `√(1 + ωᵢ²t²)` along axis `i`, while it falls. This holds
  for the Maxwell-Boltzmann distribution and for the semiclassical Bose and Fermi gases, where the
  number of atoms per phase space cell is a function of the energy.
* `thermal_density` : a thermal cloud is Gaussian at all times, with
  `σᵢ² = (k_BT/m)(1/ωᵢ² + t²)`; `tendsto_thermal_ratio` : it ends up round.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## A. Any distribution of positions and velocities -/

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X U : Ω → ℝ}

/-- The mean position falls freely. -/
theorem mean_flight (hX : Integrable X P) (hU : Integrable U P) (a t : ℝ) :
    ∫ s, (X s + t * U s + a * t ^ 2 / 2) ∂P = ∫ s, X s ∂P + t * ∫ s, U s ∂P + a * t ^ 2 / 2 := by
  rw [integral_add (f := fun s => X s + t * U s) (hX.add (hU.const_mul t)) (integrable_const _),
    integral_add hX (hU.const_mul t), integral_const_mul]
  simp

/-- **The width of a cloud in flight**: `Var x(t) = Var X + 2t Cov(X,U) + t² Var U`. -/
theorem variance_flight (hX : MemLp X 2 P) (hU : MemLp U 2 P) (a t : ℝ) :
    Var[fun s => X s + t * U s + a * t ^ 2 / 2; P] =
      Var[X; P] + 2 * t * cov[X, U; P] + t ^ 2 * Var[U; P] := by
  have h : MemLp (fun s => t * U s) 2 P := hU.const_mul t
  rw [variance_add_const (X := fun s => X s + t * U s) (hX.add h).aestronglyMeasurable, variance_fun_add hX h,
    covariance_const_mul_right, variance_const_mul]
  ring

/-- Without correlation between position and velocity, `σ(t)² = σ(0)² + σ_v² t²`. -/
theorem variance_flight_of_uncorrelated (hX : MemLp X 2 P) (hU : MemLp U 2 P) (h0 : cov[X, U; P] = 0)
    (a t : ℝ) :
    Var[fun s => X s + t * U s + a * t ^ 2 / 2; P] = Var[X; P] + t ^ 2 * Var[U; P] := by
  rw [variance_flight hX hU, h0]; ring

/-- **Two pictures give the spread of velocities**, without knowing the size of the source:
`σ(t₂)² - σ(t₁)² = σ_v² (t₂² - t₁²)`. -/
theorem variance_two_times (hX : MemLp X 2 P) (hU : MemLp U 2 P) (h0 : cov[X, U; P] = 0)
    (a t₁ t₂ : ℝ) :
    Var[fun s => X s + t₂ * U s + a * t₂ ^ 2 / 2; P] - Var[fun s => X s + t₁ * U s + a * t₁ ^ 2 / 2; P] =
      (t₂ ^ 2 - t₁ ^ 2) * Var[U; P] := by
  rw [variance_flight_of_uncorrelated hX hU h0, variance_flight_of_uncorrelated hX hU h0]; ring

end Random

/-- **A long flight shows the velocities.** Let `f` have slope at most `K`. Its average over
`x(t)/t = U + X/t` differs from its average over the velocities by at most `K E|X|/t`. This holds in any
number of dimensions and with any correlation between `X` and `U`. -/
theorem velocity_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X U : Ω → E} {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hX : Integrable X P) (hU : AEStronglyMeasurable U P) (hfU : Integrable (fun s => f (U s)) P)
    {t : ℝ} (ht : 0 < t) :
    |∫ s, f (t⁻¹ • (X s + t • U s)) ∂P - ∫ s, f (U s) ∂P| ≤ K * (∫ s, ‖X s‖ ∂P) / t := by
  have hb : ∀ s, ‖f (t⁻¹ • (X s + t • U s)) - f (U s)‖ ≤ K / t * ‖X s‖ := fun s => by
    refine (hf.norm_sub_le _ _).trans (le_of_eq ?_)
    rw [smul_add, inv_smul_smul₀ ht.ne', add_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg ht.le]
    ring
  have hm : AEStronglyMeasurable (fun s => f (t⁻¹ • (X s + t • U s)) - f (U s)) P :=
    (hf.continuous.comp_aestronglyMeasurable
      ((hX.aestronglyMeasurable.add (hU.const_smul t)).const_smul t⁻¹)).sub hfU.aestronglyMeasurable
  have hd : Integrable (fun s => f (t⁻¹ • (X s + t • U s)) - f (U s)) P :=
    (hX.norm.const_mul (K / t : ℝ)).mono' hm (Eventually.of_forall hb)
  have hf' : Integrable (fun s => f (t⁻¹ • (X s + t • U s))) P :=
    (hd.add hfU).congr (Eventually.of_forall fun s => by simp)
  rw [← integral_sub hf' hfU, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hX.norm.const_mul (K / t : ℝ)) (Eventually.of_forall hb)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]; ring

/-! ## B. A cloud released from a harmonic trap -/

variable {d : ℕ} (T : HarmonicTrap d)

/-- The energy of a classical atom in the trap, `½ m ∑ (vᵢ² + ωᵢ² xᵢ²)`. -/
noncomputable def trapEnergy (x v : Fin d → ℝ) : ℝ := T.m / 2 * ∑ i, (v i ^ 2 + T.ω i ^ 2 * x i ^ 2)

/-- The density at `x` at time `t` of a cloud that had `F(E)` atoms per volume of phase space `dx dv`
in the trap and then fell freely with the acceleration `a`: an atom that is at `x` with starting velocity
`v` came from `x - v t - ½ a t²`. -/
noncomputable def cloudDensity (F : ℝ → ℝ) (a x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ v : Fin d → ℝ, F (trapEnergy T (fun i => x i - v i * t - a i * t ^ 2 / 2) v)

/-- **The released cloud keeps its shape**, for any distribution `F(E)`:
`n(x,t) = n₀(x₁/b₁, …)/(b₁ ⋯ b_d)` with `bᵢ = √(1 + ωᵢ²t²)`, seen from the falling frame. -/
theorem cloudDensity_eq (F : ℝ → ℝ) (a x : Fin d → ℝ) (t : ℝ) :
    cloudDensity T F a x t = (∏ i, growth (T.ω i) t)⁻¹ *
      cloudDensity T F 0 (fun i => (x i - a i * t ^ 2 / 2) / growth (T.ω i) t) 0 := by
  set y : Fin d → ℝ := fun i => x i - a i * t ^ 2 / 2 with hy
  have hg := fun i => growth_pos (T.ω i) t
  let G : (Fin d → ℝ) → ℝ := fun w => F (trapEnergy T (fun i => y i / growth (T.ω i) t) w)
  let s : Fin d → ℝ := fun i => T.ω i ^ 2 * t * y i / growth (T.ω i) t
  have e1 : cloudDensity T F 0 (fun i => y i / growth (T.ω i) t) 0 = ∫ w, G w := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [G]
  have e2 : ∀ v : Fin d → ℝ, F (trapEnergy T (fun i => x i - v i * t - a i * t ^ 2 / 2) v) =
      (fun w => G (w - s)) (fun i => v i / (growth (T.ω i) t)⁻¹) := fun v => by
    simp only [G, trapEnergy]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := growth_sq (T.ω i) t
    have hne := (hg i).ne'
    simp only [Pi.sub_apply, s]
    have h3 : x i - v i * t - a i * t ^ 2 / 2 = y i - v i * t := by simp only [hy]; ring
    rw [h3, div_inv_eq_mul]
    generalize growth (T.ω i) t = b at *
    field_simp
    rw [h2]
    ring
  rw [e1, cloudDensity]
  simp_rw [e2]
  rw [integral_rescale (fun i => inv_pos.2 (hg i)) fun w => G (w - s), integral_sub_right_eq_self,
    Finset.prod_inv_distrib]

/-- The number of atoms does not change in flight. -/
theorem atoms_cloud (F : ℝ → ℝ) (t : ℝ) :
    ∫ x, cloudDensity T F 0 x t = ∫ x, cloudDensity T F 0 x 0 := by
  simp_rw [cloudDensity_eq T F 0 _ t]
  simpa using integral_scaled (c := fun i => growth (T.ω i) t) (fun i => growth_pos (T.ω i) t) fun x => cloudDensity T F 0 x 0

/-- The mean square along axis `i` grows by `1 + ωᵢ²t²`. -/
theorem width_cloud (F : ℝ → ℝ) (t : ℝ) (i : Fin d) :
    ∫ x : Fin d → ℝ, x i ^ 2 * cloudDensity T F 0 x t =
      (1 + T.ω i ^ 2 * t ^ 2) * ∫ x, x i ^ 2 * cloudDensity T F 0 x 0 := by
  simp_rw [cloudDensity_eq T F 0 _ t]
  rw [← growth_sq]
  simpa using integral_sq_scaled (c := fun i => growth (T.ω i) t) (fun i => growth_pos (T.ω i) t)
    (fun x => cloudDensity T F 0 x 0) i

/-- The square of the width of a thermal cloud, `σ² = (k_BT/m)(1/ω² + t²)`. -/
noncomputable def thermalWidthSq (kT m ω t : ℝ) : ℝ := kT / m * (1 / ω ^ 2 + t ^ 2)

/-- **A thermal cloud in flight**: with the Maxwell-Boltzmann distribution `C e^{-E/k_BT}` the density is
a Gaussian at every time, centred on `½ a t²`, with `σᵢ(t)² = (k_BT/m)(1/ωᵢ² + t²)`. -/
theorem thermal_density {kT : ℝ} (hT : 0 < kT) (C : ℝ) (a x : Fin d → ℝ) (t : ℝ) :
    cloudDensity T (fun E => C * Real.exp (-(E / kT))) a x t =
      cloudDensity T (fun E => C * Real.exp (-(E / kT))) a (fun i => a i * t ^ 2 / 2) t *
        Real.exp (-∑ i, (x i - a i * t ^ 2 / 2) ^ 2 / (2 * thermalWidthSq kT T.m (T.ω i) t)) := by
  have hm := T.hm
  rw [cloudDensity_eq, cloudDensity_eq T _ a (fun i => a i * t ^ 2 / 2), mul_assoc]
  congr 1
  rw [cloudDensity, cloudDensity, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [mul_zero, sub_zero, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, trapEnergy, add_zero, Pi.zero_apply]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [Finset.sum_add_distrib, mul_add, add_div, neg_add]
  congr 2
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hω := (T.hω i).ne'
  have h2 := growth_sq (T.ω i) t
  have hw : thermalWidthSq kT T.m (T.ω i) t = kT / T.m * (growth (T.ω i) t ^ 2 / T.ω i ^ 2) := by
    rw [thermalWidthSq, h2]; field_simp
  have := (growth_pos (T.ω i) t).ne'
  rw [hw]
  field_simp

/-- **A thermal cloud ends up round**: the ratio of its widths along two axes tends to one. A condensate
does not (`IsScaling.limit_ratio`). -/
theorem tendsto_thermal_ratio {kT : ℝ} (hT : 0 < kT) (i j : Fin d) :
    Tendsto (fun t => √(thermalWidthSq kT T.m (T.ω i) t) / √(thermalWidthSq kT T.m (T.ω j) t)) atTop
      (𝓝 1) := by
  have hm := T.hm
  have e : ∀ (k : Fin d) (t : ℝ), √(thermalWidthSq kT T.m (T.ω k) t) =
      √(kT / T.m) * (growth (T.ω k) t / T.ω k) := fun k t => by
    have hω := T.hω k
    rw [← Real.sqrt_sq (div_pos (growth_pos (T.ω k) t) hω).le, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [thermalWidthSq, div_pow, growth_sq]; field_simp
  refine (tendsto_growth_ratio (T.hω i) (T.hω j)).congr fun t => ?_
  have hs : √(kT / T.m) ≠ 0 := (Real.sqrt_pos.2 (div_pos hT hm)).ne'
  rw [e, e, mul_div_mul_left _ _ hs]

end PhyslibColdAtoms.TimeOfFlight
