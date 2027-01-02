/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.DopplerLimit
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom
import PhyslibQuantumMechanics.AtomicPhysics.Transient

/-!
# From the radiative jump to pressure and recoil

## Overview

For a plane wave, one absorbed photon transfers momentum ħk. Under the
two-level rate model the steady force is the stationary jump rate times
this momentum. Switching on the drive from the ground state gives a
finite correction to the time integral of this rate.

For six equal beams at the centre and zero velocity, their total
saturation is the sum of the six single-beam values. The resulting rate
is exactly that of a two-level drive with the same total saturation.

## Key results

* `pressure_jump` and `pressure_limit` give the stationary push and its
  approach for an arbitrary initial state in the rotating frame.
* `axial_jump` writes the moving-atom rate model as a weighted difference
  of jump rates at the two shifted detunings.
* `transient_bound` controls the error of the integrated rate prediction.
* `impulse_eq` adds the change of excitation to count net absorption.
* `diffusion_jump` and `temperature_jump` give the axial heating rate and
  energy balance directly in terms of the stationary jump.

## Hypotheses

The radiation model uses a fixed two-level atom with a single Markovian
decay channel. Pressure assumes zero mean recoil on emission. During
a transient the rate counts completed decays. Changes in the excitation
of the atom also matter for the actual absorption impulse. The six-beam
identification is for the rate at rest in the shared-saturation model.
It does not derive six coherent drives from one Hamiltonian. For the
temperature use the linear friction and isotropic recoil assumptions
of `DopplerLimit`.
-/

namespace PhyslibColdAtoms.Doppler

open PhyslibQuantumMechanics.AtomicPhysics Filter Topology
open scoped ComplexOrder
noncomputable section

variable {Γ Δ Ω s ħ k : ℝ}

/-- One momentum ħk per completed scattering cycle recovers the stationary pressure. -/
theorem pressure_jump (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ) :
    pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2) =
      ħ * k * jumpRate Γ (stationary Γ Δ Ω) := by
  rw [pressure, rate_rabi Γ Δ Ω hΓ, stationary_rate hΓ]

/-- The force inferred from the decay rate tends to the stationary pressure. -/
theorem pressure_limit (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ) {ρ : Mat}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    Tendsto (fun t => ħ * k * jumpRate Γ (propagate Γ Δ Ω t ρ)) atTop
      (𝓝 (pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2))) := by
  rw [pressure_jump hΓ, jumpRate_eq hΓ.le, population, stationary_ee, Complex.ofReal_re]
  exact (jump_rate_limit hΓ Δ Ω hρ.isHermitian h1).const_mul _

/-- The integrated decay rate from the ground state has a bounded switch-on transient. -/
theorem transient_bound (hΓ : 0 < Γ) (Δ Ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    |(∫ t in (0 : ℝ)..T, jumpRate Γ (propagate Γ Δ Ω t ground) -
        rate Γ Δ (2 * (Ω / Γ) ^ 2)) - PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω| ≤
      Real.exp (-(Γ * T) / 2) / 2 := by
  have h := bloch_evolve hΓ.le Δ Ω ground_posSemidef.isHermitian (density_trace 0 0 0)
  have hs : rate Γ Δ (2 * (Ω / Γ) ^ 2) = scattering Γ Δ Ω := by
    rw [rate_rabi Γ Δ Ω hΓ, scattering, excitation, width, mul_div_assoc]
  simp only [hs, jumpRate_eq hΓ.le]
  apply h.ground_excess_bound hΓ _ _ _ hT <;> simp [xCoord, yCoord, population, ground_eq]

/-- In the shared-saturation approximation evaluate two stationary
two-level atoms at opposite shifts, both with the same effective drive.
Only the fraction s / B of each total rate belongs to the axial beam. -/
theorem axial_jump (hΓ : 0 < Γ) (hs : 0 < s) (ħ k Δ u w : ℝ) :
    let B := shared s u w
    let Ω := Γ * Real.sqrt (B / 2)
    axial ħ k Γ Δ s u w = ħ * k * (s / B) *
      (jumpRate Γ (stationary Γ (Δ - Γ * u) Ω) -
       jumpRate Γ (stationary Γ (Δ + Γ * u) Ω)) := by
  intro B Ω
  have hΩ : shared s u w = 2 * (Ω / Γ) ^ 2 :=
    rabi_of_saturation hΓ (shared_nonneg hs.le u w)
  rw [axial_eq, axialRate_rabi Γ Δ s u w Ω hΓ hs hΩ,
    axialRate_rabi Γ Δ s (-u) (-w) Ω hΓ hs ((shared_neg s u w).trans hΩ),
    shared_neg, mul_neg, sub_neg_eq_add, stationary_rate hΓ, stationary_rate hΓ]
  unfold B
  ring

/-- A real Rabi frequency realising the sum of the six beam saturations. -/
def effectiveDrive (Γ s : ℝ) := Γ * Real.sqrt (3 * s)

/-- The effective Rabi frequency gives exactly six times one beam’s saturation. -/
theorem effective_saturation (hΓ : 0 < Γ) (hs : 0 ≤ s) :
    6 * s = 2 * (effectiveDrive Γ s / Γ) ^ 2 := by
  rw [effectiveDrive, mul_div_cancel_left₀ _ hΓ.ne', Real.sq_sqrt (by positivity)]
  ring

/-- All six beams together scatter at the two-level rate at the centre. -/
theorem rest_jump (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ : ℝ) :
    6 * restRate Γ Δ s = jumpRate Γ (stationary Γ Δ (effectiveDrive Γ s)) := by
  rw [six_rates Γ Δ _ s hΓ (effective_saturation hΓ hs), stationary_rate hΓ]

/-- Axial absorption and isotropic emission each supply one third of the
squared recoil momentum per scattered photon at rest. -/
theorem diffusion_jump (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ : ℝ) :
    diffusion ħ k Γ Δ s =
      2 / 3 * (ħ * k) ^ 2 * jumpRate Γ (stationary Γ Δ (effectiveDrive Γ s)) := by
  rw [diffusion_eq, ← rest_jump hΓ hs]
  ring

/-- The rate needed to maintain a given axial energy is fixed by friction. -/
theorem temperature_jump (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 < s) (hΔ : Δ < 0) :
    energy ħ Γ Δ s = (ħ * k) ^ 2 * jumpRate Γ (stationary Γ Δ (effectiveDrive Γ s)) /
      (3 * damping ħ k Γ Δ s) := by
  have hd := damping_pos hħ hk hΓ hs hΔ
  rw [eq_div_iff (by positivity)]
  have h := balance hΓ hs.le hΔ ħ k
  rw [diffusion_jump hΓ hs.le] at h
  linarith

/-- The net absorption rate is the drive part of the population derivative.
Assume a single travelling wave so every net absorption transfers ħk. -/
def driveForce (ħ k Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) :=
  ħ * k * (Ω * yCoord (propagate Γ Δ Ω t ρ) / 2)

/-- Net absorption equals completed decays plus the change in population. -/
theorem impulse_eq (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ) {ρ : Mat} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, driveForce ħ k Γ Δ Ω ρ t) =
    ħ * k * (population (propagate Γ Δ Ω T ρ) - population ρ +
      ∫ t in (0 : ℝ)..T, jumpRate Γ (propagate Γ Δ Ω t ρ)) := by
  have h := bloch_evolve hΓ.le Δ Ω hρ.isHermitian h1
  have hy : Continuous (fun t => yCoord (propagate Γ Δ Ω t ρ)) :=
    continuous_iff_continuousAt.mpr fun t => (h.dy t).continuousAt
  have hp : Continuous (fun t => population (propagate Γ Δ Ω t ρ)) :=
    continuous_iff_continuousAt.mpr fun t => (h.dp t).continuousAt
  have hi : IntervalIntegrable (fun t => Ω * yCoord (propagate Γ Δ Ω t ρ) / 2)
      MeasureTheory.volume 0 T := ((continuous_const.mul hy).div_const _).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => Γ * population (propagate Γ Δ Ω t ρ))
      MeasureTheory.volume 0 T := (continuous_const.mul hp).intervalIntegrable _ _
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.dp t) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, propagate_zero] at d
  simp only [driveForce, intervalIntegral.integral_const_mul (ħ * k),
    jumpRate_eq hΓ.le]
  rw [← d, sub_add_cancel]

/-- Mean radiation force after switch-on converges to the steady pressure. -/
theorem driveForce_limit (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ) {ρ : Mat}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    Tendsto (driveForce ħ k Γ Δ Ω ρ) atTop (𝓝 (pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2))) := by
  have h := ((bloch_evolve hΓ.le Δ Ω hρ.isHermitian h1).relaxes hΓ).2.1
  rw [pressure_jump hΓ, jumpRate_eq hΓ.le, population, stationary_ee, Complex.ofReal_re,
    ← sub_eq_zero.mp (equilibrium_eq hΓ Δ Ω).2.2]
  exact ((h.const_mul Ω).div_const 2).const_mul (ħ * k)

end
end PhyslibColdAtoms.Doppler
