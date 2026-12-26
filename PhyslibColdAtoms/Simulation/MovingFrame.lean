/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.ParticleMoves

/-!
# Kinetic energy of a cloud in a moving frame

A simulated cloud can have particles of different masses, or one entry for each velocity bin.
In the latter case `m j` is the total mass in bin `j`. Empty bins have zero weight.

An observer moving at velocity `u` measures velocities `v j - u`. The momentum changes by
`-M u` and the kinetic energy by `-P·u + M‖u‖²/2`, where `P` is the laboratory momentum and
`M` the total mass. For `M > 0` the unique frame of least energy moves at `P/M`. These laws
use only the velocities at one instant and hold in any real inner product space.

For particles of unit mass, the rescaling in `ParticleMoves` takes the same energy from
the cloud in every frame.
-/

namespace PhyslibColdAtoms.Simulation

open Finset

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (s : Finset ι) (m : ι → ℝ) (v : ι → V)

/-- Kinetic energy measured by an observer with velocity `u`. -/
noncomputable def frameEnergy (u : V) : ℝ :=
  ∑ j ∈ s, m j * ‖v j - u‖ ^ 2 / 2

/-- Velocity of the centre of mass, for a cloud of nonzero total mass. -/
noncomputable def centreVelocity : V :=
  (∑ j ∈ s, m j)⁻¹ • ∑ j ∈ s, m j • v j

/-- The total momentum changes by `-M u`. -/
theorem momentum_in_frame (u : V) :
    ∑ j ∈ s, m j • (v j - u) = (∑ j ∈ s, m j • v j) - (∑ j ∈ s, m j) • u := by
  simp only [smul_sub, sum_sub_distrib, sum_smul]

/-- The Galilean transformation of kinetic energy with the momentum in the laboratory frame. -/
theorem energy_in_frame (u : V) :
    frameEnergy s m v u = frameEnergy s m v 0 - inner ℝ (∑ j ∈ s, m j • v j) u +
      (∑ j ∈ s, m j) * ‖u‖ ^ 2 / 2 := by
  unfold frameEnergy
  rw [sum_inner, sum_mul, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_zero, norm_sub_sq_real, real_inner_smul_left]
  ring

/-- For nonzero total mass, the centre of mass carries the whole laboratory momentum. -/
theorem momentum_eq_mass_smul_centreVelocity (hM : ∑ j ∈ s, m j ≠ 0) :
    ∑ j ∈ s, m j • v j = (∑ j ∈ s, m j) • centreVelocity s m v := by
  rw [centreVelocity, smul_smul, mul_inv_cancel₀ hM, one_smul]

/-- The excess energy over that in the centre-of-mass frame is exactly `M‖u - P/M‖²/2`
when the total mass is nonzero. -/
theorem energy_about_centre (hM : ∑ j ∈ s, m j ≠ 0) (u : V) :
    frameEnergy s m v u = frameEnergy s m v (centreVelocity s m v) +
      (∑ j ∈ s, m j) * ‖u - centreVelocity s m v‖ ^ 2 / 2 := by
  rw [energy_in_frame, energy_in_frame s m v (centreVelocity s m v),
    momentum_eq_mass_smul_centreVelocity s m v hM, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm u]
  ring

/-- For positive total mass, the centre-of-mass frame is the unique frame of least energy. -/
theorem frameEnergy_min_iff (hM : 0 < ∑ j ∈ s, m j) (u : V) :
    (∀ w, frameEnergy s m v u ≤ frameEnergy s m v w) ↔ u = centreVelocity s m v := by
  constructor
  · intro h
    by_contra hne
    have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    specialize h (centreVelocity s m v)
    rw [energy_about_centre s m v hM.ne' u] at h
    exact (lt_add_of_pos_right _ (by positivity)).not_ge h
  · rintro rfl w
    rw [energy_about_centre s m v hM.ne' w]
    exact le_add_of_nonneg_right (by positivity)

/-- For unit masses the centre moves with the mean used in `rescale`. -/
theorem centreVelocity_one :
    centreVelocity s (fun _ => 1) v = meanVelocity s v := by
  simp [centreVelocity, meanVelocity]

/-- Rescaling a nonempty cloud of unit masses takes the same energy `w` in every frame.
The kinetic energy of the relative motion must be positive and at least `w`. -/
theorem rescale_energy_in_frame (hs : s.Nonempty) {w : ℝ}
    (hK : 0 < ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2)
    (hw : w ≤ ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2) (u : V) :
    frameEnergy s (fun _ => 1)
      (rescale s v √(1 - w / ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2)) u =
      frameEnergy s (fun _ => 1) v u - w := by
  rw [energy_in_frame, energy_in_frame s (fun _ => 1) v u]
  simp only [frameEnergy, one_mul, sub_zero, one_smul, rescale_momentum v hs,
    rescale_energy v hs hK hw]
  ring

end PhyslibColdAtoms.Simulation
