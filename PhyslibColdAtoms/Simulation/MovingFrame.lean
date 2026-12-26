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

/-! ## A uniform kick

Keep the observer fixed and give every atom the same velocity increment `d`. The impulse on
each atom is its mass times `d`. Work here means the change in laboratory kinetic energy.
For nonzero total mass, only the motion of the centre of mass contributes to that change.
-/

/-- A common velocity increment `d` gives the whole cloud the impulse `M d`. -/
theorem momentum_after_kick (d : V) :
    ∑ j ∈ s, m j • (v j + d) = (∑ j ∈ s, m j • v j) + (∑ j ∈ s, m j) • d := by
  simp only [smul_add, sum_add_distrib, sum_smul]

/-- The work of a uniform kick is `P·d + M‖d‖²/2`, with `P` the momentum before the kick. -/
theorem work_of_kick (d : V) :
    frameEnergy s m (fun j => v j + d) 0 - frameEnergy s m v 0 =
      inner ℝ (∑ j ∈ s, m j • v j) d + (∑ j ∈ s, m j) * ‖d‖ ^ 2 / 2 := by
  have h : frameEnergy s m (fun j => v j + d) 0 = frameEnergy s m v (-d) := by
    simp only [frameEnergy, sub_zero, sub_neg_eq_add]
  rw [h, energy_in_frame, inner_neg_right, norm_neg]
  ring

/-- For nonzero total mass, the centre of mass gains the same velocity as each atom. -/
theorem centreVelocity_after_kick (hM : ∑ j ∈ s, m j ≠ 0) (d : V) :
    centreVelocity s m (fun j => v j + d) = centreVelocity s m v + d := by
  unfold centreVelocity
  rw [momentum_after_kick, smul_add, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- For nonzero total mass, a uniform kick leaves the kinetic energy relative to the centre
of mass unchanged. -/
theorem internal_energy_after_kick (hM : ∑ j ∈ s, m j ≠ 0) (d : V) :
    frameEnergy s m (fun j => v j + d) (centreVelocity s m (fun j => v j + d)) =
      frameEnergy s m v (centreVelocity s m v) := by
  rw [centreVelocity_after_kick s m v hM]
  simp only [frameEnergy, add_sub_add_right_eq_sub]

/-- For nonzero total mass, exactly one uniform kick sets the centre velocity to `w`. -/
theorem kick_to_velocity_iff (hM : ∑ j ∈ s, m j ≠ 0) (d w : V) :
    centreVelocity s m (fun j => v j + d) = w ↔ d = w - centreVelocity s m v := by
  rw [centreVelocity_after_kick s m v hM, add_comm, eq_sub_iff_add_eq]

/-- To set the centre velocity to `w`, the required total impulse is `M w - P` for `M ≠ 0`. -/
theorem impulse_to_velocity (hM : ∑ j ∈ s, m j ≠ 0) (w : V) :
    (∑ j ∈ s, m j) • (w - centreVelocity s m v) =
      (∑ j ∈ s, m j) • w - ∑ j ∈ s, m j • v j := by
  rw [smul_sub, ← momentum_eq_mass_smul_centreVelocity s m v hM]

/-- For nonzero total mass, setting the centre velocity to `w` by a uniform kick costs
`M(‖w‖² - ‖P/M‖²)/2`. Bringing the centre to rest removes its kinetic energy. -/
theorem work_to_velocity (hM : ∑ j ∈ s, m j ≠ 0) (w : V) :
    frameEnergy s m (fun j => v j + (w - centreVelocity s m v)) 0 - frameEnergy s m v 0 =
      (∑ j ∈ s, m j) * (‖w‖ ^ 2 - ‖centreVelocity s m v‖ ^ 2) / 2 := by
  rw [work_of_kick, momentum_eq_mass_smul_centreVelocity s m v hM, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm w]
  ring

end PhyslibColdAtoms.Simulation
