/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ReducedMass

/-!
# The collision halo of two species

## Overview

Two atoms with masses `m₁`, `m₂` and velocities `v₁`, `v₂` collide elastically. Momentum and energy
conservation leave only the direction of the relative velocity free. So the atoms of each species
come out on a sphere around the velocity `V` of the centre of mass: the collision halo.

For unequal masses the two spheres have the same centre and different radii, `m₂/M · |v₁ - v₂|` for
species one and `m₁/M · |v₁ - v₂|` for species two: the lighter species is on the larger sphere. In
momentum, seen from the centre of mass, they are the same sphere of radius `m_r|v₁ - v₂|`.

## Key results

* `isElastic_iff`, `isElastic_iff_direction` : what the conservation laws leave free.
* `IsElastic.norm_sub_centre_left`, `IsElastic.norm_sub_centre_right` : **the radii**;
  `mass_mul_haloRadius`, `haloRadius_add` : their ratio is `m₂/m₁` and their sum `|v₁ - v₂|`.
* `norm_sub_centre_init` : the clouds that collide sit on the spheres too.
* `IsElastic.back_to_back` : **the two atoms fly apart in opposite directions** in the
  centre-of-mass frame, with momenta that cancel.
* `IsElastic.inner_eq_zero` : equal masses, one at rest: the atoms leave at a right angle.
* `norm_flight_sub`, `centre_flight` : **after a time `t`** of flight, with or without gravity, the
  spheres have the same centre and the radii `t` times those in velocity; a pair that started
  a distance `s` from the middle is off the sphere by at most `s`.
* `abs_norm_sub_centre_mean_le` : clouds with a spread of velocities give a shell with a width, at
  most `δ₁ + 2(m₂/M)δ₂` to either side for species one.
* `IsElastic.back_to_back_spread` : the back-to-back correlation is blurred only by the spread of
  the total momentum.
-/

namespace PhyslibColdAtoms.Scattering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## A. What the conservation laws leave free -/

/-- An elastic collision of atoms with masses `m₁`, `m₂` that takes the velocities `v₁`, `v₂` to
`w₁`, `w₂`. -/
structure IsElastic (m₁ m₂ : ℝ) (v₁ v₂ w₁ w₂ : E) : Prop where
  momentum : m₁ • w₁ + m₂ • w₂ = m₁ • v₁ + m₂ • v₂
  energy : m₁ / 2 * ‖w₁‖ ^ 2 + m₂ / 2 * ‖w₂‖ ^ 2 = m₁ / 2 * ‖v₁‖ ^ 2 + m₂ / 2 * ‖v₂‖ ^ 2

lemma centre_eq_smul (m₁ m₂ : ℝ) (v₁ v₂ : E) :
    centre m₁ m₂ v₁ v₂ = (m₁ + m₂)⁻¹ • (m₁ • v₁ + m₂ • v₂) := by
  rw [centre, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

section Elastic

variable {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
include h₁ h₂

/-- **Conservation of momentum and energy** says: the centre of mass keeps its velocity and the
relative velocity keeps its length. -/
theorem isElastic_iff : IsElastic m₁ m₂ v₁ v₂ w₁ w₂ ↔
    centre m₁ m₂ w₁ w₂ = centre m₁ m₂ v₁ v₂ ∧ ‖w₁ - w₂‖ = ‖v₁ - v₂‖ := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hm := reducedMass_pos h₁ h₂
  have kv := kinetic_eq hM v₁ v₂
  have kw := kinetic_eq hM w₁ w₂
  constructor
  · rintro ⟨hp, hE⟩
    have hc : centre m₁ m₂ w₁ w₂ = centre m₁ m₂ v₁ v₂ := by
      rw [centre_eq_smul, centre_eq_smul, hp]
    refine ⟨hc, ?_⟩
    rw [hc] at kw
    have h : ‖w₁ - w₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 :=
      mul_left_cancel₀ (half_pos hm).ne' (by linarith)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  · rintro ⟨hc, hr⟩
    refine ⟨?_, by rw [kv, kw, hc, hr]⟩
    rw [centre_eq_smul, centre_eq_smul] at hc
    exact smul_right_injective E (inv_ne_zero hM) hc

/-- **Every direction is allowed, and nothing else is free**: after an elastic collision
`w₁ = V + (m₂/M)|v₁ - v₂| n` and `w₂ = V - (m₁/M)|v₁ - v₂| n` for a unit vector `n`, and every unit
vector gives an elastic collision. -/
theorem isElastic_iff_direction (hv : v₁ ≠ v₂) : IsElastic m₁ m₂ v₁ v₂ w₁ w₂ ↔
    ∃ n : E, ‖n‖ = 1 ∧ w₁ = centre m₁ m₂ v₁ v₂ + (m₂ / (m₁ + m₂) * ‖v₁ - v₂‖) • n ∧
      w₂ = centre m₁ m₂ v₁ v₂ - (m₁ / (m₁ + m₂) * ‖v₁ - v₂‖) • n := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hr : ‖v₁ - v₂‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hv)
  rw [isElastic_iff h₁ h₂]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨‖v₁ - v₂‖⁻¹ • (w₁ - w₂), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, hn, inv_mul_cancel₀ hr]
    · rw [← hc, smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one, ← sub_centre_left hM]
      abel
    · rw [← hc, smul_smul, mul_assoc, mul_inv_cancel₀ hr, mul_one, sub_eq_add_neg,
        ← sub_centre_right hM]
      abel
  · rintro ⟨n, hn, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · set V := centre m₁ m₂ v₁ v₂
      rw [centre]
      match_scalars <;> field_simp
      ring
    · have e : centre m₁ m₂ v₁ v₂ + (m₂ / (m₁ + m₂) * ‖v₁ - v₂‖) • n -
          (centre m₁ m₂ v₁ v₂ - (m₁ / (m₁ + m₂) * ‖v₁ - v₂‖) • n) = ‖v₁ - v₂‖ • n := by
        have hs : m₂ / (m₁ + m₂) * ‖v₁ - v₂‖ + m₁ / (m₁ + m₂) * ‖v₁ - v₂‖ = ‖v₁ - v₂‖ := by
          field_simp; ring
        rw [add_sub_sub_cancel, ← add_smul, hs]
      rw [e, norm_smul, norm_norm, hn, mul_one]

end Elastic

/-! ## B. The radii -/

/-- Radius, in velocity, of the halo of the species with mass `m₁` after a collision with the
species of mass `m₂`: `m₂/M · |v₁ - v₂|`. -/
noncomputable def haloRadius (m₁ m₂ : ℝ) (v₁ v₂ : E) : ℝ := m₂ / (m₁ + m₂) * ‖v₁ - v₂‖

omit [InnerProductSpace ℝ E] in
/-- `m₁r₁ = m₂r₂ = m_r|v₁ - v₂|`: in momentum the two spheres are the same. -/
theorem mass_mul_haloRadius (m₁ m₂ : ℝ) (v₁ v₂ : E) :
    m₁ * haloRadius m₁ m₂ v₁ v₂ = reducedMass m₁ m₂ * ‖v₁ - v₂‖ ∧
      m₂ * haloRadius m₂ m₁ v₂ v₁ = reducedMass m₁ m₂ * ‖v₁ - v₂‖ := by
  constructor
  · rw [haloRadius, reducedMass]; ring
  · rw [haloRadius, reducedMass, norm_sub_rev, add_comm]; ring

omit [InnerProductSpace ℝ E] in
/-- The two radii add up to the relative speed. -/
theorem haloRadius_add {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : E) :
    haloRadius m₁ m₂ v₁ v₂ + haloRadius m₂ m₁ v₂ v₁ = ‖v₁ - v₂‖ := by
  rw [haloRadius, haloRadius, norm_sub_rev v₂, add_comm m₂]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- **The lighter species is on the larger sphere.** -/
theorem haloRadius_lt_iff {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ : E} (hv : v₁ ≠ v₂) :
    haloRadius m₂ m₁ v₂ v₁ < haloRadius m₁ m₂ v₁ v₂ ↔ m₁ < m₂ := by
  have hr : 0 < ‖v₁ - v₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  rw [haloRadius, haloRadius, norm_sub_rev v₂, add_comm m₂, mul_lt_mul_iff_left₀ hr,
    div_lt_div_iff_of_pos_right (add_pos h₁ h₂)]

omit [InnerProductSpace ℝ E] in
/-- For equal masses both radii are half of the relative speed: one sphere for both atoms. -/
theorem haloRadius_self {m : ℝ} (hm : m ≠ 0) (v₁ v₂ : E) :
    haloRadius m m v₁ v₂ = ‖v₁ - v₂‖ / 2 := by
  rw [haloRadius]; field_simp; ring

section Radii

variable {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
include h₁ h₂

/-- The clouds before the collision sit on the two spheres, at opposite ends. -/
theorem norm_sub_centre_init (v₁ v₂ : E) :
    ‖v₁ - centre m₁ m₂ v₁ v₂‖ = haloRadius m₁ m₂ v₁ v₂ ∧
      ‖v₂ - centre m₁ m₂ v₁ v₂‖ = haloRadius m₂ m₁ v₂ v₁ := by
  have hM := add_pos h₁ h₂
  constructor
  · rw [sub_centre_left hM.ne', norm_smul, Real.norm_of_nonneg (by positivity), haloRadius]
  · rw [sub_centre_right hM.ne', norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      haloRadius, norm_sub_rev, add_comm]

variable {v₁ v₂ w₁ w₂ : E}

/-- **The halo of species one**: a sphere around the centre-of-mass velocity with the radius
`m₂/M · |v₁ - v₂|`. -/
theorem IsElastic.norm_sub_centre_left (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
    ‖w₁ - centre m₁ m₂ v₁ v₂‖ = haloRadius m₁ m₂ v₁ v₂ := by
  obtain ⟨hc, hr⟩ := (isElastic_iff h₁ h₂).1 h
  rw [← hc, (norm_sub_centre_init h₁ h₂ w₁ w₂).1, haloRadius, haloRadius, hr]

/-- **The halo of species two**: the same centre, and the radius `m₁/M · |v₁ - v₂|`. -/
theorem IsElastic.norm_sub_centre_right (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
    ‖w₂ - centre m₁ m₂ v₁ v₂‖ = haloRadius m₂ m₁ v₂ v₁ := by
  obtain ⟨hc, hr⟩ := (isElastic_iff h₁ h₂).1 h
  rw [← hc, (norm_sub_centre_init h₁ h₂ w₁ w₂).2, haloRadius, haloRadius, norm_sub_rev w₂, hr,
    norm_sub_rev v₂]

/-- **Back to back**: seen from the centre of mass the momenta of the two atoms cancel, so each atom
tells where its partner is. -/
theorem IsElastic.back_to_back (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
    m₂ • (w₂ - centre m₁ m₂ v₁ v₂) = -(m₁ • (w₁ - centre m₁ m₂ v₁ v₂)) := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  obtain ⟨hc, -⟩ := (isElastic_iff h₁ h₂).1 h
  rw [← hc, sub_centre_left hM, sub_centre_right hM]
  match_scalars <;> ring

end Radii

/-- **Equal masses, one atom at rest**: the two atoms leave at a right angle. -/
theorem IsElastic.inner_eq_zero {m : ℝ} (hm : 0 < m) {v w₁ w₂ : E}
    (h : IsElastic m m v 0 w₁ w₂) : inner ℝ w₁ w₂ = 0 := by
  have hp : w₁ + w₂ = v := by
    have := h.momentum
    rw [← smul_add, smul_zero, add_zero] at this
    exact smul_right_injective E hm.ne' this
  have hE := h.energy
  rw [← hp, norm_zero, norm_add_sq_real] at hE
  have h2 : m * inner ℝ w₁ w₂ = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left hm.ne'

/-! ## C. Free flight -/

/-- Position after a time `t` in a uniform gravitational field `g`, from `x₀` with velocity `w`. -/
noncomputable def flight (g x₀ w : E) (t : ℝ) : E := x₀ + t • w + (t ^ 2 / 2) • g

/-- Distances after the flight: gravity drops out, `s` is the distance of the starting points. -/
lemma flight_sub (g x₀ s w V : E) (t : ℝ) :
    flight g (x₀ + s) w t - flight g x₀ V t = t • (w - V) + s := by
  rw [flight, flight, smul_sub]; abel

/-- The centre of mass of the pair flies like one atom. -/
theorem centre_flight {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (g x₁ x₂ w₁ w₂ : E) (t : ℝ) :
    centre m₁ m₂ (flight g x₁ w₁ t) (flight g x₂ w₂ t) =
      flight g (centre m₁ m₂ x₁ x₂) (centre m₁ m₂ w₁ w₂) t := by
  simp only [centre, flight]
  match_scalars <;> field_simp

/-- **The halo in space.** For a pair that starts at `x₀`, after a time `t ≥ 0` each atom is on a
sphere around the point that flies with the velocity of the centre of mass, whatever the uniform
gravity. The two spheres have the same centre at all times, and radii in the ratio `m₂ : m₁`. -/
theorem norm_flight_sub {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
    (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (g x₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flight g x₀ w₁ t - flight g x₀ (centre m₁ m₂ v₁ v₂) t‖ = t * haloRadius m₁ m₂ v₁ v₂ ∧
      ‖flight g x₀ w₂ t - flight g x₀ (centre m₁ m₂ v₁ v₂) t‖ = t * haloRadius m₂ m₁ v₂ v₁ := by
  have e := fun w => flight_sub g x₀ 0 w (centre m₁ m₂ v₁ v₂) t
  simp only [add_zero] at e
  rw [e, e, norm_smul, norm_smul, Real.norm_of_nonneg ht, h.norm_sub_centre_left h₁ h₂,
    h.norm_sub_centre_right h₁ h₂]
  exact ⟨rfl, rfl⟩

/-- An atom that starts at a distance from the middle of the clouds misses the sphere by at most
that distance, however long it flies. -/
theorem abs_norm_flight_sub_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
    (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (g x₀ s : E) {t : ℝ} (ht : 0 ≤ t) :
    |‖flight g (x₀ + s) w₁ t - flight g x₀ (centre m₁ m₂ v₁ v₂) t‖ -
      t * haloRadius m₁ m₂ v₁ v₂| ≤ ‖s‖ := by
  rw [flight_sub, ← h.norm_sub_centre_left h₁ h₂, ← Real.norm_of_nonneg ht, ← norm_smul,
    Real.norm_of_nonneg ht]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]

/-! ## D. Clouds with a spread of velocities -/

lemma centre_sub (m₁ m₂ : ℝ) (v₁ v₂ u₁ u₂ : E) :
    centre m₁ m₂ v₁ v₂ - centre m₁ m₂ u₁ u₂ = centre m₁ m₂ (v₁ - u₁) (v₂ - u₂) := by
  simp only [centre, smul_sub]; abel

/-- **Width of the shell.** Two clouds with mean velocities `u₁`, `u₂` contain atoms with velocities
within `δ₁`, `δ₂` of the mean. Species one then comes out within `δ₁ + 2(m₂/M)δ₂` of the sphere that
belongs to the mean velocities. -/
theorem abs_norm_sub_centre_mean_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    {v₁ v₂ w₁ w₂ u₁ u₂ : E} (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) {δ₁ δ₂ : ℝ} (hδ₁ : ‖v₁ - u₁‖ ≤ δ₁)
    (hδ₂ : ‖v₂ - u₂‖ ≤ δ₂) :
    |‖w₁ - centre m₁ m₂ u₁ u₂‖ - haloRadius m₁ m₂ u₁ u₂| ≤ δ₁ + 2 * (m₂ / (m₁ + m₂)) * δ₂ := by
  have hM := add_pos h₁ h₂
  have a1 : |‖w₁ - centre m₁ m₂ u₁ u₂‖ - ‖w₁ - centre m₁ m₂ v₁ v₂‖| ≤
      m₁ / (m₁ + m₂) * δ₁ + m₂ / (m₁ + m₂) * δ₂ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, centre_sub, centre]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ m₁ / (m₁ + m₂)),
      Real.norm_of_nonneg (by positivity : 0 ≤ m₂ / (m₁ + m₂))]
    gcongr
  have a2 : |haloRadius m₁ m₂ v₁ v₂ - haloRadius m₁ m₂ u₁ u₂| ≤ m₂ / (m₁ + m₂) * (δ₁ + δ₂) := by
    rw [haloRadius, haloRadius, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans ?_) (by positivity)
    rw [show v₁ - v₂ - (u₁ - u₂) = (v₁ - u₁) - (v₂ - u₂) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hδ₁ hδ₂)
  rw [← h.norm_sub_centre_left h₁ h₂] at a2
  refine (abs_sub_le _ _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  field_simp
  ring

/-- **What blurs the back-to-back correlation.** For clouds with mean velocities `u₁`, `u₂` the
momenta seen from the mean centre of mass add up to the deviation of the total momentum of that
pair from its mean. The spread of the relative momentum gives the shell a width but does not blur
the correlation. -/
theorem IsElastic.back_to_back_spread {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    {v₁ v₂ w₁ w₂ : E} (h : IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (u₁ u₂ : E) :
    m₁ • (w₁ - centre m₁ m₂ u₁ u₂) + m₂ • (w₂ - centre m₁ m₂ u₁ u₂) =
      m₁ • (v₁ - u₁) + m₂ • (v₂ - u₂) := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have e : m₁ • centre m₁ m₂ u₁ u₂ + m₂ • centre m₁ m₂ u₁ u₂ = m₁ • u₁ + m₂ • u₂ := by
    rw [centre_eq_smul, ← add_smul, smul_smul, mul_inv_cancel₀ hM, one_smul]
  calc _ = (m₁ • w₁ + m₂ • w₂) - (m₁ • centre m₁ m₂ u₁ u₂ + m₂ • centre m₁ m₂ u₁ u₂) := by
        simp only [smul_sub]; abel
    _ = _ := by rw [h.momentum, e]; simp only [smul_sub]; abel

end PhyslibColdAtoms.Scattering
