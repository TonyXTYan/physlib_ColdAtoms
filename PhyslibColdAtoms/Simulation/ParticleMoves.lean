/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Moves of particles that keep the books exactly

## Overview

Between collisions, the particles of a simulated cloud fly in the trap, are pushed by a mean field,
and are turned back at a surface. Afterwards a small amount of energy may have to be taken from the
cloud. Each of these moves is elementary, and each has something it keeps exactly at any step
length.

## Key results

* `flight_energy`, `flight_flight` : the flight in a harmonic trap is exact, so it keeps the energy
  of every atom and composes.
* `step_reverse` : kick, flight, kick runs backwards when the velocities are turned round.
* `reflect_norm`, `reflect_reflect`, `inner_reflect` : a mirror keeps the kinetic energy, undoes
  itself and turns the motion through the surface round.
* `rescale_energy`, `rescale_momentum` : shrinking all velocities about their mean by
  `√(1 - w/K)` takes exactly the energy `w` and no momentum, `K` the kinetic energy of the relative
  motion.
-/

namespace PhyslibColdAtoms.Simulation

open Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## A. Flight and kick -/

/-- Flight for the time `t` along one axis of a harmonic trap. -/
noncomputable def flight (ω t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos (ω * t) + p.2 / ω * Real.sin (ω * t),
    -p.1 * ω * Real.sin (ω * t) + p.2 * Real.cos (ω * t))

/-- **Every atom keeps its energy** `(v² + ω²x²)/2`. -/
theorem flight_energy {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (p : ℝ × ℝ) :
    (flight ω t p).2 ^ 2 + ω ^ 2 * (flight ω t p).1 ^ 2 = p.2 ^ 2 + ω ^ 2 * p.1 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (ω * t)
  simp only [flight]
  field_simp
  linear_combination (p.2 ^ 2 + ω ^ 2 * p.1 ^ 2) * h

/-- Two flights are one: no error from the length of the step. -/
theorem flight_flight {ω : ℝ} (hω : ω ≠ 0) (s t : ℝ) (p : ℝ × ℝ) :
    flight ω s (flight ω t p) = flight ω (t + s) p := by
  simp only [flight, mul_add, Real.cos_add, Real.sin_add]
  ext <;> · simp only; field_simp; ring

/-- Kick by the force field `f` for the time `t`. -/
def kick (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + t * f p.1)

/-- Velocity turned round. -/
def turn (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

/-- Half a kick, a flight, half a kick. -/
noncomputable def particleStep (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  kick f (t / 2) (flight ω t (kick f (t / 2) p))

/-- **The step runs backwards** when the velocity is turned round, exactly and for any force. -/
theorem step_reverse {ω : ℝ} (hω : ω ≠ 0) (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    particleStep ω f t (turn (particleStep ω f t p)) = turn p := by
  have k : ∀ q, kick f (t / 2) (turn (kick f (t / 2) q)) = turn q := by
    intro q; simp [kick, turn]
  have l : ∀ q, flight ω t (turn (flight ω t q)) = turn q := by
    intro q
    have h := Real.sin_sq_add_cos_sq (ω * t)
    simp only [flight, turn]
    ext
    · simp only; field_simp; linear_combination q.1 * ω * h
    · simp only; field_simp; linear_combination (-q.2) * h
  unfold particleStep
  rw [k, l, k]

/-! ## B. Mirror -/

/-- Mirror image of the velocity `v` at a surface with normal `n`. -/
noncomputable def reflect (n v : V) : V := v - (2 * inner ℝ v n / ‖n‖ ^ 2) • n

variable {n : V}

theorem inner_reflect (hn : n ≠ 0) (v : V) : inner ℝ (reflect n v) n = -inner ℝ v n := by
  have h : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  rw [reflect, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ h]
  ring

/-- The mirror undoes itself. -/
theorem reflect_reflect (hn : n ≠ 0) (v : V) : reflect n (reflect n v) = v := by
  rw [reflect, inner_reflect hn, reflect, sub_sub, ← add_smul,
    show 2 * inner ℝ v n / ‖n‖ ^ 2 + 2 * -inner ℝ v n / ‖n‖ ^ 2 = 0 by ring, zero_smul, sub_zero]

/-- It keeps the kinetic energy, so with the place also the whole energy of the atom. -/
theorem reflect_norm (hn : n ≠ 0) (v : V) : ‖reflect n v‖ = ‖v‖ := by
  have h : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), reflect, norm_sub_sq_real, norm_smul,
    real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp; ring

/-! ## C. Taking energy from a cloud -/

variable {ι : Type*} (s : Finset ι) (v : ι → V)

/-- Mean velocity of the atoms in `s`. -/
noncomputable def meanVelocity : V := (#s : ℝ)⁻¹ • ∑ j ∈ s, v j

/-- Velocities about their mean, times `q`. -/
noncomputable def rescale (q : ℝ) (j : ι) : V := meanVelocity s v + q • (v j - meanVelocity s v)

variable {s}

theorem sum_sub_mean (hs : s.Nonempty) : ∑ j ∈ s, (v j - meanVelocity s v) = 0 := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [sum_sub_distrib, sum_const, meanVelocity, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ h, one_smul, sub_self]

/-- The momentum does not change. -/
theorem rescale_momentum (hs : s.Nonempty) (q : ℝ) :
    ∑ j ∈ s, rescale s v q j = ∑ j ∈ s, v j := by
  have h := sum_sub_mean v hs
  have h1 : ∑ j ∈ s, rescale s v q j = ∑ j ∈ s, meanVelocity s v := by
    simp only [rescale, sum_add_distrib, ← smul_sum]
    rw [h, smul_zero, add_zero]
  rw [h1, eq_comm, ← sub_eq_zero, ← sum_sub_distrib, h]

/-- **The kinetic energy changes by exactly `-w`**, `K` the energy of the relative motion. -/
theorem rescale_energy (hs : s.Nonempty) {w : ℝ}
    (hK : 0 < ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2)
    (hw : w ≤ ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2) :
    ∑ j ∈ s, ‖rescale s v √(1 - w / ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2) j‖ ^ 2 / 2 =
      ∑ j ∈ s, ‖v j‖ ^ 2 / 2 - w := by
  set K := ∑ j ∈ s, ‖v j - meanVelocity s v‖ ^ 2 / 2 with hKdef
  set m := meanVelocity s v with hm
  have key : ∀ q : ℝ, ∑ j ∈ s, ‖rescale s v q j‖ ^ 2 / 2 = #s * (‖m‖ ^ 2 / 2) + q ^ 2 * K := by
    intro q
    have h1 : ∀ j ∈ s, ‖rescale s v q j‖ ^ 2 / 2 =
        ‖m‖ ^ 2 / 2 + q * inner ℝ m (v j - m) + q ^ 2 * (‖v j - m‖ ^ 2 / 2) := by
      intro j _
      rw [rescale, ← hm, norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, ← inner_sum, sum_sub_mean v hs, inner_zero_right, mul_zero, add_zero]
  have h1 : ∑ j ∈ s, ‖v j‖ ^ 2 / 2 = #s * (‖m‖ ^ 2 / 2) + 1 ^ 2 * K := by
    rw [← key 1]
    refine sum_congr rfl fun j _ => ?_
    rw [rescale, one_smul, add_sub_cancel]
  have h2 : 0 ≤ 1 - w / K := sub_nonneg.2 ((div_le_one hK).2 hw)
  rw [key, h1, Real.sq_sqrt h2]
  field_simp; ring

end PhyslibColdAtoms.Simulation
