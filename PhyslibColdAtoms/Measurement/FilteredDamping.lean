/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The energy of a mode under feedback with finite bandwidth

## Overview

Watch a density mode of angular frequency `ω`, in units of oscillator mass one.
A filter of bandwidth `B` smooths its measured displacement. The force opposes the
rate of change of the filter output `z`. With gain `γ` and two-sided white measurement
noise of intensity `S`, the model is

* `dx = v dt`,
* `dz = B(x − z)dt + B√S dW`,
* `dv = −ω²x dt − γ dz`.

The same noise enters the velocity and the filter output with opposite signs. In the
stationary equation for their product this gives the term `−γB²S`. Widening the filter
lets more noise into the velocity, even where the displacement variance stays fixed.

## Key results

* `stationary_iff` gives the unique solution of the six second-moment equations.
* `covariance_nonneg` checks that every linear combination has non-negative mean square.
* `energy_factor` gives the total energy in units of twice the potential energy.

## What is assumed

The stationary Lyapunov equations are the starting point. This does not construct a
stochastic process or prove convergence to stationarity. There is no delay, random
force from a bath or quantum back-action.
-/

namespace PhyslibColdAtoms.FilteredDamping

/-- The six distinct entries of the second moment matrix in the order `x, v, z`. -/
structure Moments where
  xx : ℝ
  xv : ℝ
  xz : ℝ
  vv : ℝ
  vz : ℝ
  zz : ℝ

/-- The components of `A C + C Aᵀ + S b bᵀ = 0`, where the drift is
`(v, −ω²x − γB(x − z), B(x − z))` and `b = (0, −γB, B)`. -/
structure Stationary (ω γ B S : ℝ) (m : Moments) : Prop where
  xx : 2 * m.xv = 0
  xv : m.vv - ω ^ 2 * m.xx - γ * B * (m.xx - m.xz) = 0
  xz : m.vz + B * (m.xx - m.xz) = 0
  vv : -2 * ω ^ 2 * m.xv - 2 * γ * B * (m.xv - m.vz) + γ ^ 2 * B ^ 2 * S = 0
  vz : -ω ^ 2 * m.xz - γ * B * (m.xz - m.zz) + B * (m.xv - m.vz) - γ * B ^ 2 * S = 0
  zz : 2 * B * (m.xz - m.zz) + B ^ 2 * S = 0

/-- The filter adds `γB⟨x²⟩` to the velocity variance above equal energy sharing. -/
noncomputable def steady (ω γ B S : ℝ) : Moments :=
  ⟨γ * S / 2, 0, 0, (ω ^ 2 + γ * B) * (γ * S / 2), -γ * B * S / 2, B * S / 2⟩

variable {ω γ B S : ℝ} {m : Moments}

/-- The moment equations have a solution even at zero measurement noise. -/
theorem steady_stationary (ω γ B S : ℝ) : Stationary ω γ B S (steady ω γ B S) := by
  constructor <;> simp only [steady] <;> ring

/-- Positive angular frequency, gain and bandwidth determine every second moment. -/
theorem stationary_iff (hω : 0 < ω) (hγ : 0 < γ) (hB : 0 < B) :
    Stationary ω γ B S m ↔ m = steady ω γ B S := by
  refine ⟨fun s => ?_, fun e => e.symm ▸ steady_stationary ω γ B S⟩
  have hxv : m.xv = 0 := by linear_combination s.xx / 2
  have hvz : m.vz = -γ * B * S / 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hγ.ne' hB.ne')
    linear_combination s.vv / 2 + (ω ^ 2 + γ * B) * hxv
  have hzz : m.zz = m.xz + B * S / 2 := by
    apply mul_left_cancel₀ hB.ne'
    linear_combination -s.zz / 2
  have hxz : m.xz = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hω.ne')
    linear_combination -s.vz + γ * B * hzz + B * hxv - B * hvz
  have hxx : m.xx = γ * S / 2 := by
    apply mul_left_cancel₀ hB.ne'
    linear_combination s.xz - hvz + B * hxz
  have hvv : m.vv = (ω ^ 2 + γ * B) * (γ * S / 2) := by
    linear_combination s.xv + (ω ^ 2 + γ * B) * hxx - γ * B * hxz
  rw [hxz, zero_add] at hzz
  calc
    m = ⟨m.xx, m.xv, m.xz, m.vv, m.vz, m.zz⟩ := rfl
    _ = _ := by rw [steady, hxx, hxv, hxz, hvv, hvz, hzz]

/-- Every linear combination `a x + b v + c z` has non-negative mean square.
The cross term completes a square in `c − γ b`. -/
theorem covariance_nonneg (ω : ℝ) (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hS : 0 ≤ S) (a b c : ℝ) :
    let q := steady ω γ B S
    0 ≤ a ^ 2 * q.xx + b ^ 2 * q.vv + c ^ 2 * q.zz +
      2 * (a * b * q.xv + a * c * q.xz + b * c * q.vz) := by
  dsimp [steady]
  calc
    0 ≤ γ * S / 2 * (a ^ 2 + (ω * b) ^ 2) + B * S / 2 * (c - γ * b) ^ 2 := by positivity
    _ = _ := by ring

/-- For a noisy detector the actual energy exceeds twice the potential energy
by a factor `1 + γB/(2ω²)`. -/
theorem energy_factor (hω : 0 < ω) (hγ : 0 < γ) (hB : 0 < B) (hS : 0 < S)
    (s : Stationary ω γ B S m) :
    ((m.vv + ω ^ 2 * m.xx) / 2) / (ω ^ 2 * m.xx) = 1 + γ * B / (2 * ω ^ 2) := by
  rw [(stationary_iff hω hγ hB).mp s]
  dsimp [steady]
  field_simp <;> ring

end PhyslibColdAtoms.FilteredDamping
