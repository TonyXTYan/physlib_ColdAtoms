/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.VState
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom

/-!
# Two independent emissions in a V atom

## Overview

The two excited levels emit into distinct channels. Their gain terms
return the two populations to the ground state. Their losses add to
the anticommutator with the projector onto the excited subspace.

## Key results

* `generator_eq` identifies the three-level generator with the general
  Lindblad generator, including the off-diagonal terms.
* `fixed` shows that the stationary coordinates are fixed by the
  matrix exponential at every time.
* `unique_stationary` excludes a second trace-one Hermitian steady state.
* `bright_population` gives a two-level check at zero velocity.
  Two equal couplings g drive one bright superposition at Rabi frequency
  2√2 g in linewidth units.

## Hypotheses

The transition frequencies in the rotating frame are fixed. Use
linewidth units, equal real positive couplings and independent decays
to the same ground level. The bright-state comparison is at rest.
-/

namespace PhyslibColdAtoms.Doppler.VAtom
open Matrix PhyslibQuantumMechanics
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- One lowering operator for each of the two transitions. -/
def jumps : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0,1,0; 0,0,0; 0,0,0], !![0,0,1; 0,0,0; 0,0,0]]

/-- Both real couplings are symmetric at every Doppler shift. -/
theorem hamiltonian_hermitian (g d u : ℝ) : (hamiltonian g d u).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian]

/-- Summing the two independent dissipators recovers the generator used for the stationary solution. -/
theorem generator_eq (g d u : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Lindblad.generator (hamiltonian g d u) jumps A = generator g d u A := by
  have gain : jumps 0 * A * (jumps 0)ᴴ + jumps 1 * A * (jumps 1)ᴴ =
      (A 1 1 + A 2 2) • ground := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jumps, ground, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have loss : (jumps 0)ᴴ * jumps 0 + (jumps 1)ᴴ * jumps 1 = excited := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jumps, excited, Matrix.mul_apply, Fin.sum_univ_three]
  rw [Lindblad.generator_apply, Fin.sum_univ_two, generator, ← gain, ← loss,
    one_div, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc A, Matrix.mul_assoc A]
  simp only [smul_add]
  abel

/-- Evolution of the steady state by the two-jump channel. -/
theorem fixed {g : ℝ} (hg : 0 < g) (d u t : ℝ) :
    Lindblad.evolve (hamiltonian g d u) jumps t (density (steady g d u)) =
      density (steady g d u) :=
  Lindblad.evolve_of_generator_eq_zero ((generator_eq _ _ _ _).trans (steady_generator hg d u)) t

/-- The two stationary populations at rest add to the excited fraction
of a single bright transition with the sum of the two intensities. -/
theorem bright_population {g : ℝ} (hg : 0 < g) (d : ℝ) :
    (steady g d 0).p + (steady g d 0).q =
      AtomicPhysics.excitation 1 d (2 * Real.sqrt 2 * g) := by
  rw [(populations hg (steady_solves hg d 0)).1, total, AtomicPhysics.excitation,
    AtomicPhysics.width, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hd := denominator_pos (show 0 ≤ 4 * g ^ 2 by positivity) d 0
  field_simp
  unfold denominator
  ring

/-- Uniqueness includes matrices specified directly, with no choice of coordinates. -/
theorem unique_stationary {g d u : ℝ} (hg : 0 < g) {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hh : A.IsHermitian) (ht : A.trace = 1)
    (hz : Lindblad.generator (hamiltonian g d u) jumps A = 0) :
    A = density (steady g d u) := by
  exact stationary_unique hg hh ht ((generator_eq _ _ _ _).symm.trans hz)

end
end PhyslibColdAtoms.Doppler.VAtom
