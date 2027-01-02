/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactTransition
import PhyslibColdAtoms.Scattering.CollisionRate
import PhyslibColdAtoms.Scattering.Halo

/-!
# From the periodic contact Hamiltonian to the collision rate

## Overview

In a cubic periodic box of side L, a label p carries momentum 2πħp/L. For an
allowed transfer, cancellation of the centre-of-mass energy leaves exactly the
relative detuning. The leading transition probability computed with the finite
Hamiltonian therefore agrees at each such grid point with the integrand used
to calculate the continuum rate. The matrix element has constant magnitude for
all these transfers, so the same value can be used over the outgoing sphere.

## Key results

* `relative_gap` cancels the centre-of-mass energy at fixed total momentum.
* `mode_probability` identifies the outgoing integrand with a finite-sector
  first-order probability.
* `tendsto_matrix_rate` gives 4πa² times the relative speed divided by L³,
  using the full mixed matrix element and the velocities of the incident modes.

## Hypotheses

The masses and side length are positive. Both particles change mode, the final
modes are empty and total momentum is conserved. Plane waves within each species
are labelled by distinct integer vectors in the physical basis. The identities
also hold for repeated labels. The continuum rate uses the measure L³ d³k/(2π)³
and the contact coupling at scattering length a. The mode identity is exact
for the leading probability at fixed time. Summing discrete modes and taking a
large-box limit are separate steps.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics.Transitions
open Scattering Scattering.RelativeStates Constants Filter Real
open Bogoliubov (kinetic)
open scoped InnerProductSpace Topology

noncomputable section

variable {m₁ m₂ L : ℝ}

/-- Velocity of a single plane wave in a cubic box. -/
def velocity (m L : ℝ) (p : Fin 3 → ℤ) : Space3 :=
  WithLp.toLp 2 fun d => (2 * π * ℏ / L) * p d / m

/-- Kinetic energy of one plane wave. -/
def boxEnergy (m L : ℝ) (p : Fin 3 → ℤ) : ℝ :=
  m / 2 * ‖velocity m L p‖ ^ 2

/-- Relative wave number of a pair in the box. -/
def relative (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) : ℝ :=
  RelativeStates.incoming (reducedMass m₁ m₂) (velocity m₁ L p) (velocity m₂ L i)

/-- Read off the relative speed from the incoming labels. -/
theorem speed_relative (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ) (p i : Fin 3 → ℤ) :
    speed (reducedMass m₁ m₂) (relative m₁ m₂ L p i) =
      ‖velocity m₁ L p - velocity m₂ L i‖ := by
  have hμ := reducedMass_pos h₁ h₂
  unfold speed relative RelativeStates.incoming
  field_simp

private theorem total_momentum (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ)
    {p q i j : Fin 3 → ℤ} (hm : q + j = p + i) :
    m₁ • velocity m₁ L q + m₂ • velocity m₂ L j =
      m₁ • velocity m₁ L p + m₂ • velocity m₂ L i := by
  ext d
  have hd : (q d : ℝ) + j d = p d + (i d : ℝ) := by
    exact_mod_cast (show q d + j d = p d + i d from congrFun hm d)
  simp only [velocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mul_div_cancel₀ _ h₁.ne', mul_div_cancel₀ _ h₂.ne', ← mul_add, hd]

/-- **The two energy gaps agree.** Only the relative kinetic energy changes. -/
theorem relative_gap (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ)
    {p q i j : Fin 3 → ℤ} (hm : q + j = p + i) :
    boxEnergy m₁ L q + boxEnergy m₂ L j - (boxEnergy m₁ L p + boxEnergy m₂ L i) =
      kinetic (reducedMass m₁ m₂) (relative m₁ m₂ L q j) -
      kinetic (reducedMass m₁ m₂) (relative m₁ m₂ L p i) := by
  have hμ := reducedMass_pos h₁ h₂
  have hM := (add_pos h₁ h₂).ne'
  unfold boxEnergy relative
  rw [kinetic_eq hM, kinetic_eq hM, centre_eq_smul, centre_eq_smul,
    total_momentum h₁ h₂ L hm, kinetic_incoming hμ, kinetic_incoming hμ, add_sub_add_left_eq_sub]

variable {B F : Type*} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F]
    (P : B → Fin 3 → ℤ) (K : F → Fin 3 → ℤ) {p q : B} {i j : F}

/-- **The integrand on the grid.** Other occupied modes may be present.
One boson and one fermion move into empty modes, preserving total momentum. -/
theorem mode_probability (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (n : Label B F) (hpq : p ≠ q) (hp : n.2 p = 1) (hq : n.2 q = 0)
    (hi : i ∈ n.1) (hj : j ∉ n.1) (hm : P q + K j = P p + K i) :
    let εB := fun b => boxEnergy m₁ L (P b)
    let εF := fun f => boxEnergy m₂ L (K f)
    let H₀ := (free εB εF).onSector (∑ b, n.2 b) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ b, n.2 b) n.1.card
    let x := incoming n
    let y := outgoing n hpq (hp ▸ one_ne_zero) hi hj
    let μ := reducedMass m₁ m₂
    let E₀ := kinetic μ (relative m₁ m₂ L (P p) (K i))
    ‖firstAmplitude ℏ H₀ V x y t‖ ^ 2 =
      modeProbability μ E₀ (fun _ => (g / L ^ 3 : ℝ)) t (relative m₁ m₂ L (P q) (K j)) := by
  intro εB εF H₀ V x y μ E₀
  have h := (transition_bound εB εF P K g (pow_pos hL 3) ℏ_pos ht n hpq
    (by rw [hp]; exact one_ne_zero) hi hj).1
  simp only [εB, εF, hm, ite_true, hp, hq, Nat.cast_one, Nat.cast_zero, mul_one, add_zero,
    relative_gap h₁ h₂ L hm] at h
  rw [modeProbability, Complex.norm_real, norm_eq_abs, sq_abs]
  exact h

/-- **The contact matrix element in the continuum rate.** Use the value for any
momentum-conserving transfer of a single pair. The incoming speed is fixed by
the two initial mode labels. -/
theorem tendsto_matrix_rate (hpq : p ≠ q) (hij : i ≠ j) (hm : P q + K j = P p + K i)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) :
    let V := interaction P K (speciesCoupling m₁ m₂ a) (L ^ 3)
    let z := ⟪Fock.ket ({j}, Finsupp.single q 1),
      V.hamiltonian (Fock.ket ({i}, Finsupp.single p 1))⟫_ℂ
    let μ := reducedMass m₁ m₂
    let E₀ := kinetic μ (relative m₁ m₂ L (P p) (K i))
    Tendsto (rate μ (L ^ 3) E₀ (fun _ => z)) atTop
      (𝓝 (4 * π * a ^ 2 * ‖velocity m₁ L (P p) - velocity m₂ L (K i)‖ / L ^ 3)) := by
  intro V z μ E₀
  have hμ := reducedMass_pos h₁ h₂
  have := ℏ_pos
  have hk : 0 ≤ relative m₁ m₂ L (P p) (K i) := by
    unfold relative RelativeStates.incoming
    positivity
  rw [← speed_relative h₁ h₂]
  exact tendsto_contact_rate h₁ h₂ a (pow_pos hL 3) hk measurable_const
    (fun _ => le_rfl) continuousAt_const
    (normSq_single_of_conserves P K _ (pow_pos hL 3) hpq hij hm)

end
end PhyslibColdAtoms.Mixtures.Contact
