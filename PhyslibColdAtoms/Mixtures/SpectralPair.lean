/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.CoherentRemainder
import PhyslibQuantumMechanics.Dynamics.SpectralWindow

/-!
# Spectral error estimates for a contact pair

## Overview

An incoming pair couples equally to every retained transfer. Each of
the resulting orthonormal free modes returns to the same vector on
applying the interaction. The incident transfer occurs exactly once.

Projecting the first Dyson error onto eigenvectors of the interacting
Hamiltonian gives two estimates. Both use sums of free phase bounds.
The estimate using all energy shifts is fourth order in the coupling
for the squared error. The second needs only a bounded interval of
shifts. Its extra term depends on the squared phase bounds at a fixed
shorter time and is useful at long observation times.

## Key results

* `pairStateError_spectral_sq_le` gives both estimates for a finite box.

## Hypotheses

Take positive masses, box side L and observation time t. The coupling
g is real. The sum of the phase bounds per unit volume has intercept
C with |g| C ≤ 1/2. Use either an affine bound in the absolute shift
with nonnegative slope B or a constant bound for shifts of magnitude
at most 2ℏ/τ, with 0 < τ ≤ t. No condition on the spacing of the exact
energy levels is required.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Real Scattering
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open Transitions (phaseBound)

variable {m₁ m₂ L t g C : ℝ}

/-- **Two bounds on the squared state error.** The sum W uses
shifted gaps, while the squared sum U uses only the free gaps
relative to the incident energy. Both estimates include zero gaps. -/
theorem pairStateError_spectral_sq_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) (hs : |g| * C ≤ 1 / 2) :
    let A := insert (0 : Fin 3 → ℤ) S
    let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
    let W := fun y => (∑ q ∈ A, phaseBound ℏ t (y - Δ q)) / L ^ 3
    let U := fun s => ∑ q ∈ A, phaseBound ℏ s (Δ q) ^ 2
    let E := pairStateError m₁ m₂ L g t p i S ^ 2
    (∀ B : ℝ, 0 ≤ B → (∀ y, W y ≤ C + B * |y|) →
      E ≤ (g / L ^ 3) ^ 4 * (72 * (L ^ 3 * C) ^ 2 * U t +
        2 * (L ^ 3 * B) ^ 2 * (A.card : ℝ))) ∧
    (∀ τ : ℝ, 0 < τ → τ ≤ t → (∀ y, |y| ≤ 2 * ℏ / τ → W y ≤ C) →
      E ≤ (g / L ^ 3) ^ 2 * (36 * (|g| * C) ^ 2 * U t + 121 * U τ)) := by
  intro A Δ W U E
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let e := energy εB εF n
  have hH := (free εB εF).selfAdjoint (free_hermitian εB εF) (∑ j, n.2 j) n.1.card
  have hV := (interaction P K g (L ^ 3)).selfAdjoint
    (hermitian P K g (pow_pos hL 3)) (∑ j, n.2 j) n.1.card
  obtain ⟨w, ho, he, hw, hv, _⟩ := contact_modes_rankOne h₁ h₂ hL g p i S
  have hx := sector_eigen εB εF (incoming n) n rfl
  have hρ : ‖((g / L ^ 3 : ℝ) : ℂ)‖ * (L ^ 3 * C) = |g| * C := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hL 3)]
    field_simp
  have hu (s : ℝ) : (∑ q : A, phaseBound ℏ s (Δ q.val) ^ 2) = U s :=
    Finset.sum_attach A (fun q => phaseBound ℏ s (Δ q) ^ 2)
  have hW (y b : ℝ) (h : W y ≤ b) :
      (∑ q : A, phaseBound ℏ t (y - Δ q.val)) ≤ L ^ 3 * b := by
    refine (Finset.sum_attach A (fun q => phaseBound ℏ t (y - Δ q))).trans_le ?_
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hL 3)).mp h
  constructor
  · intro B hB hp
    have hr := Transitions.interaction_error_rankOne_sq_le (Δ := fun q : A => Δ q.val)
      ℏ_pos ht hH hV hx ho he hw hv (mul_nonneg (pow_pos hL 3).le hB) (hρ.trans_le hs)
      (fun y => (hW y _ (hp y)).trans_eq (by ring))
    rw [hu, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4),
      Fintype.card_coe] at hr
    exact hr
  · intro τ hτ htt hp
    have hr := Transitions.interaction_error_rankOne_window_sq_le (Δ := fun q : A => Δ q.val)
      ℏ_pos hτ htt hH hV hx ho he hw hv (hρ.trans_le hs) (fun y hy => hW y _ (hp y hy))
    rw [hu, hu, hρ, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hr
    exact hr

end PhyslibColdAtoms.Mixtures.Contact
