/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.RateError
import PhyslibColdAtoms.Scattering.BoxError

/-!
# Four sources of error in the collision coefficient

## Overview

For a single distinguishable pair, the golden rule gives the coefficient
4πa² times the relative speed. To compare it with exact evolution at coupling
εg, sum the exact transition rates into the retained nonzero transfers,
divide by ε² and multiply by the volume L³.

The comparison proceeds in four steps. Replace the exact rate by the leading
sum, include all nonzero transfers, replace the lattice by an integral, then
compare the finite-time integral with the golden rule. Each step contributes
a separate upper bound. The first uses the norm of the interaction on the
finite sector. The other three are explicit functions of the physical
parameters, the cut-off Q and a free radius R for the integration estimate.

## Key results

* `finiteRate_cutoff_le` estimates the effect of the finite set of modes.
* `finiteRate_spatial_le` compares the leading sum with the continuum at time t.
* `totalRate_error_le` adds the errors from finite coupling and observation time.
* `finiteRate_refine_le` gives a sequence of finite cubes at fixed incoming
  velocities whose spatial error bound decreases at least as fast as 1/n.
* `tendsto_finiteRate_refine` takes the cut-off and box limits together at fixed time.

## Hypotheses

The two masses, box side and time are positive. The atoms have free kinetic
energies and a real contact interaction. All nonzero transfers through Q
must be available. At spacing h = 2π/L, both Q and R are at least 2h and
both Q and R − h are at least four times the incident relative wave number.
The scaled exact rate requires ε ≠ 0 and g = 2πℏ²a/μ. The norm in the first
error can grow with the number of modes. The refinement result concerns the
leading sum at fixed time and makes no uniform claim about the exact dynamics.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Bogoliubov (kinetic)
open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

noncomputable section

variable {m₁ m₂ L t Q R : ℝ} {S : Finset (Fin 3 → ℤ)}

/-- **Finite transfer cut-off.** After multiplying by volume, the leading
finite rate differs from the sum over all transfers by at most a constant
divided by Qt. The retained set may have any shape outside the required ball. -/
theorem finiteRate_cutoff_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hK : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    |L ^ 3 * finiteRate m₁ m₂ L g t p i S - L ^ 3 * boxRate μ K g L t| ≤
      cutoffError μ g t Q := by
  intro μ K
  have he : L ^ 3 * finiteRate m₁ m₂ L g t p i S =
      1 / (2 * π) ^ 3 * ((2 * π / L) ^ 3 *
        ∑ n ∈ S, transfer (probability μ K g t) (2 * π / L) n) / t := by
    rw [finiteRate_eq h₁ h₂ hL g ht.le]
    simp_rw [transfer_volume _ _ g t L]
    rw [← Finset.mul_sum]
    unfold μ K
    field_simp
  rw [he, boxRate_eq μ K g t hL]
  exact transfer_cutoff_le (reducedMass_pos h₁ h₂) g ht (div_pos two_pi_pos hL) hQ hK hS

/-- **From a finite Hamiltonian to the finite-time integral.** The cost of
omitting high transfers is separate from the cost of the reciprocal spacing.
The integration radius R can be varied without changing the mode set. -/
theorem finiteRate_spatial_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hR : 2 * (2 * π / L) ≤ R) (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    |L ^ 3 * finiteRate m₁ m₂ L g t p i S - rate μ 1 (kinetic μ ‖K‖) (fun _ => g) t| ≤
      cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R := by
  intro μ K
  exact (abs_sub_le _ (L ^ 3 * boxRate μ K g L t) _).trans
    (add_le_add (finiteRate_cutoff_le h₁ h₂ hL g ht p i hQ hKQ hS)
      (boxRate_error_le (reducedMass_pos h₁ h₂) g hL ht hR hKR))

/-- The finite-time error for the continuum contact rate at unit volume.
It is uniform in the incident wave number, including at zero. -/
def timeError (μ g t : ℝ) : ℝ :=
  12 * (density μ 1 1 * g ^ 2) / ℏ * √(2 * ℏ / t)

/-- **Leading coefficient against the golden rule.** At positive time the
error of the finite sum is bounded by the transfer cut-off, lattice and
continuum time errors, with no perturbation term. -/
theorem leadingRate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hR : 2 * (2 * π / L) ≤ R) (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    |L ^ 3 * finiteRate m₁ m₂ L g t p i S - 4 * π * a ^ 2 *
      ‖velocity m₁ L p - velocity m₂ L i‖| ≤
      cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t := by
  intro μ K g
  refine (abs_sub_le _ (pairRate m₁ m₂ a 1 ‖K‖ t) _).trans (add_le_add ?_ ?_)
  · rw [pairRate, div_one]
    exact finiteRate_spatial_le h₁ h₂ hL g ht p i hQ hKQ hS hR hKR
  · rw [← speed_relative h₁ h₂, ← norm_relativeVector h₁ h₂]
    simpa only [div_one, timeError, μ, g, K] using
      pairRate_error_le h₁ h₂ a zero_lt_one (norm_nonneg K) ht

/-- **Four-term bound against the golden rule.** For nonzero ε and coupling
εg the scaled exact coefficient differs from 4πa² times the relative speed
by at most the sum of the perturbation, cut-off, lattice and time errors.
F and the interaction norm in the perturbation term are evaluated at g.
No unknown discrepancy between a sum and an integral remains. -/
theorem totalRate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hR : 2 * (2 * π / L) ≤ R) (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    let F := finiteRate m₁ m₂ L g t p i S
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) -
      4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖| ≤
      L ^ 3 * scaledRateError ε t F (pairRemainder L g t p i S) +
        (cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t) := by
  exact (goldenRule_error_le h₁ h₂ hL a hε ht p i S).trans
    (add_le_add le_rfl (leadingRate_error_le h₁ h₂ hL a ht p i hQ hKQ hS hR hKR))

/-- **A family of finite boxes with a certified spatial error.** Fix a pair of
incoming modes. Scale both labels and the side length by n⁵ so that the
velocities stay fixed. Take the transfer cut-off and the integration radius
both equal to nQ, where Q = 2h + 4‖K‖ in the original box. The rate coefficient
of this finite sum is within a fixed constant divided by n of the continuum
integral at the same time. -/
theorem finiteRate_refine_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) {n : ℕ} (hn : 0 < n) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    let N := n ^ 5
    let S := cutoffCube (2 * π / (N * L)) (n * Q)
    |(N * L) ^ 3 * finiteRate m₁ m₂ (N * L) g t (N • p) (N • i) S -
      rate μ 1 (kinetic μ ‖K‖) (fun _ => g) t| ≤
        (cutoffError μ g t Q + latticeError μ K g t h Q) / n := by
  intro μ K h Q N S
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hN : 0 < N := pow_pos hn _
  have hL' : 0 < (N : ℝ) * L := by positivity
  have hh : 0 < h := div_pos two_pi_pos hL
  have hQ : 0 < Q := by unfold Q; positivity
  have he : 2 * π / (N * L) = h / (n : ℝ) ^ 5 := by
    unfold N h
    rw [Nat.cast_pow]
    field_simp
  have hs : 2 * π / (N * L) ≤ h := he.trans_le (div_le_self hh.le (one_le_pow₀ hn'))
  have hk : relativeVector m₁ m₂ (N * L) (N • p) (N • i) = K := by
    simp only [K, relativeVector, velocity_scale hN]
  have hq : 2 * h + 4 * ‖K‖ ≤ n * Q := le_mul_of_one_le_left hQ.le hn'
  have h2 : 2 * (2 * π / (N * L)) ≤ n * Q := by linarith only [hs, hq, norm_nonneg K]
  have hb := finiteRate_spatial_le h₁ h₂ hL' g ht (N • p) (N • i) h2
    (by rw [hk]; linarith only [hh, hq]) (covers_cutoffCube (div_pos two_pi_pos hL') _)
    h2 (by rw [hk]; linarith only [hs, hh, hq])
  dsimp only at hb
  rw [hk] at hb
  refine hb.trans ?_
  rw [he]
  exact spatialError_refine (reducedMass_pos h₁ h₂) K g ht hh hQ Q hn'

/-- The leading coefficient tends to the finite-time continuum integral
along this sequence of finite mode sets. Both the transfer cut-off and
the box side grow, with the incoming velocities held fixed. -/
theorem tendsto_finiteRate_refine (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (ht : 0 < t) (p i : Fin 3 → ℤ) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let h := 2 * π / L
    let Q := 2 * h + 4 * ‖K‖
    Tendsto (fun n : ℕ =>
      let N := n ^ 5
      let S := cutoffCube (2 * π / (N * L)) (n * Q)
      (N * L) ^ 3 * finiteRate m₁ m₂ (N * L) g t (N • p) (N • i) S) atTop
      (𝓝 (rate μ 1 (kinetic μ ‖K‖) (fun _ => g) t)) := by
  intro μ K h Q
  let B := cutoffError μ g t Q + latticeError μ K g t h Q
  have hb : Tendsto (fun n : ℕ => B / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact finiteRate_refine_le h₁ h₂ hL g ht p i hn

end
end PhyslibColdAtoms.Mixtures.Contact
