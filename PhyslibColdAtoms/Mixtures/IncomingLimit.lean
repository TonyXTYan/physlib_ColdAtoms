/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.IncomingCost
import PhyslibColdAtoms.Mixtures.JointLimit

/-!
# The golden rule for a single incoming plane wave

## Overview

For a distinguishable pair in a periodic cube, the interaction sends the
incident ket into d orthogonal modes of equal amplitude. The first factor
in the Dyson bound is therefore smaller by √d than the operator norm.
After multiplication of the rate by L³/ε² the squared remainder costs
at most a constant times ε²t³Q⁹ when d/(LQ)³ is bounded.

The leading sum already converges if the reciprocal lattice resolves
the line shape and the cut-off includes the relevant transfers. Applying
the new remainder estimate gives the same limit for the exact evolution
without an explicit volume factor in the condition on the coupling.

## Key results

* `incoming_totalRate_le` gives a finite error bound without a mode sum.
* `tendsto_exactRate_incoming_of_count` allows any transfer sets with
  the required coverage and a bounded number of sites per (LQ)³.
* `tendsto_exactRate_incoming` gives the result for the rounded cube.

## Hypotheses

There is one atom of each species with positive masses, diagonal kinetic
energies and mixed contact coupling εg, where g = 2πħ²a/μ and μ is the
reduced mass. In the limit the relative speed tends to v, the side L,
time t and cut-off Q grow to infinity, t²/L and ε²t³Q⁹ tend to zero,
and ε is eventually nonzero. These are sufficient conditions. The
argument gives no fixed nonzero coupling limit.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ : ℝ}

/-- **Finite error for an incident plane wave.** Take transfers inside
the rounded cube that include every nonzero site of length at most Q.
E accounts for truncation, mesh and time. B bounds the contribution from
the squared state error. The cross term accounts for interference. -/
theorem incoming_totalRate_le {L t Q R ε : ℝ} {S : Finset (Fin 3 → ℤ)}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hsub : S ⊆ cutoffCube (2 * π / L) Q) (hR : 2 * (2 * π / L) ≤ R)
    (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t
    let B := incomingCubeBound L t Q g ε
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  exact coefficient_incoming_target_le h₁ h₂ hL _ hε ht p i S
    (leadingRate_error_le h₁ h₂ hL a ht p i hQ hKQ hS hR hKR)
    (incomingCost_le_of_subset hL ht hq _ ε p i hsub)

variable {v : ℝ} {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}

/-- **Exact joint limit with a bound on the number of modes.** Include all
nonzero transfers through Q. Additional sites may be at arbitrary momenta
if the total count, including the origin, divided by (LQ)³ stays bounded. -/
theorem tendsto_exactRate_incoming_of_count (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) atTop (𝓝 0))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    {D : ℝ} (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hn := ht.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  refine tendsto_exactRate_of_incomingCost h₁ h₂ g L t ε p i S (hl.and (hn.and hε))
    (tendsto_finiteRate_joint h₁ h₂ a hL ht hQ hmesh hv hS) ?_
  have hb := hweak.mul_const (g ^ 4 * D ^ 3 / (4 * ℏ ^ 4))
  rw [zero_mul] at hb
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [hl, hn] with n h₁' h₂'
    unfold perturbationCost
    positivity
  · filter_upwards [hl, hn, hq, hcount] with n h₁' h₂' h₃' hd
    rw [incomingCost_factor h₁' h₂' h₃']
    gcongr

/-- **Golden rule with the incoming-state bound.** The rounded cube of
transfer labels needs only t²/L → 0 and ε²t³Q⁹ → 0 in addition to the
three diverging scales, convergence of the relative speed and eventual
nonvanishing of ε. The limiting speed may be zero. -/
theorem tendsto_exactRate_incoming (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hweak : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  have hd := tendsto_cutoffCube_density (hl.and hq) (hL.atTop_mul_atTop₀ hQ)
  refine tendsto_exactRate_incoming_of_count h₁ h₂ a hL ht hQ hmesh hv hε hweak
    (S := fun n => cutoffCube (2 * π / L n) (Q n))
    (hl.mono fun n h => covers_cutoffCube (div_pos two_pi_pos h) (Q n))
    (D := (1 / π) ^ 3 + 1) ?_
  filter_upwards [hd.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  rw [Finset.card_insert_of_mem (zero_mem_cutoffCube _ _)]
  exact hn.le

end PhyslibColdAtoms.Mixtures.Contact
