/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentBounds
import PhyslibColdAtoms.Mixtures.CoherentRemainder
import PhyslibColdAtoms.Mixtures.CoherentScaling

/-!
# The joint collision limit with interference

## Overview

Start in one plane wave of each species and evolve the pair with the
full contact Hamiltonian at coupling εg. The observable is the rate
of transfer out of the incident pair, multiplied by L³/ε². Its limit
is the distinguishable cross section times the limiting relative speed.

The sum of phase weights inside a fixed cube costs at most a constant
times log t per unit volume. The rest contributes at most a constant
times the cut-off Q. The resulting sufficient conditions on the coupling
are ε²tQ³(log t)² → 0 and ε²tQ⁵ → 0. Time and cut-off may grow at
different rates.

When log t / Q tends to zero, the coherent weight per unit volume is
also bounded below by a positive constant times Q. In that case the
second condition alone characterises decay of the coherent cost at
nonzero reference coupling.

## Key results

* `coherent_totalRate_le` bounds the finite error against the collision coefficient.
* `tendsto_coherentCost` gives two sufficient conditions.
* `tendsto_coherentCost_zero_iff` identifies the threshold when log t / Q → 0.
* `tendsto_exactRate_coherent_of_count` gives the exact coefficient for
  general sets of transfers with a bound on the count.
* `tendsto_exactRate_coherent` specialises to the rounded cube.

## Hypotheses

Use positive masses, free kinetic energies and real contact coupling.
The side L, time t and cut-off Q grow with t²/L → 0 and the relative
speed converges, possibly to zero. Include all nonzero transfers through
Q and bound the number of sites including zero per (LQ)³. For the exact
rate take g = 2πħ²a/μ with scattering length a and reduced mass μ and
assume ε eventually nonzero. The criterion for the cost gives no lower
bound on the true error. The result does not address a fixed coupling.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}
  {S : ℕ → Finset (Fin 3 → ℤ)}

/-- **Finite error against the cross section times speed.** Evaluate
the coherent sum on the actual set of modes. This avoids a separate
upper bound on the site count in the finite estimate. The leading
error E accounts for truncation, the lattice and finite time. -/
theorem coherent_totalRate_le {L t Q R ε : ℝ} {S : Finset (Fin 3 → ℤ)}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hR : 2 * (2 * π / L) ≤ R) (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t
    let B := perturbationCost L t ε (coherentRemainder m₁ m₂ L g t p i S)
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  exact coefficient_target_of_state h₁ h₂ hL _ hε ht p i S
    (pairStateError_scaled_le_coherent h₁ h₂ hL _ ε ht.le p i S)
    (leadingRate_error_le h₁ h₂ hL a ht p i hQ hKQ hS hR hKR) le_rfl

private lemma cost_tendsto_iff (m₁ m₂ g : ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ))
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop) :
    let d := fun n => ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3
    let W := fun n => coherentWeight (reducedMass m₁ m₂)
      (relativeVector m₁ m₂ (L n) (p n) (i n)) (2 * π / L n) (t n) (insert 0 (S n)) / L n ^ 3
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (coherentRemainder m₁ m₂ (L n) g (t n) (p n) (i n) (S n))) atTop (𝓝 0) ↔
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * (g ^ 4 / ℏ ^ 2 * d n * W n ^ 2))
      atTop (𝓝 0) := by
  intro d W
  refine tendsto_congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0),
    hQ.eventually (eventually_gt_atTop 0)] with n hl htn hq
  exact coherentCost_factor m₁ m₂ hl htn hq g (ε n) (p n) (i n) (S n)

private lemma eventual_count_bounds (hL : Tendsto L atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n)) :
    ∀ᶠ n in atTop, (1 / (4 * π)) ^ 3 ≤
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 := by
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hQ.eventually (eventually_gt_atTop 4),
    hh.eventually (gt_mem_nhds zero_lt_one), hS] with n hl hq hm hs
  exact density_lower_of_covers hl (by linarith) (by linarith) hs

/-- **Decay of the coherent cost.** The near term involves log t in
place of t. The distant transfers still require ε²tQ⁵ to vanish. -/
theorem tendsto_coherentCost (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0))
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (coherentRemainder m₁ m₂ (L n) g (t n) (p n) (i n) (S n))) atTop (𝓝 0) := by
  obtain ⟨b, C, E, _, hw⟩ := eventually_coherentWeight_bounds h₁ h₂ hL ht hQ hmesh hv hS hcount
  refine (cost_tendsto_iff m₁ m₂ g p i S hL ht hQ).mpr
    (tendsto_coherentCost_of_log (D := D) g ht hQ ?_ (hw.mono fun _ h => h.2) hnear hfar)
  exact ((eventual_count_bounds hL hQ hS).mono fun _ h => le_trans (by positivity) h).and hcount

/-- **Sharpness for the coherent bound.** If Q dominates log t, the
energy projection makes ε²tQ⁵ → 0 necessary as well as sufficient for
the actual coherent cost to vanish. This cost is an upper estimate
for the squared remainder in the scaled rate. -/
theorem tendsto_coherentCost_zero_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) {g : ℝ} (hg : g ≠ 0)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hlog : Tendsto (fun n => log (t n) / Q n) atTop (𝓝 0))
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (coherentRemainder m₁ m₂ (L n) g (t n) (p n) (i n) (S n))) atTop (𝓝 0) ↔
    Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0) := by
  obtain ⟨b, C, E, hb, hw⟩ := eventually_coherentWeight_bounds h₁ h₂ hL ht hQ hmesh hv hS hcount
  have hd := eventual_count_bounds hL hQ hS
  have hc : 0 < (1 / (4 * π)) ^ 3 := by positivity
  refine (cost_tendsto_iff m₁ m₂ g p i S hL ht hQ).trans ?_
  exact tendsto_coherentCost_iff_of_log hg hc hb ht hQ
    ((hd.mono fun _ h => hc.le.trans h).and hcount) (hw.mono fun _ h => h.2) hd
    (hw.mono fun _ h => h.1) hlog

/-- **Joint limit for general sets of transfers.** The incident speed
can approach any finite limit. Extra transfers beyond Q have arbitrary
locations subject only to the bound on the number of sites. -/
theorem tendsto_exactRate_coherent_of_count (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0))
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hn := ht.eventually (eventually_gt_atTop 0)
  refine tendsto_exactRate_of_state h₁ h₂ g L t ε p i S (hl.and (hn.and hε))
    (tendsto_finiteRate_joint h₁ h₂ a hL ht hQ hmesh hv hS) ?_
    (tendsto_coherentCost h₁ h₂ g hL ht hQ hmesh hv hnear hfar hS hcount)
  filter_upwards [hl, hn] with n hln htn
  exact pairStateError_scaled_le_coherent h₁ h₂ hln g (ε n) htn.le (p n) (i n) (S n)

/-- The rounded cube covers all transfers through Q. The normalised
count, including the origin once, is eventually at most 1 + 1/π³. -/
theorem eventually_cube_bounds (hL : Tendsto L atTop atTop) (hQ : Tendsto Q atTop atTop) :
    let S := fun n => cutoffCube (2 * π / L n) (Q n)
    (∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n)) ∧
      ∀ᶠ n in atTop, ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤
        (1 / π) ^ 3 + 1 := by
  intro S
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  have hd := tendsto_cutoffCube_density (hl.and hq) (hL.atTop_mul_atTop₀ hQ)
  refine ⟨hl.mono fun n h => covers_cutoffCube (div_pos two_pi_pos h) (Q n), ?_⟩
  filter_upwards [hd.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  rw [Finset.card_insert_of_mem (zero_mem_cutoffCube _ _)]
  exact hn.le

/-- **Exact coefficient in the rounded cube.** Both time and cut-off
can be chosen independently, subject to the mesh and coupling conditions.
The scale ε may change sign along the sequence. -/
theorem tendsto_exactRate_coherent (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * log (t n) ^ 2) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  obtain ⟨hs, hd⟩ := eventually_cube_bounds hL hQ
  exact tendsto_exactRate_coherent_of_count h₁ h₂ a hL ht hQ hmesh hv hε hnear hfar hs hd

end PhyslibColdAtoms.Mixtures.Contact
