/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.JointLimit
import PhyslibColdAtoms.Mixtures.PhaseEstimate

/-!
# Joint collision limit with the free phases retained

## Overview

In each finite periodic box start with two incident plane waves and
evolve them with the full contact Hamiltonian. Sum the probabilities
of all nonzero transfers and divide by the observation time. Scale this
rate at coupling εg by L³/ε².

The incoming relative speed may approach any finite value v. This keeps
the incident wave number bounded. Split off a fixed cube large enough
to contain the possible resonant transfers. The sum of phase weights
per unit volume is bounded by a term proportional to t in this cube
and a term proportional to Q outside. The squared state error therefore
costs a vanishing amount when ε²t³Q³ and ε²tQ⁵ both tend to zero.

## Key results

* `phase_totalRate_le` bounds the error at finite parameters without a mode sum.
* `tendsto_exactRate_phase_of_count` gives the exact limit for general transfer sets.
* `tendsto_exactRate_phase` specialises the result to the rounded cube.

## Hypotheses

Use one atom of each species, positive masses, diagonal free kinetic
energies and a real mixed contact coupling with reference value g = 2πħ²a/μ
for reduced mass μ. The side L, time t and cut-off Q tend to infinity,
t²/L tends to zero and ε is eventually nonzero. Both perturbation scales
above must vanish. Include all nonzero transfers through Q and keep the
number of sites per (LQ)³ bounded. These conditions suffice for the limit.
No necessity for the dynamics or fixed-coupling limit is asserted.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ : ℝ}

/-- **Finite error with cancellation.** The leading discrepancy E
accounts for truncation, the lattice and finite time. B bounds the
squared remainder cost and the square root bounds the interference.
The same radius R controls the lattice estimate and the phase estimate. -/
theorem phase_totalRate_le {L t Q R D ε : ℝ} {S : Finset (Fin 3 → ℤ)}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (hQ : 2 * (2 * π / L) ≤ Q)
    (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q) (hS : Covers (2 * π / L) Q S)
    (hD : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D)
    (hR : 2 * (2 * π / L) ≤ R) (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t
    let B := phaseCostBound μ L t Q R D g ε
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  exact coefficient_target_of_state h₁ h₂ hL _ hε ht p i S
    (pairStateError_scaled_le_phase h₁ h₂ hL _ ε ht.le p i S)
    (leadingRate_error_le h₁ h₂ hL a ht p i hQ hKQ hS hR hKR)
    (phaseCost_le h₁ h₂ hL ht hq hr _ ε p i S (hKR.trans (sub_le_self _ (by positivity))) hD)

variable {v : ℝ} {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}

/-- **Golden rule with a bounded number of sites per (LQ)³.** All
nonzero transfers through Q are retained. Additional sites may have
arbitrary momenta. The conditions ε²t³Q³ → 0 and ε²tQ⁵ → 0 allow
independent growth of observation time and cut-off. -/
theorem tendsto_exactRate_phase_of_count (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    {D : ℝ} (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  intro g
  let μ := reducedMass m₁ m₂
  let K := fun n => relativeVector m₁ m₂ (L n) (p n) (i n)
  let k := μ * v / ℏ
  have hk : Tendsto (fun n => ‖K n‖) atTop (𝓝 k) := by
    simp only [K, norm_relativeVector h₁ h₂, relative, RelativeStates.incoming]
    exact (hv.const_mul μ).div_const _
  let R := 4 * |k| + 1
  have hr : 0 < R := by unfold R; positivity
  have hrad : ∀ᶠ n in atTop, 4 * ‖K n‖ < R :=
    (hk.const_mul 4).eventually (gt_mem_nhds (by unfold R; linarith [le_abs_self k]))
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hn := ht.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  refine tendsto_exactRate_of_state h₁ h₂ g L t ε p i S (hl.and (hn.and hε))
    (tendsto_finiteRate_joint h₁ h₂ a hL ht hQ hmesh hv hS)
    (δ := fun n => phaseRemainder m₁ m₂ (L n) g (t n) (p n) (i n) (S n)) ?_ ?_
  · filter_upwards [hl, hn] with n hln htn
    exact pairStateError_scaled_le_phase h₁ h₂ hln g (ε n) htn.le (p n) (i n) (S n)
  · refine squeeze_zero' ?_ ?_ (tendsto_phaseCostBound μ R D g hL ht hQ hnear hfar)
    · filter_upwards [hl, hn] with n hln htn
      unfold perturbationCost
      positivity
    · filter_upwards [hl, hn, hq, hrad, hcount] with n hln htn hqn hrn hd
      exact phaseCost_le h₁ h₂ hln htn hqn hr g (ε n) (p n) (i n) (S n) hrn.le hd

/-- **Exact collision limit in the rounded cube.** The coverage and
count hypotheses follow from the cube geometry. The limiting speed
may vanish and the coupling scale can have either sign. -/
theorem tendsto_exactRate_phase (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * v)) := by
  have hl := hL.eventually (eventually_gt_atTop 0)
  have hq := hQ.eventually (eventually_gt_atTop 0)
  have hd := tendsto_cutoffCube_density (hl.and hq) (hL.atTop_mul_atTop₀ hQ)
  refine tendsto_exactRate_phase_of_count h₁ h₂ a hL ht hQ hmesh hv hε hnear hfar
    (S := fun n => cutoffCube (2 * π / L n) (Q n))
    (hl.mono fun n h => covers_cutoffCube (div_pos two_pi_pos h) (Q n))
    (D := (1 / π) ^ 3 + 1) ?_
  filter_upwards [hd.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  rw [Finset.card_insert_of_mem (zero_mem_cutoffCube _ _)]
  exact hn.le

end PhyslibColdAtoms.Mixtures.Contact
