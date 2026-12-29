/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.CoherentLimit
import PhyslibColdAtoms.Mixtures.GrowingBoxes

/-!
# Choosing the time, box and cut-off for prescribed velocities

## Overview

Round two fixed velocities to the nearest plane waves, one for each
species. Let the box side, time and cut-off grow as powers of n with
exponents α, β and γ. For α > 2β and positive β and γ, a coupling
scale c/nᵏ suffices for the collision limit whenever 2k > β + 5γ.

At linear time and cut-off the threshold for the bound is k > 3.
Taking the cut-off proportional to √n gives k > 7/4 instead. For
every k > 1/2 there is a positive cut-off exponent that works at
linear time. In all these cases the limit is the cross section
4πa² times the prescribed relative speed.

## Key results

* `tendsto_coherentCost_power_iff` characterises decay of the coherent cost.
* `tendsto_coherent_velocities_rpow` gives the exact rate for independent powers.
* `tendsto_coherent_velocities` chooses a cut-off exponent for each k > 1/2.

## Hypotheses

Both masses and all three scale factors are positive. The prefactor
c can have either sign and is nonzero. The criterion for the cost
assumes nonzero reference coupling and only concerns this upper bound.
The rate itself allows any real scattering length and equal velocities.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open scoped Topology

variable {m₁ m₂ α β γ k L₀ t₀ Q₀ c : ℝ}

/-- **Threshold for the coherent cost.** At and below the threshold
the cost fails to tend to zero. The exact rate could still converge. -/
theorem tendsto_coherentCost_power_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) {g : ℝ} (hg : g ≠ 0)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3) (hc : c ≠ 0) (k : ℝ) :
    let L := fun n : ℕ => (n : ℝ) ^ α * L₀
    let t := fun n : ℕ => (n : ℝ) ^ β * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ γ * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      perturbationCost (L n) (t n) (ε n) (coherentRemainder m₁ m₂ (L n) g (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S)) atTop (𝓝 0) ↔
        β + 5 * γ < 2 * k := by
  intro L t Q ε
  obtain ⟨hl, hn, hq, hm, hlog, _, hf⟩ := coherent_power_scales k hα hβ hγ hL ht hQ hc
  obtain ⟨hs, hd⟩ := eventually_cube_bounds hl hq
  exact (tendsto_coherentCost_zero_iff h₁ h₂ hg hl hn hq hm
    (tendsto_relativeSpeed h₁ h₂ hl v₁ v₂) hlog hs hd (ε := ε)).trans hf

/-- **Collision limit for independent powers.** Rounding the two
incident velocities works for real exponents and any scattering length. -/
theorem tendsto_coherent_velocities_rpow (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3) (hc : c ≠ 0)
    (hk : β + 5 * γ < 2 * k) :
    let L := fun n : ℕ => (n : ℝ) ^ α * L₀
    let t := fun n : ℕ => (n : ℝ) ^ β * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ γ * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  intro L t Q ε g
  obtain ⟨hl, hn, hq, hm, hlog, he, hf⟩ := coherent_power_scales k hα hβ hγ hL ht hQ hc
  exact tendsto_exactRate_coherent h₁ h₂ a hl hn hq hm
    (tendsto_relativeSpeed h₁ h₂ hl v₁ v₂) he
    (tendsto_coherent_near_of_ratio hq hlog (hf.mpr hk)) (hf.mpr hk)

/-- At linear time in a box of side n³L₀, choose γ halfway between
zero and (2k − 1)/5. The cut-off still diverges for every k > 1/2. -/
theorem tendsto_coherent_velocities (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3)
    (hc : c ≠ 0) (hk : 1 / 2 < k) :
    let L := fun n : ℕ => (n : ℝ) ^ 3 * L₀
    let t := fun n : ℕ => (n : ℝ) * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ ((2 * k - 1) / 10) * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  simpa only [Real.rpow_one, Real.rpow_ofNat] using
    tendsto_coherent_velocities_rpow h₁ h₂ a (by norm_num : 2 * (1 : ℝ) < 3) zero_lt_one
      (show 0 < (2 * k - 1) / 10 by linarith) hL ht hQ v₁ v₂ hc (k := k) (by linarith)

end PhyslibColdAtoms.Mixtures.Contact
