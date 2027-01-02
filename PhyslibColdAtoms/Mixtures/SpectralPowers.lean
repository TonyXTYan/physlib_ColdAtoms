/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.GrowingBoxes
import PhyslibColdAtoms.Mixtures.SpectralLimit

/-!
# Weaker coupling conditions for rounded incident velocities

## Overview

Take L, t and Q proportional to n^α, n^β and n^γ. When α > 2β and the
exponents are positive, the bounded energy interval estimate applies
to a coupling scale c/n^k for every k > γ. For t and Q proportional to
n this gives every k > 1. Choosing γ = k/2 admits every k > 0.

With Q = log t, it suffices that ε log t → 0. In particular, at any
growing times consistent with the mesh condition one can take
ε = c/(log t)².

## Key results

* `tendsto_spectral_velocities_rpow` handles independent powers.
* `tendsto_spectral_velocities` supplies a cut-off for every k > 0.
* `tendsto_spectral_velocities_log` takes a logarithmic cut-off.
* `tendsto_spectral_velocities_log_sq` gives a concrete logarithmic scale.

## Hypotheses

The masses and scale factors for the box, time and cut-off are positive.
The scattering length is real, and the two incident velocities are
arbitrary and may agree. Take c nonzero, of either sign, in the explicit
examples. In the logarithmic regime L and t tend to infinity with
t²/L → 0. All exponent restrictions suffice for convergence of the exact
coefficient. Necessity in `spectral_power_weak_iff` refers only to the
scalar condition on ε, Q and t.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open scoped Topology

variable {m₁ m₂ α β γ k L₀ t₀ Q₀ c : ℝ}

/-- **Collision limit for independent powers.** Rounding the two
incident velocities works for real exponents and any scattering length. -/
theorem tendsto_spectral_velocities_rpow (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3) (hc : c ≠ 0)
    (hk : γ < k) :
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
  obtain ⟨hl, hn, hq, hm, he, hf⟩ := spectral_power_weak_iff k hα hβ hγ hL ht hQ hc
  exact tendsto_exactRate_spectral h₁ h₂ a hl hn hq hm
    (tendsto_relativeSpeed h₁ h₂ hl v₁ v₂) he (hf.mpr hk)

/-- At linear time in a box of side n³L₀, taking γ = k/2 gives a
diverging cut-off for any positive decay exponent k. -/
theorem tendsto_spectral_velocities (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3)
    (hc : c ≠ 0) (hk : 0 < k) :
    let L := fun n : ℕ => (n : ℝ) ^ 3 * L₀
    let t := fun n : ℕ => (n : ℝ) * t₀
    let Q := fun n : ℕ => (n : ℝ) ^ (k / 2) * Q₀
    let ε := fun n : ℕ => c / (n : ℝ) ^ k
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  simpa only [Real.rpow_one, Real.rpow_ofNat] using
    tendsto_spectral_velocities_rpow h₁ h₂ a (by norm_num : 2 * (1 : ℝ) < 3) zero_lt_one
      (half_pos hk) hL ht hQ v₁ v₂ hc (half_lt_self hk)

variable {L t ε : ℕ → ℝ}

/-- **Logarithmic cut-off.** An arbitrary eventually nonzero scale
with ε log t → 0 suffices for this choice of Q. -/
theorem tendsto_spectral_velocities_log (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0)) (v₁ v₂ : Space3)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0)
    (hs : Tendsto (fun n => ε n * log (t n)) atTop (𝓝 0)) :
    let Q := fun n => log (t n)
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  obtain ⟨hq, hw, _⟩ := spectral_log_scales hL ht hmesh hs
  exact tendsto_exactRate_spectral h₁ h₂ a hL ht hq hmesh
    (tendsto_relativeSpeed h₁ h₂ hL v₁ v₂) hε hw

/-- At scale c/(log t)² the product ε log t goes to zero even for
time sequences growing more slowly than every positive power of n. -/
theorem tendsto_spectral_velocities_log_sq (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0)) (v₁ v₂ : Space3)
    (hc : c ≠ 0) :
    let Q := fun n => log (t n)
    let ε := fun n => c / Q n ^ 2
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  intro Q ε g
  have hq : Tendsto Q atTop atTop := tendsto_log_atTop.comp ht
  have hp := hq.eventually (eventually_gt_atTop 0)
  refine tendsto_spectral_velocities_log h₁ h₂ a hL ht hmesh v₁ v₂ (ε := ε) ?_ ?_
  · filter_upwards [hp] with n hn
    exact div_ne_zero hc (pow_ne_zero 2 hn.ne')
  refine ((tendsto_const_nhds (x := c)).div_atTop hq).congr' ?_
  filter_upwards [hp] with n hn
  change c / Q n = c / Q n ^ 2 * Q n
  field_simp

end PhyslibColdAtoms.Mixtures.Contact
