/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.SpectralRate

/-!
# Uniform convergence of the exact collision rate

## Overview

Consider a range of observation times from r to t. Use the latest
time to control the mesh and coupling errors and the earliest time
to control the finite observation error. This gives a single error
bound for the whole interval. It also holds for every smaller nonzero
coupling scale of either sign, every pair of incident labels below a
speed bound, and all admissible sets of transfers.

The reference coefficient 4πa²v uses the actual relative speed v
of the two incident modes at each size of the box. No convergence
of the incident velocities is necessary.

## Key results

* `tendsto_exactRate_spectral_uniform` gives an eventual error below
  any positive tolerance simultaneously for all these choices.

## Hypotheses

Fix positive masses, a real scattering length, a nonnegative speed
bound and a bound on the site count per (LQ)³. Take L, Q, r and t to
infinity, r ≤ t eventually, t²/L → 0 and ε(Q + log t) → 0. Each set
covers the nonzero transfers through Q and counts the incident mode
once. The actual scale η satisfies 0 < |η| ≤ |ε|.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open scoped Topology

/-- **Uniform golden rule for the exact one-pair evolution.** The
same index works for all times in the stated interval, all allowed
labels and transfer sets and both signs of the coupling. -/
theorem tendsto_exactRate_spectral_uniform {m₁ m₂ V δ : ℝ} {L t Q r ε : ℕ → ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hV : 0 ≤ V) (D : ℝ)
    (hL : Tendsto L atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hr : Tendsto r atTop atTop) (hrt : ∀ᶠ n in atTop, r n ≤ t n)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hweak : Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0)) (hδ : 0 < δ) :
    let g := speciesCoupling m₁ m₂ a
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (r n) (t n),
      ∀ {η : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
      η ≠ 0 → |η| ≤ |ε n| → ‖velocity m₁ (L n) p - velocity m₂ (L n) i‖ ≤ V →
      Covers (2 * π / L n) (Q n) S →
      ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L n * Q n) ^ 3 ≤ D →
      |L n ^ 3 * (exactRate m₁ m₂ (L n) (η * g) s p i S / η ^ 2) -
        4 * π * a ^ 2 * ‖velocity m₁ (L n) p - velocity m₂ (L n) i‖| < δ := by
  intro g
  obtain ⟨R, b, C, hR, hb, hc, hu⟩ := exists_spectralRate_error_le h₁ h₂ a hV D
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop hL
  have ha := hweak.abs
  rw [abs_zero] at ha
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp hr)
  have he := ((hmesh.add hs).add ha).const_mul C
  rw [add_zero, add_zero, mul_zero] at he
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hh.eventually_lt_const zero_lt_one,
    hQ.eventually_ge_atTop R, hr.eventually_ge_atTop 1, hr.eventually_ge_atTop (ℏ : ℝ),
    hrt, hmesh.eventually_lt_const zero_lt_one, ha.eventually_lt_const hb,
    he.eventually_lt_const hδ] with n hl hh' hq hr' hbar hrt' hm hw he'
  intro s hst η p i S hη hsη hv hS hd
  have hr₀ := zero_lt_one.trans_le hr'
  have ht₁ := hr'.trans hrt'
  have hs₁ := hr'.trans hst.1
  have hs₀ := zero_lt_one.trans_le hs₁
  have hq₀ := hR.trans_le hq
  have hx : s ^ 2 / L n ≤ t n ^ 2 / L n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hs₀.le hst.2 2) hl.le
  have hy : 1 / √s ≤ 1 / √(r n) :=
    one_div_le_one_div_of_le (sqrt_pos.mpr hr₀) (sqrt_le_sqrt hst.1)
  have hz : |η| * (Q n + log s) ≤ |ε n * (Q n + log (t n))| := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hq₀.le (log_nonneg ht₁))]
    exact mul_le_mul hsη (add_le_add le_rfl (Real.log_le_log hs₀ hst.2))
      (add_nonneg hq₀.le (log_nonneg hs₁)) (abs_nonneg _)
  refine (hu hl hh'.le hs₁ (hbar.trans hst.1) (hx.trans hm.le) hq hv hS hd hη
    (hz.trans hw.le)).trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hz) hc.le) he'

end PhyslibColdAtoms.Mixtures.Contact
