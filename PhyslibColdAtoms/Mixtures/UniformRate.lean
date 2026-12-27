/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.JointLimit

/-!
# Uniform convergence of the leading collision rate over a time interval

## Overview

In a growing periodic box the leading collision coefficient approaches
4πa²v, where v is the limiting relative speed. We can choose the observation
time anywhere between two times r and t that both tend to infinity. The
upper endpoint controls the resolution required of the momentum lattice.
The lower endpoint ensures that every observation is at a late time.

For any fixed tolerance, choose a time violating it in each box where
such a time exists. These choices still obey the hypotheses of the joint
limit, so eventually the whole interval satisfies the tolerance.

## Key results

* `tendsto_finiteRate_uniform` gives a common error tolerance throughout the interval.
* `eventually_finiteRate_le` gives an upper bound from log t to t.

## Hypotheses

Use one incident pair, positive masses, free kinetic energies and the
contact coupling g = 2πħ²a/μ. The side L, cut-off Q and times r and t grow
to infinity with r ≤ t eventually and t²/L tending to zero. The relative
speed has a finite limit, possibly zero. The transfer set eventually
covers all nonzero transfers through Q. Additional sites are unrestricted.
This result concerns the leading rate at the reference coupling g.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ v : ℝ} {L t Q r : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}

/-- **Uniform joint limit of the leading rate.** For every positive
tolerance, eventually every observation time in the growing interval
has scaled leading rate within that tolerance of 4πa²v. -/
theorem tendsto_finiteRate_uniform (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hr : Tendsto r atTop atTop) (hrt : ∀ᶠ n in atTop, r n ≤ t n) {δ : ℝ} (hδ : 0 < δ) :
    let g := speciesCoupling m₁ m₂ a
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (r n) (t n),
      |L n ^ 3 * finiteRate m₁ m₂ (L n) g s (p n) (i n) (S n) - 4 * π * a ^ 2 * v| < δ := by
  intro g
  let P := fun n s =>
    |L n ^ 3 * finiteRate m₁ m₂ (L n) g s (p n) (i n) (S n) - 4 * π * a ^ 2 * v| < δ
  have select (n : ℕ) : ∃ u : ℝ, (r n ≤ t n → u ∈ Set.Icc (r n) (t n)) ∧
      (P n u → ∀ s ∈ Set.Icc (r n) (t n), P n s) := by
    by_cases h : ∀ s ∈ Set.Icc (r n) (t n), P n s
    · exact ⟨t n, fun hrt => ⟨hrt, le_rfl⟩, fun _ => h⟩
    push Not at h
    obtain ⟨u, hu, hf⟩ := h
    exact ⟨u, fun _ => hu, fun hp => (hf hp).elim⟩
  choose u hu hall using select
  have hi : ∀ᶠ n in atTop, u n ∈ Set.Icc (r n) (t n) := hrt.mono hu
  have htop := tendsto_atTop_mono' atTop (hi.mono fun _ h => h.1) hr
  have hm : Tendsto (fun n => u n ^ 2 / L n) atTop (𝓝 0) := by
    have hl := hL.eventually (eventually_gt_atTop 0)
    refine squeeze_zero' ?_ ?_ hmesh
    · filter_upwards [hl] with n hn
      positivity
    · filter_upwards [hl, hi, htop.eventually (eventually_gt_atTop 0)] with n hn h hn'
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn'.le h.2 _) hn.le
  have h := tendsto_finiteRate_joint h₁ h₂ a hL htop hQ hm hv hS
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with n hn
  rw [Real.dist_eq] at hn
  exact hall n hn

/-- **A uniform upper bound at late times.** Once the box is large enough,
the whole interval from log t to t has leading coefficient at most 4πa²v + 1. -/
theorem eventually_finiteRate_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n)) :
    let g := speciesCoupling m₁ m₂ a
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (Real.log (t n)) (t n),
      L n ^ 3 * finiteRate m₁ m₂ (L n) g s (p n) (i n) (S n) ≤ 4 * π * a ^ 2 * v + 1 := by
  intro g
  have hr : Tendsto (fun n => log (t n)) atTop atTop := Real.tendsto_log_atTop.comp ht
  have hrt := (ht.eventually (eventually_ge_atTop 0)).mono fun _ hn => Real.log_le_self hn
  filter_upwards [tendsto_finiteRate_uniform h₁ h₂ a hL hQ hmesh hv hS hr hrt zero_lt_one]
    with n hn
  intro s hs
  exact (sub_lt_iff_lt_add'.mp (abs_lt.mp (hn s hs)).2).le

end PhyslibColdAtoms.Mixtures.Contact
