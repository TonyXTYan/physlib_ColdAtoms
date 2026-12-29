/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.GrowingBoxes
import PhyslibColdAtoms.Mixtures.SpectralLimit

/-!
# Choosing time and cut-off for an arbitrary weak coupling sequence

## Overview

Suppose the box side L grows and the real coupling scale ε tends to
zero at an unspecified rate. Grow both the time and the cut-off by
the smaller of the fourth root of L and the inverse square root of
|ε|. The first bound makes t²/L vanish. The second makes εQ and
ε log t vanish. Neither sequence needs to be monotone.

## Key results

* `spectralGrowth_scales` verifies the mesh and coupling conditions.
* `exists_spectral_times_iff` characterises when the two conditions
  can be met by growing times and cut-offs.
* `tendsto_spectral_velocities_growth` gives the exact coefficient
  for the explicit choice with rounded incident velocities.

## Hypotheses

The side L tends to infinity and ε is eventually nonzero. Use positive
time and cut-off factors. For the collision limit the masses are positive
and the scattering length is real. The equivalence concerns the choice
of scales for a sufficient criterion, without asserting necessity for
convergence of the rate itself.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering
open scoped Topology

variable {L ε : ℕ → ℝ} {t₀ Q₀ : ℝ}

/-- Common factor by which to grow observation time and cut-off. -/
noncomputable def spectralGrowth (L ε : ℝ) : ℝ := min (√(√L)) (√|ε|)⁻¹

/-- **Explicit scales for any weak coupling sequence.** With r the
common factor, r²/L ≤ 1/√L and |ε| r ≤ √|ε| eventually. -/
theorem spectralGrowth_scales (hL : Tendsto L atTop atTop)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0) (he : Tendsto ε atTop (𝓝 0))
    (ht : 0 < t₀) (hQ : 0 < Q₀) :
    let r := fun n => spectralGrowth (L n) (ε n)
    let t := fun n => r n * t₀
    let Q := fun n => r n * Q₀
    Tendsto t atTop atTop ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0) := by
  intro r t Q
  have hs : Tendsto (fun n => √|ε n|) atTop (𝓝 0) := by
    simpa only [abs_zero, sqrt_zero] using he.abs.sqrt
  have hs' : Tendsto (fun n => √|ε n|) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, hε.mono fun _ h => sqrt_pos.2 (abs_pos.mpr h)⟩
  have hl := tendsto_sqrt_atTop.comp hL
  have hr : Tendsto r atTop atTop :=
    tendsto_inf_atTop _ (tendsto_sqrt_atTop.comp hl) hs'.inv_tendsto_nhdsGT_zero
  have ht' : Tendsto t atTop atTop := hr.atTop_mul_const ht
  have hQ' : Tendsto Q atTop atTop := hr.atTop_mul_const hQ
  have hp := (hr.eventually (eventually_gt_atTop 0)).and (hL.eventually (eventually_gt_atTop 0))
  have hm : Tendsto (fun n => r n ^ 2 / L n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hl.inv_tendsto_atTop
    · filter_upwards [hp] with n ⟨_, h⟩
      positivity
    filter_upwards [hp] with n ⟨h, hn⟩
    have hu : r n ≤ √(√(L n)) := min_le_left _ _
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.le hu 2) hn.le).trans_eq ?_
    change _ = (√(L n))⁻¹
    rw [sq_sqrt (sqrt_nonneg _)]
    have hls := sqrt_pos.mpr hn
    field_simp
    exact sq_sqrt hn.le
  have hw : Tendsto (fun n => ε n * r n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hs
    filter_upwards [hp, hε] with n ⟨h, _⟩ hn
    simp only [Function.comp_apply, abs_mul, abs_of_pos h]
    have hu : r n ≤ (√|ε n|)⁻¹ := min_le_right _ _
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq ?_
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr (abs_pos.mpr hn)).ne',
      mul_self_sqrt (abs_nonneg _)]
  refine ⟨ht', hQ', ?_, (spectral_scale_iff ht' hQ').mpr ⟨?_, ?_⟩⟩
  · simpa only [t, mul_pow, mul_div_right_comm, zero_mul] using hm.mul_const (t₀ ^ 2)
  · simpa only [Q, mul_assoc, zero_mul] using hw.mul_const Q₀
  have het : Tendsto (fun n => ε n * t n) atTop (𝓝 0) := by
    simpa only [t, mul_assoc, zero_mul] using hw.mul_const t₀
  rw [tendsto_zero_iff_abs_tendsto_zero] at het ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ het
  filter_upwards [ht'.eventually_ge_atTop 1] with n hn
  have ht₀ := zero_le_one.trans hn
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (log_nonneg hn), abs_of_nonneg ht₀]
  exact mul_le_mul_of_nonneg_left (log_le_self ht₀) (abs_nonneg _)

/-- **When can one choose the time and cut-off?** For a prescribed
growing side the scalar criterion admits some diverging time and
cut-off precisely for scales ε tending to zero. -/
theorem exists_spectral_times_iff (hL : Tendsto L atTop atTop)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0) :
    (∃ t Q : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n * (Q n + log (t n))) atTop (𝓝 0)) ↔ Tendsto ε atTop (𝓝 0) := by
  constructor
  · rintro ⟨t, Q, ht, hq, _, hw⟩
    refine (((spectral_scale_iff ht hq).mp hw).1.div_atTop hq).congr' ?_
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  · intro he
    exact ⟨_, _, spectralGrowth_scales hL hε he zero_lt_one zero_lt_one⟩

/-- **Exact coefficient for arbitrary growing boxes and weak coupling.**
The time and the cut-off share an explicit diverging factor. -/
theorem tendsto_spectral_velocities_growth {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    (hL : Tendsto L atTop atTop) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : Space3)
    (hε : ∀ᶠ n in atTop, ε n ≠ 0) (he : Tendsto ε atTop (𝓝 0)) :
    let r := fun n => spectralGrowth (L n) (ε n)
    let t := fun n => r n * t₀
    let Q := fun n => r n * Q₀
    let g := speciesCoupling m₁ m₂ a
    Tendsto (fun n =>
      let S := cutoffCube (2 * π / L n) (Q n)
      L n ^ 3 * (exactRate m₁ m₂ (L n) (ε n * g) (t n)
        (velocityLabel m₁ (L n) v₁) (velocityLabel m₂ (L n) v₂) S / ε n ^ 2))
      atTop (𝓝 (4 * π * a ^ 2 * ‖v₁ - v₂‖)) := by
  obtain ⟨hn, hq, hm, hw⟩ := spectralGrowth_scales hL hε he ht hQ
  exact tendsto_exactRate_spectral h₁ h₂ a hL hn hq hm
    (tendsto_relativeSpeed h₁ h₂ hL v₁ v₂) hε hw

end PhyslibColdAtoms.Mixtures.Contact
