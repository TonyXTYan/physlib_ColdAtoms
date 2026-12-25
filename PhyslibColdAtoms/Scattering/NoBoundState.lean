/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WeakRadial

/-!
# No bound state without attraction

A radial wave with `u'' = W u` and `W ≥ 0` that vanishes at the core can only grow, so it is square integrable only if
it is zero. The coefficient `W` may jump.

* `RadialSolution.eq_zero_of_nonneg` : **such a wave is zero**.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

variable {W u p : ℝ → ℝ} {c : ℝ}

/-- **No bound state without attraction.** A solution of `u'' = W u` with `W ≥ 0` that vanishes at the core and is square
integrable is zero. -/
theorem RadialSolution.eq_zero_of_nonneg (h : RadialSolution W c u p) (hW : ∀ r, c < r → 0 ≤ W r)
    (h0 : Tendsto u (𝓝[>] c) (𝓝 0)) (h2 : IntegrableOn (fun r => u r ^ 2) (Ioi c)) {r : ℝ} (hr : c < r) : u r = 0 := by
  by_contra hne
  have hF : ∀ r, c < r → HasDerivAt (fun r => u r ^ 2) (2 * (u r * p r)) r := fun r hr =>
    ((h.hasDerivAt r hr).pow 2).congr_deriv (by simp; ring)
  have hFc : ContinuousOn (fun r => u r ^ 2) (Ioi c) := fun r hr => (hF r hr).continuousAt.continuousWithinAt
  have hpos : 0 < u r ^ 2 := by positivity
  -- the square grows somewhere
  obtain ⟨a, ha, har, hua⟩ : ∃ a, c < a ∧ a < r ∧ u a ^ 2 < u r ^ 2 := by
    have h3 : Tendsto (fun r => u r ^ 2) (𝓝[>] c) (𝓝 0) := by simpa using h0.pow 2
    obtain ⟨a, h4, h5, h6⟩ := ((h3.eventually_lt_const hpos).and
      (Ioo_mem_nhdsGT hr)).exists
    exact ⟨a, h5, h6, h4⟩
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope (fun r => u r ^ 2) (fun r => 2 * (u r * p r)) har
    (hFc.mono fun x hx => ha.trans_le hx.1) fun x hx => hF x (ha.trans hx.1)
  have hcs : c < s := ha.trans hs.1
  have hGs : 0 < u s * p s := by
    have : 0 < (u r ^ 2 - u a ^ 2) / (r - a) := div_pos (by linarith) (by linarith)
    linarith
  -- and never stops growing
  have hG : ∀ y, s ≤ y → u s * p s ≤ u y * p y := fun y hy => by
    have hcy := hcs.trans_le hy
    have hac := (h.ac_value hcs hcy).mul (h.ac s hcs y hcy)
    have h3 := hac.integral_deriv_eq_sub
    have h4 : 0 ≤ ∫ x in s..y, deriv (u * p) x := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hy ((ae_restrict_iff' measurableSet_Icc).2 ?_)
      filter_upwards [h.eq] with x hx hxm
      have hcx := hcs.trans_le hxm.1
      rw [((h.hasDerivAt x hcx).mul (hx hcx)).deriv]
      have := mul_nonneg (hW x hcx) (sq_nonneg (u x))
      show (0 : ℝ) ≤ p x * p x + u x * (W x * u x)
      nlinarith [mul_self_nonneg (p x)]
    rw [h3] at h4
    simpa using h4
  have hmono : MonotoneOn (fun r => u r ^ 2) (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s) (hFc.mono fun x hx => hcs.trans_le hx) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx; exact (hF x (hcs.trans hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hF x (hcs.trans hx)).deriv]
      linarith [hG x (le_of_lt hx)]
  have h5 : IntegrableOn (fun _ : ℝ => u r ^ 2) (Ioi r) := by
    refine Integrable.mono (h2.mono_set (Ioi_subset_Ioi hr.le)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact hmono hs.2.le (hs.2.le.trans (le_of_lt hx)) (le_of_lt hx)
  rw [integrableOn_const_iff] at h5
  rcases h5 with h5 | h5
  · exact hpos.ne' (eNorm_eq_zero.1 h5)
  · simp at h5

end PhyslibColdAtoms.Scattering
