/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidAllowance
import PhyslibColdAtoms.Scattering.RapidPenalty
import PhyslibColdAtoms.Scattering.RapidPlanes
import PhyslibColdAtoms.Scattering.StripSensitivity

/-!
# Lower limit on sufficient trial counts with the endpoint estimate

## Overview

With the inverse seventh power bound on squared flight error,
724,811,744,429 pairs cannot meet the tuned inequality. This includes
every permitted width and turn count, every positive time and every
setting of the four positive error parameters. The next integer
is attained by a single strip. The same method places an upper limit
on the CHSH excess floor.

## Key results

* `StripDesign.Tuned.rapid_count_bound` gives the common lower bound
  on the sufficient integer count.
* `StripDesign.Tuned.rapid_excess_bound` bounds all guaranteed floors
  under this analysis.

## Hypotheses

Centred symmetric turns inside the detuning interval, common positive
phase half-width at most 0.3 radians and the stated hard-sphere
allowance including preparation error. The comparison uses the two
available second moment bounds for the shared-calibration experiment.
It constrains these estimates alone.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign.Tuned

noncomputable section

variable {D : StripDesign} (E : Tuned D D.rapid)

private lemma fraction_pos : 0 < E.fraction := by
  have := E.T_pos
  have := D.share_pos
  unfold fraction
  positivity

-- A competitive target requires at least 0.8 in amplitude. Even the
-- largest joint weight of three or more strips cannot meet it.
private lemma one_strip (hh : 0.8 ≤ √D.share * √E.T) : D.radius = 0 := by
  have hr : √E.T ≤ 1.383 := by
    linarith only [E.relax.1, Real.sqrt_nonneg D.rapid.cost]
  by_contra h
  have hs : √D.share ≤ 0.4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt D.share_pos.le]
    exact (D.share_multi h).trans (by norm_num)
  linarith only [hh, mul_le_mul hs hr (Real.sqrt_nonneg E.T) (by norm_num)]

private lemma cube_share (D : StripDesign) : 3 * D.share - 2 ≤ D.share ^ 3 := by
  have hp := D.share_pos
  linarith only [mul_nonneg (sq_nonneg (D.share - 1))
    (by positivity : 0 ≤ D.share + 2)]

private lemma no_smaller :
    724811744429 * E.fraction * E.z ^ 2 < 1536 * E.v := by
  by_contra! h
  have h' : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2 := by
    linarith only [h, mul_nonneg E.fraction_pos.le (sq_nonneg E.z)]
  have hk : 0.02886310847029780 * E.v ≤ D.share * E.T * E.z ^ 2 := by
    unfold fraction at h
    ring_nf at h
    linarith only [h, E.moment_le]
  have ht := E.weight_target_of_sq h' (by norm_num) hk (P := ratePlane) ratePlane_sq
  unfold ratePlane at ht
  have hr := E.one_strip (by linarith only [ht, Real.sqrt_nonneg E.δ, Real.sqrt_nonneg E.ρ])
  have hd : (0.577192685433617 * D.width + 0.00008774703342181) ^ 2 ≤
      D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2 := by
    linarith only [sq_nonneg (D.width - 0.003555874), sq_nonneg (D.width - 0.003555875)]
  obtain ⟨hy, hc⟩ := E.required (by norm_num) (by norm_num) (by norm_num) hd ht
  linarith only [hc, D.rapid_penalty hy (D.rapid_lower hr), cube_share D, D.share_le,
    D.positive, Real.sqrt_nonneg D.rapid.cost]

/-- Lower bound across the whole family using the inverse seventh
power allowance. The threshold is for a prespecified product test. -/
theorem rapid_count_bound {n : ℕ} (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    724811744430 ≤ n := by
  by_contra! h
  have h' : (n : ℝ) ≤ 724811744429 := by
    exact_mod_cast (show n ≤ 724811744429 by omega)
  exact E.no_smaller.not_ge
    (hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' E.fraction_pos.le) (sq_nonneg _)))

/-- Upper limit on the excess floor under the same rule. -/
theorem rapid_excess_bound : E.fraction * E.z < 0.000000010486643011932 := by
  by_contra! h
  unfold fraction at h
  ring_nf at h
  have hk : 0.14282807782251384 ≤ D.share * E.T * E.z := by linarith only [h]
  have ht := E.excess_target_of_sq (by norm_num) hk (P := signalPlane) signalPlane_sq
  unfold signalPlane at ht
  have hr := E.one_strip (by linarith only [ht, Real.sqrt_nonneg E.δ, Real.sqrt_nonneg E.ρ])
  have hd : (0.577199938679055 * D.width + 0.00008772092503165) ^ 2 ≤
      D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2 := by
    linarith only [sq_nonneg (D.width - 0.003644258), sq_nonneg (D.width - 0.003644259)]
  obtain ⟨hy, hc⟩ := E.required (by norm_num) (by norm_num) (by norm_num) hd ht
  linarith only [hc, D.rapid_excess_penalty hy (D.rapid_lower hr), cube_share D, D.share_le,
    D.positive, Real.sqrt_nonneg D.rapid.cost]

end

end PhyslibColdAtoms.Scattering.StripDesign.Tuned
