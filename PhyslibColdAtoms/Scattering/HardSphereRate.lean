/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FarOutNorm
import PhyslibColdAtoms.Scattering.SettlingRate

/-!
# A numerical settling rate for the unit hard sphere

## Overview

Outside a hard sphere the potential vanishes. The comparison wave is cut off near the core
to meet the boundary condition. For wave numbers from `1/8` to `1/2` we evaluate the bound for this
error and the source it creates. The result bounds the L² error of the measured momenta
by `10⁷ M / t`, where `M` bounds the final amplitude and its first two radial derivatives.

## Key results

* `unitSphere_settlingRate_bound` isolates the contribution of the cut between radii 2 and 3.
* `unitSphere_settlingRate_le` bounds the coefficient of `M / t` by `10⁷`.

## Hypotheses

The core radius and the coefficient of the kinetic energy are both one. The potential
outside the core is zero. This conservative estimate gives a sufficient waiting time.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

private lemma shell_volume_bound : Real.sqrt (volume.real (shell (1 / 8) (1 / 2))) ≤ 3 := by
  have hs : shell (1 / 8) (1 / 2) ⊆ Metric.ball (0 : Space3) 1 :=
    fun _ h => mem_ball_zero_iff.mpr (lt_of_le_of_lt h.2 (by norm_num))
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, (measureReal_mono hs measure_ball_lt_top.ne).trans ?_⟩
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  linarith [Real.pi_lt_d2]

private lemma waveNorm_lower : 15.6 ≤ waveNorm := by
  refine le_of_sq_le_sq ?_ waveNorm_nonneg
  rw [waveNorm_sq]
  refine le_trans (b := (2 * 3.14 : ℝ) ^ 3) (by norm_num) ?_
  gcongr
  exact Real.pi_gt_d2.le

/-- The contribution from the core is linear in the bound on the cut, with no additional
term from the potential outside. The term 6 covers the volume of the momentum shell. -/
theorem unitSphere_settlingRate_bound :
    (LongTail.ofShortRange (hardSphere 1 (by norm_num))).settlingRate 2 0 1 (1 / 8) (1 / 2) ≤
      125 * coreCutBound (a := 2) (b := 3) (by norm_num) (by norm_num) + 6 := by
  let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
  let B := coreCutBound (a := 2) (b := 3) (by norm_num) (by norm_num)
  have b₀ : 0 ≤ B := (coreCut_bound (a := 2) (b := 3) (by norm_num) (by norm_num)).1
  have h₁ : 0 < L.core + 1 := by linarith [L.core_nonneg]
  have h₂ : L.core + 1 < L.core + 2 := by linarith
  have hc : coreCutBound h₁ h₂ = B := by
    have he : L.core = 1 := rfl
    unfold B
    congr 1 <;> linarith
  have hp : L.potentialBound 2 0 = 0 := by
    rw [LongTail.potentialBound, show L.bound = 0 from rfl]
    simp
  have hd : 0 ≤ decay 1 (1 / 8) (1 / 2) ∧ decay 1 (1 / 8) (1 / 2) ≤ 87 := by
    unfold decay
    constructor <;> linarith [Real.pi_lt_d2, Real.pi_pos]
  have hs : L.sourceBound 2 0 1 (1 / 8) (1 / 2) h₁ h₂ ≤ 87 * (16 * B) := by
    unfold LongTail.sourceBound
    dsimp only
    rw [hc, hp, show 2 * (3 * (B * (1 / 2 + 2))) + B + 0 = 16 * B by ring,
      abs_of_nonneg (mul_nonneg hd.1 (by positivity))]
    exact mul_le_mul_of_nonneg_right hd.2 (by positivity)
  have hf : L.flightBound 2 0 1 (1 / 8) (1 / 2) ≤ (7 / 10) * (87 * (16 * B)) := by
    unfold LongTail.flightBound
    dsimp only
    rw [abs_one, one_mul, ← mul_add]
    have h := norm_farOut_le_seven_twentieths_of_measure (μ := beyondCore L.core) Measure.restrict_le_self
    rw [mul_comm (7 / 10 : ℝ)]
    exact mul_le_mul hs ((add_le_add h norm_farOut_le_seven_twentieths).trans (by norm_num))
      (by positivity) (by positivity)
  rw [LongTail.settlingRate]
  refine add_le_add ?_ (by linarith [shell_volume_bound])
  have hw : 0 < waveNorm := by linarith [waveNorm_lower]
  rw [div_le_iff₀ hw]
  have hx := mul_le_mul_of_nonneg_left waveNorm_lower (show 0 ≤ 125 * B by positivity)
  change 2 * L.flightBound 2 0 1 (1 / 8) (1 / 2) ≤ 125 * B * waveNorm
  linarith

/-- The unit hard sphere has a settling coefficient at most `10⁷` on this band. -/
theorem unitSphere_settlingRate_le :
    (LongTail.ofShortRange (hardSphere 1 (by norm_num))).settlingRate 2 0 1 (1 / 8) (1 / 2) ≤
      10000000 := by
  refine unitSphere_settlingRate_bound.trans ?_
  linarith [coreCutBound_two_three]

end PhyslibColdAtoms.Scattering
