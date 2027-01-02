/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScorePlanes
import PhyslibColdAtoms.Scattering.SharpPenalty

/-!
# Two limits after retuning the error estimates

## Overview

At the optimum of the simpler rule the test needs just under 785
billion trials. Allow all four error parameters to vary independently
of each other and of the geometry. Even so, 782,312,311,035 trials
cannot meet the count inequality. The next integer works.

To exclude a smaller count, compare the root joint weight with the
affine target from the scan and second moment inequalities. Retaining
the quadratic contribution of the flight error reduces the comparison
to a single polynomial in the phase half-width. A second choice of
target treats the guaranteed CHSH excess the same way.

## Key results

* `StripDesign.Tuned.count_bound` excludes every smaller integer.
* `StripDesign.Tuned.excess_bound` bounds the excess that can be
  certified with these estimates, regardless of count.
* `StripDesign.Tuned.multi_count` rules out competitive counts
  for three or more strips.

## Hypotheses

All positive flight times, phase half-widths up to 0.3 and all centred
odd strip counts respecting the detuning constraint. The comparison
uses the local flight cost, four positive auxiliary parameters and
the two second moment estimates for the shared-calibration experiment.
These bounds concern this sufficient rule only.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

namespace Tuned

variable {D : StripDesign} (E : Tuned D)

local notation "s₀" => (1.382839831650796 : ℝ)
local notation "s₂" => (1.414213562373095 : ℝ)

/-- A missing fraction of the available volume costs at least 0.32
times that fraction after squaring the joint amplitude. -/
theorem required {J : D.Allowance} (E : Tuned D J) {A B C a b : ℝ} (hA : 0.8 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : (a * D.width + b) ^ 2 ≤ D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2)
    (ht : A + B * √E.δ + C * √E.ρ ≤ √D.share * √E.T) :
    let y := √J.cost
    y ≤ 1 ∧
      B * a * D.width + (2 * s₀ - A + s₂ * (B + C)) * y - y ^ 2 + 0.32 * (1 - D.share) ≤
        s₀ ^ 2 - A * s₀ - B * b - C * 0.109544511501033 := by
  let w := √E.T
  let y := √J.cost
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hx : w + y ≤ s₀ := E.relax.1
  have hu : √D.share ≤ 1 := Real.sqrt_le_one.mpr D.share_le
  have ht' : A ≤ w := by
    linarith only [ht, mul_le_mul_of_nonneg_right hu hw,
      mul_nonneg hB (Real.sqrt_nonneg E.δ), mul_nonneg hC (Real.sqrt_nonneg E.ρ)]
  have h₁ : (1 - D.share) / 2 ≤ 1 - √D.share := by
    linarith only [sq_nonneg (1 - √D.share), Real.sq_sqrt D.share_pos.le]
  have h₂ : 0.4 * (1 - D.share) ≤ (1 - √D.share) * w := by
    linarith only [mul_le_mul h₁ (hA.trans ht') (by norm_num : (0 : ℝ) ≤ 0.8)
      (sub_nonneg.mpr hu)]
  have h₃ : A + B * √E.δ + C * √E.ρ + 0.4 * (1 - D.share) ≤ w := by
    linarith only [h₂, ht]
  have h₄ : w * (w - A) ≤ (s₀ - y) * (s₀ - y - A) := by
    have hw' := le_sub_iff_add_le.mpr hx
    exact mul_le_mul hw' (sub_le_sub hw' le_rfl) (sub_nonneg.mpr ht') (hw.trans hw')
  refine ⟨by linarith only [hx, ht', hA], ?_⟩
  linarith only [h₄, mul_le_mul_of_nonneg_right h₃ hw,
    mul_le_mul_of_nonneg_left (E.mismatch_lower hd) hB,
    mul_le_mul_of_nonneg_left E.relax.2.2.1 hC,
    mul_le_mul_of_nonneg_left (hA.trans ht') (sub_nonneg.mpr D.share_le)]

private lemma impossible :
    782312311035 * E.fraction * E.z ^ 2 < 1536 * E.v := by
  by_contra! h
  have hd : (0.577347017245277 * D.width + 0.00008676986970408) ^ 2 ≤
      D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2 := by
    linarith only [sq_nonneg (D.width - 0.025652508), sq_nonneg (D.width - 0.025652509)]
  have ht := E.weight_target h
  unfold target at ht
  obtain ⟨hy, hc⟩ := E.required (by norm_num) (by norm_num) (by norm_num) hd ht
  simp only [cubic] at hc
  linarith only [hc, D.sharp_penalty hy, D.share_le, D.positive,
    Real.sqrt_nonneg (flightCost D.width D.share)]

/-- Lower bound on the trial count after optimising all four auxiliary
parameters jointly with the flight time, strip width and strip count. -/
theorem count_bound {n : ℕ} (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    782312311036 ≤ n := by
  by_contra! h
  have h' : (n : ℝ) ≤ 782312311035 := by
    exact_mod_cast (show n ≤ 782312311035 by omega)
  have hp : 0 ≤ E.fraction := by
    have := E.T_pos
    have := D.share_pos
    unfold fraction
    positivity
  exact E.impossible.not_ge
    (hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hp) (sq_nonneg _)))

/-- The excess guarantee has its own optimum, with a slightly wider
phase interval. This is an upper limit on the guaranteed floor. -/
theorem excess_bound : E.fraction * E.z < 0.00000001009237742746 := by
  by_contra! h
  have hd : (0.577347316343334 * D.width + 0.00008676201097069) ^ 2 ≤
      D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2 := by
    linarith only [sq_nonneg (D.width - 0.026927791), sq_nonneg (D.width - 0.026927792)]
  have ht := E.excess_target h
  unfold excessTarget at ht
  obtain ⟨hy, hc⟩ := E.required (by norm_num) (by norm_num) (by norm_num) hd ht
  simp only [cubic] at hc
  linarith only [hc, D.excess_penalty hy, D.share_le, D.positive,
    Real.sqrt_nonneg (flightCost D.width D.share)]

section
variable {J : D.Allowance} (E : Tuned D J)

-- One-sided events cannot be omitted from this particular estimate.
private lemma rough_limits : E.T ≤ 1.913 ∧ E.z ≤ 0.075 := by
  have hw : √E.T ≤ 1.38284 := by
    linarith only [E.relax.1, Real.sqrt_nonneg (J.cost)]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg E.T) hw 2
  rw [Real.sq_sqrt E.T_pos.le] at h
  have ht : E.T ≤ 1.913 := h.trans (by norm_num)
  have hs : 0.10954 ≤ √E.ρ * √E.T := by
    linarith only [E.relax.2.2.1, Real.sqrt_nonneg (J.cost)]
  have hr := pow_le_pow_left₀ (by norm_num) hs 2
  rw [mul_pow, Real.sq_sqrt E.single, Real.sq_sqrt E.T_pos.le] at hr
  have hρ : 0.00626 ≤ E.ρ := by
    linarith only [hr, mul_le_mul_of_nonneg_left ht E.single]
  have hm := mul_le_mul_of_nonneg_left hρ
    (by linarith only [E.margin] : 0 ≤ 1.734 + E.z)
  exact ⟨ht, by linarith only [hm, E.relax.2.2.2, E.defect, Real.sqrt_nonneg E.δ]⟩

/-- With three or more strips the 15% coverage limit forces the tuned
count above 4.79 trillion pairs, even with a free choice of time and width. -/
theorem multi_count (hr : D.radius ≠ 0) {n : ℕ}
    (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) : 4790000000000 < n := by
  obtain ⟨ht, hz⟩ := E.rough_limits
  have hv : 0.379 ≤ min 0.425 (0.379 + 4.25 * E.δ) :=
    le_min (by norm_num) (by linarith only [E.defect])
  have hf : E.fraction ≤ (5 / 10 ^ 9) * 0.15 * 1.913 / 0.0681 := by
    unfold fraction
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (D.share_multi hr) (by norm_num))
        ht E.T_pos.le (by norm_num)) (by norm_num)
  by_contra! h
  have hn' : (n : ℝ) ≤ 4790000000000 := by exact_mod_cast h
  have hp : 0 ≤ E.fraction := by
    have := E.T_pos
    have := D.share_pos
    unfold fraction
    positivity
  have h' := hn.trans (mul_le_mul (mul_le_mul hn' hf hp (by norm_num))
    (pow_le_pow_left₀ E.margin hz 2) (sq_nonneg _) (by norm_num))
  linarith only [hv.trans E.moment, hz, h']

end

end Tuned

end
end PhyslibColdAtoms.Scattering.StripDesign
