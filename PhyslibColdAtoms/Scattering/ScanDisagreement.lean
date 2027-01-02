/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScanBell

/-!
# Disagreement at the fourth setting pair

## Overview

The fourth setting pair has phases π/2 and 5π/4. Its correlation
controls the second moment of the change in the win indicator. The
real part of the interference coefficient nearly saturates its
norm bound with negative sign. This also limits its imaginary part.
Projecting onto the direction (−15,1) gives one linear estimate that
works for both the central and the 901-strip budgets.

## Key results

* `ladderScore_fourth` bounds the correlation after independent loss
  in terms of incident weight and squared amplitude difference.
* `KickSelection.boost_fourth` includes one-sided and rejected trials.
* `KickSelection.mixed_fourth` passes the result to a source mixture.

## Hypotheses

The scan holds drive and phase error fixed on each arm. Only detection
on rung one scores negatively. The detector efficiencies are 85%.
The two stations cannot choose the phases separately for each value
of the unobserved total momentum.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics Bragg BraggPair
noncomputable section

variable (p q : CertifiedPulse 0) (u w : ℂ)

-- The extremal correlations are bounded by the entire input weight.
private lemma coefficient_norm :
    ‖scoreCoefficient p q u w‖ ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  let K := scoreCoefficient p q u w
  have h (b : ℝ) :
      |‖K‖ * -Real.cos ((-K).arg + b - (-K).arg) + scoreBackground p q u w| ≤
        ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← Bell.fringe_cos, ← jointScore_scan]
    let r := p.scan (-K).arg
    let t := q.scan b
    obtain ⟨ht, _, _, hc⟩ := outcome_scores r t u w
    rw [← ht, ← hc, abs_le]
    constructor <;> linarith only [outcome_nonneg r t u w 0 0, outcome_nonneg r t u w 1 0,
      outcome_nonneg r t u w 0 1, outcome_nonneg r t u w 1 1]
  have hlo := (abs_le.mp (h 0)).1
  have hhi := (abs_le.mp (h Real.pi)).2
  simp only [add_zero, sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi] at hlo hhi
  change ‖K‖ ≤ _
  linarith only [hlo, hhi]

private lemma project (K : ℂ) : -15 * K.re + K.im ≤ 15.0333 * ‖K‖ := by
  have hn : ‖(-15 - Complex.I : ℂ)‖ ≤ 15.0333 := by
    rw [Complex.norm_def, Real.sqrt_le_left (by norm_num)]
    norm_num [Complex.normSq_apply]
  have h := (Complex.re_le_norm ((-15 - Complex.I) * K)).trans
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg K) :
      ‖(-15 - Complex.I) * K‖ ≤ 15.0333 * ‖K‖)
  simpa [Complex.mul_re] using h

private lemma fourth (B : ℝ) (K : ℂ) :
    Bell.fringe B K (Real.pi / 2) (5 * Real.pi / 4) =
      B + Real.sqrt 2 / 2 * (K.re - K.im) := by
  rw [Bell.fringe, Complex.mul_re, ph_re, ph, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg,
    show Real.pi / 2 + 5 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- A lower bound on the raw fourth correlation. It remains valid
on unbalanced ladders and at zero input weight. -/
theorem ladderScore_fourth :
    -0.516 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - 17 * ‖u - w‖ ^ 2 ≤
      ladderScore (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) u w := by
  obtain ⟨hb, hp, hq, hk⟩ := fixed_scan_bounds p q u w (τ := 0.015) (by norm_num)
  norm_num at hb hp hq hk
  have hu : Real.sqrt 2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by positivity
  have hd := sq_nonneg ‖u - w‖
  have hr : -(1.053 * (‖u‖ ^ 2 + ‖w‖ ^ 2) + 32.67 * ‖u - w‖ ^ 2) ≤
      (scoreCoefficient p q u w).re - (scoreCoefficient p q u w).im := by
    linarith only [coefficient_norm p q u w, project (scoreCoefficient p q u w), hk, ht, hd]
  rw [ladderScore_scan, fourth, ladderBackground, ladderCoefficient, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linarith only [hb, hp, hq, mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right hu ht, mul_le_mul_of_nonneg_right hu hd, ht, hd]

namespace KickSelection

variable (S : KickSelection) (p q : KickSetting 0) (x : SquareIntegrable)
  {s : Space3} {f δ ρ r : ℝ}

private lemma block_fourth (s : Space3) (W : Set Space3) :
    -0.516 * pairedWeight W x - 17 * (∫ k in W, kickDefect x k) ≤
    clickProduct (S.block s W (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) x) := by
  have ht := (integrable_kickInput x).integrableOn (s := W)
  have hd := (integrable_kickDefect x).integrableOn (s := W)
  rw [pairedWeight, block_product, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ht.const_mul _) (hd.const_mul _)]
  refine integral_mono ((ht.const_mul _).sub (hd.const_mul _))
    (S.integrable_productAt s W _ _ x) (fun k => ?_)
  simp only [productAt, kickInput, kickDefect, pulse_scan, clickProduct_kickClicks]
  exact ladderScore_fourth _ _ _ _

/-- One-sided admissions have a smaller disagreement rate than the
worst-case joint bound. The same coefficient therefore applies on
the entire union of the filters. -/
theorem boost_fourth (ho : S.Overlap s) (H : S.Budget s x f δ ρ)
    (hr : 1.516 + 17 * δ ≤ r) (hu : 0.867 ≤ r) :
    1 - r * (S.seen s x / ‖x‖ ^ 2) ≤
      clickProduct (S.boostTable s x (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4))) := by
  have hn (W : Set Space3) : 0 ≤ pairedWeight W x :=
    integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : 0 ≤ S.singleWeight s x := add_nonneg (hn _) (hn _)
  have ha := S.single_calibrated s (p.scan (Real.pi / 2)) x
  have hb := S.single_calibrated (-s) (q.scan (5 * Real.pi / 4)) x
  have he := mul_le_mul_of_nonneg_right hu hs
  rw [S.boost_product s x _ _ ho, ← mul_div_assoc, sub_le_iff_le_add, ← add_div,
    le_div_iff₀ H.positive, one_mul, seen]
  unfold singleWeight at he ⊢
  linarith only [ha, hb, he, H.defect, S.block_fourth p q x s (S.joint s),
    mul_le_mul_of_nonneg_right hr (hn (S.joint s))]

/-- At rest the fourth correlation uses the stationary detector law. -/
theorem rest_fourth (ho : S.Overlap 0) (H : S.Budget 0 x f δ ρ)
    (hr : 1.516 + 17 * δ ≤ r) (hu : 0.867 ≤ r) :
    1 - r * (pairedWeight S.labels x / ‖x‖ ^ 2) ≤
      clickProduct (S.table (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) x) := by
  have h := S.boost_fourth p q x ho H hr hu
  simp only [seen_zero, clickProduct, boost_zero] at h
  exact h

/-- At the fourth setting pair, the fraction of pairs with different
recorded signs is bounded by r/2 times the probability of admission
at either station, including the random choice of total momentum. -/
theorem mixed_fourth (ν : Measure Space3) [IsProbabilityMeasure ν]
    (ho : ∀ᵐ s ∂ν, S.Overlap s) (H : ∀ᵐ s ∂ν, S.Budget s x f δ ρ)
    (hr : 1.516 + 17 * δ ≤ r) (hu : 0.867 ≤ r) :
    1 - r * S.fraction x ν ≤
      clickProduct (S.mixedTable x (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) ν) := by
  have hx := H.exists.choose_spec.positive
  have hi := S.integrable_seen_fraction x ν ho hx
  have h := integral_mono_ae ((integrable_const (1 : ℝ)).sub (hi.const_mul r))
    (S.integrable_physicalProduct x (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) ν ho hx)
    ((ho.and H).mono fun _ h => S.boost_fourth p q x h.1 h.2 hr hu)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hi.const_mul r), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  rw [S.mixed_product x _ _ ν ho hx, fraction]
  exact h

end KickSelection
end
end PhyslibColdAtoms.Scattering
