/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderFringe
import PhyslibColdAtoms.Scattering.BoostBell

/-!
# A stronger fixed-phase score with shared calibration

## Overview

The fixed four phases select the real part of the complex coefficient.
Bound that part from below in the sign convention of the Bell sum.
A positive parameter trades a penalty on each unit of incident weight
against a penalty on the squared difference of the two inputs. Both
terms can be integrated over labels without dividing by a small weight.

The first-setting negative detections are the only one-sided penalty.
A calibrated pulse limits the negative fraction to 0.4335, even with
very different amplitudes on the two branches. This costs at most
1.734 per unit of one-sided weight in CHSH.

## Key results

* `ladderScore_scan_lower` gives the weighted local bound.
* `KickSelection.block_scan_lower` passes it to any block of labels.
* `KickSelection.boost_scan_margin` charges the one-sided events.
* `KickSelection.boost_calibrated_margin` keeps the smaller one-sided
  penalty even if only the separate pulse calibrations are available.

## Hypotheses

The scan holds the drive and calibration offset fixed on each arm.
The two local detunings can differ. The filters are chosen in advance
and the detectors are independent with efficiency 85%. Every pair
is counted. The last result allows different calibrations at each phase.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics
noncomputable section

/-- Local signed score at the original four phases. The parameter τ
can be chosen from a bound on the squared amplitude difference. -/
theorem ladderScore_scan_lower (p q : Bragg.CertifiedPulse 0) (u w : ℂ)
    {τ : ℝ} (hτ : 0 < τ) :
    (2.08632 - 0.09195 * τ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) -
      (2.04355 + 0.09195 / (2 * τ)) * ‖u - w‖ ^ 2 ≤
    Bell.bellS (fun a b => ladderScore (p.scan a) (q.scan b) u w)
      0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have he : (fun a b => ladderScore (p.scan a) (q.scan b) u w) =
      Bell.fringe (ladderBackground p q u w) (ladderCoefficient p q u w) :=
    funext fun a => funext (ladderScore_scan p q u w a)
  rw [he, Bell.bellS_fringe_fixed, ladderBackground, ladderCoefficient, Complex.re_ofReal_mul]
  have hl : 1.41421 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hu : Real.sqrt 2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ht : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by positivity
  have hd := sq_nonneg ‖u - w‖
  let L := τ * (‖u‖ ^ 2 + ‖w‖ ^ 2) + ‖u - w‖ ^ 2 / (2 * τ)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨hb, hp, hq, hk⟩ := Bragg.BraggPair.fixed_scan_bounds p q u w hτ
  have h : (2.08632 - 0.09195 * τ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) -
      (2.04355 + 0.09195 / (2 * τ)) * ‖u - w‖ ^ 2 =
      2.08632 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - 2.04355 * ‖u - w‖ ^ 2 - 0.09195 * L := by
    unfold L
    ring
  rw [h]
  linarith only [hb, hp, hq, mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right hl ht, mul_le_mul_of_nonneg_right hu hd,
    mul_le_mul_of_nonneg_right hu hL, ht, hd, hL]

namespace KickSelection

variable (S : KickSelection) (s : Space3) (x : SquareIntegrable) (p q : KickSetting 0)

/-- The same local inequality holds on the entire accepted block,
including any relative labels where the incident weight vanishes. -/
theorem block_scan_lower (W : Set Space3) {τ : ℝ} (hτ : 0 < τ) :
    (2.08632 - 0.09195 * τ) * pairedWeight W x -
      (2.04355 + 0.09195 / (2 * τ)) * (∫ k in W, kickDefect x k) ≤
    S.blockScore s W x (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) := by
  apply block_lower_of_pointwise
  intro k
  simp only [productAt, pulse_scan, clickProduct_kickClicks, kickInput, kickDefect]
  exact ladderScore_scan_lower (S.pulse p (k + s)) (S.pulse q (k + -s)) _ _ hτ

variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))
  {f δ ρ z : ℝ}

private lemma calibrated_margin_of_block (ho : S.Overlap s) (H : S.Budget s x f δ ρ)
    {C F : ℝ} (hF : 0 ≤ F)
    (ht : C * pairedWeight (S.joint s) x - F * (∫ k in S.joint s, kickDefect x k) ≤
      S.blockScore s (S.joint s) x a b c d)
    (hz : 0 ≤ z) (hm : z + (1.734 + z) * ρ ≤ C - 2 - F * δ) :
    2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d := by
  have hn : 0 ≤ pairedWeight (S.joint s) x :=
    integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hm hn
  have hu := mul_le_mul_of_nonneg_left H.single (show 0 ≤ 1.734 + z by linarith)
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ H.positive, sub_mul,
    S.boost_identity s x a b c d ho H.positive]
  unfold seen
  unfold singleWeight at hu ⊢
  linarith only [S.single_calibrated s a x, S.single_calibrated (-s) c x, ht,
    mul_le_mul_of_nonneg_left H.defect hF, hh, hu]

/-- The calibrated one-sided penalty also applies to four independently
calibrated settings, without an assumption of a common drive. -/
theorem boost_calibrated_margin (ho : S.Overlap s) (H : S.Budget s x f δ ρ)
    (hz : 0 ≤ z) (hm : z + (1.734 + z) * ρ ≤ 0.0698 - 2.555 * δ) :
    2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d :=
  S.calibrated_margin_of_block s x a b c d ho H (by norm_num)
    (S.block_lower s (S.joint s) x a b c d) hz (by linarith only [hm])

/-- Excess on all incident pairs, in units of the fraction admitted on
at least one side. Only the joint term needs shared calibration. -/
theorem boost_scan_margin (ho : S.Overlap s) (H : S.Budget s x f δ ρ)
    {τ : ℝ} (hτ : 0 < τ) (hz : 0 ≤ z)
    (hm : z + (1.734 + z) * ρ ≤
      0.08632 - 0.09195 * τ - (2.04355 + 0.09195 / (2 * τ)) * δ) :
    2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) :=
  S.calibrated_margin_of_block s x _ _ _ _ ho H (by positivity)
    (S.block_scan_lower s x p q (S.joint s) hτ) hz (by linarith only [hm])

end KickSelection
end
end PhyslibColdAtoms.Scattering
