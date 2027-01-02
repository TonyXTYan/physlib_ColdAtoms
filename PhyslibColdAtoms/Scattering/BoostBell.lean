/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostTable

/-!
# How much Bell excess remains when the filters disagree?

## Overview

At fixed total momentum the two filters may disagree. The contribution
from such trials depends on one pulse only. The second setting at that
station cancels from CHSH. Independent 85% detection therefore costs
at most 3.4 per one-sided event. A pair rejected at both stations
contributes two.

## Key results

* `KickSelection.joint_margin` derives the conditional CHSH score
  of the shared portion directly from the two local ladder evolutions.
* `KickSelection.boost_lower` includes the one-sided penalty.
* `KickSelection.central_excess` and `KickSelection.strips_excess`
  give positive excesses per unit weight seen by either station.

## Hypotheses

One distinguishable pair per trial, calibrated local pulses, independent
detectors and the moving-pair geometry of `BoostedWindows`. The two
applications start within 10⁻⁹ of the correlated relative shell. The
admission probability uses the entire incident weight.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

variable (S : KickSelection) (s : Space3) (x : SquareIntegrable)
  (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- All four settings use the full detector table in this momentum sector. -/
def boostCHSH : ℝ :=
  clickProduct (S.boostTable s x a c) + clickProduct (S.boostTable s x a d) +
  clickProduct (S.boostTable s x b c) - clickProduct (S.boostTable s x b d)

/-- At zero total momentum this is the stationary all-pair CHSH sum. -/
theorem boostCHSH_zero : S.boostCHSH 0 x a b c d = S.chsh a b c d x := by
  have h {α β : ℝ} (p : KickSetting α) (q : KickSetting β) :
      S.boostTable 0 x p q = S.table p q x := funext fun i => funext (S.boost_zero x p q i)
  simp only [boostCHSH, chsh, h]

/-- CHSH on pairs admitted at both stations, retaining both detector
losses. The formula is used only when the denominator is positive. -/
def jointScore : ℝ :=
  S.blockScore s (S.joint s) x a b c d / pairedWeight (S.joint s) x

/-- The exact penalty depends only on the two first-setting negative
click weights on the respective one-sided regions. -/
theorem boost_identity (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    S.boostCHSH s x a b c d * ‖x‖ ^ 2 =
      2 * ‖x‖ ^ 2 + S.blockScore s (S.joint s) x a b c d -
      2 * pairedWeight (S.joint s) x -
      4 * (S.single s a x (some 1) + S.single (-s) c x (some 1)) := by
  simp only [boostCHSH, boost_product _ _ _ _ _ h, ← add_div, ← sub_div,
    div_mul_cancel₀ _ hx.ne', blockScore]
  ring

/-- The shared weight is positive whenever it exceeds a positive
fraction of a nonzero incident weight. -/
lemma joint_positive {p δ ρ : ℝ} (H : S.Budget s x p δ ρ) (hp : 0 < p) :
    0 < pairedWeight (S.joint s) x :=
  (mul_pos hp H.positive).trans_le H.passed

/-- Derive the jointly admitted margin using both shifted Doppler
frequencies in the physical block, before charging one-sided events. -/
theorem joint_margin {p δ ρ : ℝ} (H : S.Budget s x p δ ρ) (hp : 0 < p) :
    2 + (0.0698 - 2.555 * δ) ≤ S.jointScore s x a b c d := by
  rw [jointScore, le_div_iff₀ (S.joint_positive s x H hp)]
  linarith only [H.defect, S.block_lower s (S.joint s) x a b c d]

/-- In terms of the two admission probabilities, the jointly admitted
excess exceeds the largest possible one-sided cost whenever the mismatch
and one-sided budgets leave a strictly positive margin. -/
theorem joint_advantage {p δ ρ : ℝ} (H : S.Budget s x p δ ρ) (hp : 0 < p)
    (hm : 3.4 * ρ < 0.0698 - 2.555 * δ) :
    3.4 * (S.singleWeight s x / ‖x‖ ^ 2) <
      pairedWeight (S.joint s) x / ‖x‖ ^ 2 * (S.jointScore s x a b c d - 2) := by
  have ht := S.joint_positive s x H hp
  have hj := S.joint_margin s x a b c d H hp
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right H.positive]
  linarith only [H.single, mul_lt_mul_of_pos_right hm ht, mul_le_mul_of_nonneg_left hj ht.le]

/-- Charge at most 3.4 per unit of one-sided weight. The jointly
admitted fraction is measured before detector loss. -/
theorem boost_lower (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
    (ht : 0 < pairedWeight (S.joint s) x) :
    2 + pairedWeight (S.joint s) x / ‖x‖ ^ 2 * (S.jointScore s x a b c d - 2) -
      3.4 * (S.singleWeight s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d := by
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [S.boost_identity s x a b c d h hx, jointScore, singleWeight]
  rw [sub_mul, add_mul, mul_right_comm _ (_ - 2), div_mul_cancel₀ _ hx.ne',
    mul_sub, mul_div_cancel₀ _ ht.ne', mul_assoc (3.4 : ℝ), div_mul_cancel₀ _ hx.ne']
  linarith only [S.single_negative s a x, S.single_negative (-s) c x]

/-- The missed-trial cost can be included in one coefficient per unit
of weight accepted by at least one station. -/
theorem boost_margin (h : S.Overlap s) {p δ ρ z : ℝ} (H : S.Budget s x p δ ρ)
    (hz : 0 ≤ z) (hm : z + (3.4 + z) * ρ ≤ 0.0698 - 2.555 * δ) :
    2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d := by
  have hx := H.positive
  have hs := S.single_negative s a x
  have hr := S.single_negative (-s) c x
  have ht := S.block_lower s (S.joint s) x a b c d
  have hn : 0 ≤ pairedWeight (S.joint s) x :=
    integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hm hn
  have hu := mul_le_mul_of_nonneg_left H.single (show 0 ≤ 3.4 + z by linarith)
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hx, sub_mul,
    S.boost_identity s x a b c d h hx]
  unfold seen
  unfold singleWeight at hu ⊢
  linarith only [hs, hr, ht, H.defect, hh, hu]

/-- The acceptance fraction bounds how often the two recorded scores
can differ. It is at least the joint fraction. -/
theorem seen_fraction {p δ ρ : ℝ} (H : S.Budget s x p δ ρ) :
    p ≤ S.seen s x / ‖x‖ ^ 2 := by
  rw [le_div_iff₀ H.positive, seen, singleWeight]
  refine H.passed.trans (le_add_of_nonneg_right (add_nonneg ?_ ?_)) <;>
    exact integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {s} {t : ℝ} {g : SquareIntegrable}

/-- One strip throughout the original flight interval. The excess
is at least 0.0246 times the fraction seen at either station. -/
theorem central_excess (hs : SmallBoost s) (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement t g
    (303 / 10 ^ 15 : ℝ) ≤ central.seen s y / ‖y‖ ^ 2 ∧
    2 + 0.0246 * (central.seen s y / ‖y‖ ^ 2) ≤ central.boostCHSH s y a b c d := by
  have h := central_budget hs ht hu hg
  exact ⟨central.seen_fraction s _ h,
    central.boost_margin s _ a b c d (central_overlap hs) h (by norm_num) (by norm_num)⟩

/-- Across 901 strips at the design time the excess is at least 0.031
times the fraction seen at either station. -/
theorem strips_excess (hs : SmallBoost s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement 1000000000 g
    (276 / 10 ^ 12 : ℝ) ≤ strips.seen s y / ‖y‖ ^ 2 ∧
    2 + 0.031 * (strips.seen s y / ‖y‖ ^ 2) ≤ strips.boostCHSH s y a b c d := by
  have h := strips_budget hs hg
  exact ⟨strips.seen_fraction s _ h,
    strips.boost_margin s _ a b c d (strips_overlap hs) h (by norm_num) (by norm_num)⟩

end

end PhyslibColdAtoms.Scattering.KickSelection
