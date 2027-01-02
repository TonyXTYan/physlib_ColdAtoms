/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MixedBell
import PhyslibColdAtoms.Scattering.BraggEvidence

/-!
# Finite Bell evidence with a spread in total momentum

## Overview

Let f be the probability that at least one local filter accepts. Include
every trial, even when only one atom passes. With independent 85% detection
the recorded scores disagree with probability at most 0.85 f at each setting
pair. The same bound holds after averaging over the source momentum.

For a guaranteed CHSH excess z f, the change X in the win indicator relative
to two misses has mean at least z f / 8. The fourth correlation then bounds
its second moment by (0.425 − z / 8) f. Multiply the factors 1 + b X for
the full sample. A final product of at least 20 rejects the local null.

## Key results

* `KickSelection.mixed_correlation_lower` bounds score disagreements
  including one-sided admission.
* `KickSelection.central_mixed_test` controls both errors for the
  central strip with 3.6 × 10¹⁸ incident pairs.
* `KickSelection.strips_mixed_test` controls both errors across
  901 strips with 2.5 × 10¹⁵ incident pairs.

## Hypotheses

Each hypothesis uses independent trials with one fixed law and independent
fair settings. The null has local responses and a setting-independent
hidden variable. The alternative draws the half total momentum from the
same distribution on each trial, with the stated small-boost bounds almost
surely. It uses the same correlated relative input, preparation tolerance,
coherent filters, calibrated pulses and detector assumptions as the
mixed expectation theorem. Choose one test and count before sampling.
Each error is at most 5% separately. The counts give no experimental rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

/-- At the fourth setting pair, a disagreement bound r f / 2 and
a CHSH excess z f bound the second moment by (r / 4 − z / 8) f. -/
theorem BellLaw.product_errors_of_fourth (Q L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} {b f z r : ℝ} (hb : 0 < b) (hu : b < 1) (hf : 0 ≤ f)
    (hs : 2 + z * f ≤ Q.chsh) (hc : 1 - r * f ≤ clickProduct (Q.cell true true))
    (hm : 16 * b * (r / 4 - z / 8) ≤ z)
    (hn : 6 ≤ (n : ℝ) * b^2 * ((r / 4 - z / 8) * f)) :
    L.ControlsErrors Q (BellLaw.productReject b n) := by
  refine ⟨L.product_false_alarm hb hu hl n, Q.product_power hb hu ?_ ?_ hn⟩
  · linarith only [hs, mul_le_mul_of_nonneg_right hm hf]
  · have h := Q.change_moments
    rw [BellLaw.change_mean] at h
    linarith only [h, hc, hs]

/-- The fourth correlation and a guaranteed excess z f imply a second
moment bound (0.425 − z / 8) f. This also allows one-sided detections. -/
theorem BellLaw.product_errors_of_correlation (Q L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} {b f z : ℝ} (hb : 0 < b) (hu : b < 1) (hf : 0 ≤ f)
    (hs : 2 + z * f ≤ Q.chsh) (hc : 1 - 1.7 * f ≤ clickProduct (Q.cell true true))
    (hm : 16 * b * (0.425 - z / 8) ≤ z)
    (hn : 6 ≤ (n : ℝ) * b^2 * ((0.425 - z / 8) * f)) :
    L.ControlsErrors Q (BellLaw.productReject b n) := by
  have h : (1.7 : ℝ) / 4 = 0.425 := by norm_num
  exact Q.product_errors_of_fourth L hl hb hu hf hs hc (by rwa [h]) (by rwa [h])

namespace KickSelection

variable (S : KickSelection) (s : Space3) (W : Set Space3)
  {α β : ℝ} (p : KickSetting α) (q : KickSetting β) (x : SquareIntegrable)

private lemma block_correlation_lower :
    -0.7 * pairedWeight W x ≤ clickProduct (S.block s W p q x) := by
  rw [block_product, pairedWeight, ← integral_const_mul]
  exact integral_mono ((integrable_kickInput x).const_mul _).integrableOn
    (S.integrable_productAt s W p q x) fun k =>
      clickProduct_kickClicks_lower (S.pulse p (k + s)) (S.pulse q (k + -s))
        (x k) (x (k + kickQ))

/-- Each sector has unequal scores on at most 85% of the weight seen
at either station. Both the joint and the one-sided weights enter. -/
theorem boost_correlation_lower (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    1 - 1.7 * (S.seen s x / ‖x‖ ^ 2) ≤ clickProduct (S.boostTable s x p q) := by
  rw [S.boost_product s x p q h, ← mul_div_assoc, sub_le_iff_le_add,
    ← add_div, le_div_iff₀ hx, one_mul, seen, singleWeight]
  linarith only [S.single_negative s p x, S.single_negative (-s) q x,
    S.block_correlation_lower s (S.joint s) p q x]

variable (ν : Measure Space3) [IsProbabilityMeasure ν]
variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- The observed law averages over the unobserved source momentum at fixed
settings and includes all nine records. -/
def mixedBellLaw (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) : BellLaw where
  cell
    | false, false => S.mixedTable x a c ν
    | false, true => S.mixedTable x a d ν
    | true, false => S.mixedTable x b c ν
    | true, true => S.mixedTable x b d ν
  nonneg i j := by cases i <;> cases j <;> exact (S.mixed_law x _ _ ν ho hx).1
  total i j := by cases i <;> cases j <;> exact (S.mixed_law x _ _ ν ho hx).2

/-- The product test uses the same CHSH sign convention as the mixed experiment. -/
theorem mixedBellLaw_chsh (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    (S.mixedBellLaw x ν a b c d ho hx).chsh = S.mixedCHSH x ν a b c d := rfl

/-- Averaging over total momentum preserves the bound on disagreements.
The right side is measured on all pairs, including those missed by both sides. -/
theorem mixed_correlation_lower (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    1 - 1.7 * S.fraction x ν ≤ clickProduct (S.mixedTable x p q ν) := by
  have hi := S.integrable_seen_fraction x ν ho hx
  have h := integral_mono_ae ((integrable_const (1 : ℝ)).sub (hi.const_mul 1.7))
    (S.integrable_physicalProduct x p q ν ho hx)
    (ho.mono fun s hs => S.boost_correlation_lower s p q x hs hx)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hi.const_mul 1.7), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  rw [S.mixed_product x p q ν ho hx, fraction]
  exact h

variable (hs : ∀ᵐ s ∂ν, SmallBoost s) {g : SquareIntegrable} {t : ℝ}

/-- The mixed central experiment with one common law on all trials. -/
def centralMixedLaw (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  central.mixedBellLaw (sphereMeasurement t g) ν a b c d
    (hs.mono fun _ h => central_overlap h) (central_budget hs.exists.choose_spec ht hu hg).positive

/-- The mixed 901-strip experiment with one common law on all trials. -/
def stripsMixedLaw (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  strips.mixedBellLaw (sphereMeasurement 1000000000 g) ν a b c d
    (hs.mono fun _ h => strips_overlap h) (strips_budget hs.exists.choose_spec hg).positive

variable (L : BellLaw) (hl : L.IsLocal)
include hl

/-- For one strip, at any one fixed flight time in the original interval,
3.6 × 10¹⁸ independent pairs suffice to control both errors at 5%. -/
theorem central_mixed_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (centralMixedLaw ν a b c d hs ht hu hg)
      (BellLaw.productReject 0.00364 (36 * 10 ^ 17)) := by
  obtain ⟨hp, hm⟩ := central_mixed_excess ν hs a b c d ht hu hg
  have hc := central.mixed_correlation_lower b d (sphereMeasurement t g) ν
    (hs.mono fun _ h => central_overlap h) (central_budget hs.exists.choose_spec ht hu hg).positive
  refine BellLaw.product_errors_of_correlation _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

/-- With 901 strips at flight time 10⁹, 2.5 × 10¹⁵ independent pairs suffice
to control both errors at 5%, even with one-sided admissions. -/
theorem strips_mixed_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (stripsMixedLaw ν a b c d hs hg)
      (BellLaw.productReject 0.0046 (25 * 10 ^ 14)) := by
  obtain ⟨hp, hm⟩ := strips_mixed_excess ν hs a b c d hg
  have hc := strips.mixed_correlation_lower b d (sphereMeasurement 1000000000 g) ν
    (hs.mono fun _ h => strips_overlap h) (strips_budget hs.exists.choose_spec hg).positive
  refine BellLaw.product_errors_of_correlation _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

end KickSelection
end
end PhyslibColdAtoms.Scattering
