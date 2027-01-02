/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HardSphereBell

/-!
# How close the outgoing branches must be for a Bell test

## Overview

Take the fixed splitter settings `(0, π/2)` and `(3π/4, 5π/4)`. The loss of contrast at
these settings is exactly the squared distance between the branches divided by their
total weight. This includes a phase error as well as a change of shape. The settings
can therefore be chosen before the actual outgoing amplitudes are known.

## Key results

* `packetTrialS_defect` gives the CHSH value in terms of the squared distance.
* `packetTrialS_close_joint` gives positive weight and `S > 2` at 85% efficiency when
  the sum of the squared errors from a common nonzero packet `f` is at most `‖f‖²/24`.
* `packetTrialS_close` and `packetTrialS_close_of_integral` suffice when each branch is
  within `‖f‖/8` of `f` in the mean square norm.

## Hypotheses

One pair is prepared in the two branches before choosing the settings. Ideal local splitters
pair corresponding modes. The label integrated over can include momentum or a random source
label. Losses are independent with equal efficiencies for both outcomes and settings. Every
prepared trial is kept and each missed atom scores `+1`. The error bounds concern the
amplitudes before normalisation and give no preparation rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bragg

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w f : X → ℂ}

/-- At the fixed settings only the real part of the branch overlap contributes.
The term from two missed atoms is independent of the packet. -/
theorem packetTrialS_defect (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (hp : 0 < branchWeight ν u w) (η : ℝ) :
    packetTrialS ν u w η 0 = 2 * Real.sqrt 2 * η ^ 2 *
      (1 - (∫ x, ‖u x - w x‖ ^ 2 ∂ν) / branchWeight ν u w) + 2 * (1 - η) ^ 2 := by
  have he := integral_normSq_sub hu hw 0
  simp only [ph_zero, one_mul] at he
  rw [packetTrialS_phase hu hw hp, zero_sub, Real.cos_neg, he, one_sub_div hp.ne',
    sub_sub_cancel, ← Complex.norm_mul_cos_arg, visibility, branchPhase]
  ring

/-- A squared mismatch of at most one twenty-fourth of the weight suffices at 85%
efficiency, even without adjusting either splitter to the overlap phase. -/
theorem packetTrialS_of_mismatch (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (hp : 0 < branchWeight ν u w)
    (hd : (∫ x, ‖u x - w x‖ ^ 2 ∂ν) ≤ branchWeight ν u w / 24) :
    2003 / 1000 < packetTrialS ν u w (17 / 20) 0 := by
  have h : (∫ x, ‖u x - w x‖ ^ 2 ∂ν) / branchWeight ν u w ≤ 1 / 24 := by
    rw [div_le_iff₀ hp]
    linarith
  have hr : (707 : ℝ) / 500 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [packetTrialS_defect hu hw hp]
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

private lemma norm_sq_packet_toLp (hu : MemLp u 2 ν) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma norm_sq_packet_sub (hu : MemLp u 2 ν) (hf : MemLp f 2 ν) :
    ‖hu.toLp u - hf.toLp f‖ ^ 2 = ∫ x, ‖u x - f x‖ ^ 2 ∂ν := by
  rw [← MemLp.toLp_sub, norm_sq_packet_toLp]
  rfl

private lemma integral_errors (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (hf : MemLp f 2 ν) :
    (∫ x, (‖u x - f x‖ ^ 2 + ‖w x - f x‖ ^ 2) ∂ν) =
      (∫ x, ‖u x - f x‖ ^ 2 ∂ν) + ∫ x, ‖w x - f x‖ ^ 2 ∂ν :=
  integral_add ((hu.sub hf).integrable_norm_pow two_ne_zero)
    ((hw.sub hf).integrable_norm_pow two_ne_zero)

-- Completing the square gives the bound without a separate estimate of the denominator.
private lemma branch_mismatch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b g : E} (hg : 0 < ‖g‖ ^ 2) (he : ‖a - g‖ ^ 2 + ‖b - g‖ ^ 2 ≤ ‖g‖ ^ 2 / 24) :
    0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧ ‖a - b‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 24 := by
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub' g a) 2
    rw [norm_sub_rev g a] at h
    nlinarith [sq_nonneg (‖a‖ - ‖a - g‖), sq_nonneg ‖b - g‖, sq_nonneg ‖b‖]
  · have h := sq_nonneg ‖a + b - (47 / 24 : ℝ) • g‖
    simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 47 / 24)] at h he ⊢
    linarith

/-- A single squared error budget for both branches, integrated over all unresolved labels.
In particular the errors need not be small at every momentum. -/
theorem packetTrialS_close_joint_of_integral (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (hf : MemLp f 2 ν) (hp : 0 < ∫ x, ‖f x‖ ^ 2 ∂ν)
    (he : (∫ x, (‖u x - f x‖ ^ 2 + ‖w x - f x‖ ^ 2) ∂ν) ≤ (∫ x, ‖f x‖ ^ 2 ∂ν) / 24) :
    0 < branchWeight ν u w ∧ 2 < packetTrialS ν u w (17 / 20) 0 := by
  rw [integral_errors hu hw hf] at he
  rw [← norm_sq_packet_toLp hf] at hp he
  rw [← norm_sq_packet_sub hu hf, ← norm_sq_packet_sub hw hf] at he
  have h := branch_mismatch hp he
  have hP : branchWeight ν u w = ‖hu.toLp u‖ ^ 2 + ‖hw.toLp w‖ ^ 2 := by
    rw [branchWeight, integral_add (hu.integrable_norm_pow two_ne_zero)
      (hw.integrable_norm_pow two_ne_zero), norm_sq_packet_toLp, norm_sq_packet_toLp]
  rw [← hP, norm_sq_packet_sub] at h
  exact ⟨h.1, lt_trans (by norm_num) (packetTrialS_of_mismatch hu hw h.1 h.2)⟩

/-- Each branch may have an error of one eighth of the reference amplitude in `L²`. -/
theorem packetTrialS_close_of_integral (hu : MemLp u 2 ν) (hw : MemLp w 2 ν)
    (hf : MemLp f 2 ν) (hp : 0 < ∫ x, ‖f x‖ ^ 2 ∂ν)
    (heu : (∫ x, ‖u x - f x‖ ^ 2 ∂ν) ≤ (∫ x, ‖f x‖ ^ 2 ∂ν) / 64)
    (hew : (∫ x, ‖w x - f x‖ ^ 2 ∂ν) ≤ (∫ x, ‖f x‖ ^ 2 ∂ν) / 64) :
    0 < branchWeight ν u w ∧ 2 < packetTrialS ν u w (17 / 20) 0 := by
  apply packetTrialS_close_joint_of_integral hu hw hf hp
  rw [integral_errors hu hw hf]
  linarith

/-- **Two branches close to the same packet.** For disjoint selections the two squared
errors can be paid for by the squared error of the whole scattered state. -/
theorem packetTrialS_close_joint {u w f : Lp ℂ 2 ν} (hf : 0 < ‖f‖)
    (he : ‖u - f‖ ^ 2 + ‖w - f‖ ^ 2 ≤ ‖f‖ ^ 2 / 24) :
    0 < branchWeight ν u w ∧ 2 < packetTrialS ν u w (17 / 20) 0 := by
  have hp := sq_pos_of_pos hf
  have hf' := norm_sq_packet_toLp (Lp.memLp f)
  have hu' := norm_sq_packet_sub (Lp.memLp u) (Lp.memLp f)
  have hw' := norm_sq_packet_sub (Lp.memLp w) (Lp.memLp f)
  simp only [Lp.toLp_coeFn] at hf' hu' hw'
  rw [hf'] at hp
  apply packetTrialS_close_joint_of_integral (Lp.memLp u) (Lp.memLp w) (Lp.memLp f) hp
  rw [integral_errors (Lp.memLp u) (Lp.memLp w) (Lp.memLp f), ← hu', ← hw', ← hf']
  exact he

/-- **Separate `L²` error bounds** for the two branches at fixed splitter settings. -/
theorem packetTrialS_close {u w f : Lp ℂ 2 ν} (hf : 0 < ‖f‖)
    (hu : ‖u - f‖ ≤ ‖f‖ / 8) (hw : ‖w - f‖ ≤ ‖f‖ / 8) :
    0 < branchWeight ν u w ∧ 2 < packetTrialS ν u w (17 / 20) 0 := by
  apply packetTrialS_close_joint hf
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu 2, pow_le_pow_left₀ (norm_nonneg _) hw 2,
    sq_nonneg ‖f‖]

end PhyslibColdAtoms.Scattering
