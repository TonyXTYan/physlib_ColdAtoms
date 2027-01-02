/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellWinRate

/-!
# Evidence from rare disagreements in a Bell test

## Overview

Two missed detections win at the first three setting pairs and lose at
the fourth. Subtract this known win indicator on each recorded trial.
The resulting change X is zero when the two scores agree, including on
all double misses. Otherwise X is +1 at the fourth setting pair and −1
at the other three.

Multiply the factors 1 + b X on all trials. Under the local null the
mean factor is at most one. For an alternative with mean change at least
2 b f and second moment at most f, the reciprocal factor has mean at most
1 − b² f. Independence makes both expectations factor over the records.
Applying Markov's inequality in the two directions controls both errors.

## Key results

* `BellLaw.product_false_alarm` bounds the chance of a final product
  of at least 20 under the local null by 5%.
* `BellLaw.product_miss` bounds the probability of falling short of 20
  under the alternative by 20 exp(−n b² f).
* `BellLaw.product_miss_le_twentieth` gives a trial budget using only
  the signed CHSH value and the double-miss probabilities.

## Hypotheses

The trial count and 0 < b < 1 are fixed before observing data. Records
are independent with one common law and uniform independent settings.
The frequency bound f is used only to guarantee power against the
alternative. No knowledge of the admission rate is required under the
local null. A fixed sample includes every incident pair.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory
noncomputable section

/-- Multiply one positive factor per trial when 0 < b < 1.
If the two local scores agree the factor is one. -/
def evidence (b : ℝ) {n : ℕ} (r : Fin n → Shot) : ℝ :=
  ∏ i, (1 + b * change (r i))

/-- The rejection region of the fixed-count test at a 5% false-alarm level. -/
def productReject (b : ℝ) (n : ℕ) : Set (Fin n → Shot) := {r | 20 ≤ evidence b r}

variable {b f : ℝ} {n : ℕ}

private lemma factor_pos (hb : 0 < b) (hu : b < 1) (s : Shot) :
    0 < 1 + b * change s := by
  rcases change_values s with h|h|h <;> rw [h] <;> linarith

/-- The statistic remains positive for every possible sample. -/
theorem evidence_pos (hb : 0 < b) (hu : b < 1) (r : Fin n → Shot) :
    0 < evidence b r :=
  Finset.prod_pos fun _ _ => factor_pos hb hu _

variable (Q : BellLaw)

private lemma evidence_mean (b : ℝ) (n : ℕ) :
    (∫ r, evidence b r ∂Q.trials n) = (1 + b * (∫ s, change s ∂Q.shot)) ^ n := by
  unfold evidence trials
  rw [integral_fintype_prod_eq_pow (fun s => 1 + b * change s), Fintype.card_fin,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  simp

/-- Local models give a nonpositive mean change, so the product reaches
20 at the end of the fixed sample with probability at most 5%. -/
theorem product_false_alarm (hb : 0 < b) (hu : b < 1) (h : Q.IsLocal) (n : ℕ) :
    (Q.trials n).real (productReject b n) ≤ 1/20 := by
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := Q.trials n) (f := evidence b)
    (ae_of_all _ fun r => (evidence_pos hb hu r).le) Integrable.of_finite 20
  have hm : (∫ s, change s ∂Q.shot) ≤ 0 := by
    rw [change_mean]
    linarith only [Q.local_chsh_le h]
  have hl : 0 ≤ 1 + b * (∫ s, change s ∂Q.shot) := by
    have hi := integral_nonneg (μ := Q.shot) (f := fun s => 1 + b * change s)
      (fun s => (factor_pos hb hu s).le)
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul] at hi
    simpa using hi
  have hh : (1 + b * (∫ s, change s ∂Q.shot)) ^ n ≤ 1 :=
    pow_le_one₀ hl (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb.le hm))
  rw [evidence_mean] at hM
  unfold productReject
  linarith only [hh, hM]

-- This identity is exact for a three-valued variable. No estimate of an
-- infinite series is needed even for a large sample.
private lemma inv_factor (hb : 0 < b) (hu : b < 1) (s : Shot) :
    (1 - b^2) * (1 + b * change s)⁻¹ =
      (1 - b^2) + b^2 * change s ^ 2 - b * change s := by
  rw [← div_eq_mul_inv, div_eq_iff (factor_pos hb hu s).ne']
  rcases change_values s with h|h|h <;> rw [h] <;> ring

/-- A lower bound on the mean and an upper bound on the second moment
control the reciprocal even when the nonzero observations are rare. -/
theorem reciprocal_mean_le (hb : 0 < b) (hu : b < 1)
    (hm : 2 * b * f ≤ ∫ s, change s ∂Q.shot) (hv : (∫ s, change s ^ 2 ∂Q.shot) ≤ f) :
    (∫ s, (1 + b * change s)⁻¹ ∂Q.shot) ≤ 1 - b^2 * f := by
  have hf := (integral_nonneg (μ := Q.shot) (fun s => sq_nonneg (change s))).trans hv
  apply le_of_mul_le_mul_left _ (show 0 < 1 - b^2 by nlinarith)
  rw [← integral_const_mul]
  simp_rw [inv_factor hb hu]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg b),
    mul_le_mul_of_nonneg_left hm hb.le, mul_nonneg (pow_nonneg hb.le 4) hf]

private lemma inv_evidence_mean (hb : 0 < b) (hu : b < 1)
    (hm : 2 * b * f ≤ ∫ s, change s ∂Q.shot) (hv : (∫ s, change s ^ 2 ∂Q.shot) ≤ f)
    (n : ℕ) :
    (∫ r, (evidence b r)⁻¹ ∂Q.trials n) ≤ Real.exp (-(n : ℝ) * b^2 * f) := by
  unfold evidence trials
  simp_rw [← Finset.prod_inv_distrib]
  rw [integral_fintype_prod_eq_pow (fun s => (1 + b * change s)⁻¹), Fintype.card_fin,
    show -(n : ℝ) * b^2 * f = n * (-(b^2 * f)) by ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (integral_nonneg fun s => (inv_pos.mpr (factor_pos hb hu s)).le)
    ((Q.reciprocal_mean_le hb hu hm hv).trans ?_) n
  simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(b^2 * f))

/-- Under the alternative the chance that the product falls short of 20
is at most 20 exp(−n b² f). The count scales inversely with f at fixed b. -/
theorem product_miss (hb : 0 < b) (hu : b < 1)
    (hm : 2 * b * f ≤ ∫ s, change s ∂Q.shot) (hv : (∫ s, change s ^ 2 ∂Q.shot) ≤ f)
    (n : ℕ) :
    (Q.trials n).real (productReject b n)ᶜ ≤ 20 * Real.exp (-(n : ℝ) * b^2 * f) := by
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := Q.trials n)
    (f := fun r => (evidence b r)⁻¹)
    (ae_of_all _ fun r => (inv_pos.mpr (evidence_pos hb hu r)).le) Integrable.of_finite (1/20)
  have hs : (productReject b n)ᶜ ⊆ {r | 1/20 ≤ (evidence b r)⁻¹} := by
    intro r hr
    change ¬ 20 ≤ evidence b r at hr
    simpa only [one_div, Set.mem_ofPred_eq] using
      one_div_le_one_div_of_le (evidence_pos hb hu r) (not_le.mp hr).le
  refine (measureReal_mono hs).trans ?_
  linarith only [hM.trans (Q.inv_evidence_mean hb hu hm hv n)]

/-- Six units of exponential decay control the missed-detection probability
at 5%. A bound on the second moment can be supplied directly. -/
theorem product_power (hb : 0 < b) (hu : b < 1) (hs : 2 + 16 * b * f ≤ Q.chsh)
    (hv : (∫ s, change s ^ 2 ∂Q.shot) ≤ f) (hn : 6 ≤ (n : ℝ) * b^2 * f) :
    (Q.trials n).real (productReject b n)ᶜ ≤ 1/20 := by
  have hm : 2 * b * f ≤ ∫ s, change s ∂Q.shot := by
    rw [change_mean]
    linarith only [hs]
  refine (Q.product_miss hb hu hm hv n).trans ?_
  have he : Real.exp (-(n : ℝ) * b^2 * f) ≤ Real.exp (-3 + -3) :=
    Real.exp_le_exp.mpr (by linarith only [hn])
  rw [Real.exp_add] at he
  have hp := mul_self_le_mul_self (Real.exp_pos _).le exp_neg_three.le
  linarith only [he, hp]

/-- An excess of at least 16 b f and a double-miss probability of at least
1 − f at every setting suffice for a missed-detection probability of at most
5% once n b² f reaches six. The unknown f need not be supplied to the test. -/
theorem product_miss_le_twentieth (hb : 0 < b) (hu : b < 1) (hs : 2 + 16 * b * f ≤ Q.chsh)
    (hd : ∀ a b, 1 - f ≤ Q.cell a b none none) (hn : 6 ≤ (n : ℝ) * b^2 * f) :
    (Q.trials n).real (productReject b n)ᶜ ≤ 1/20 :=
  Q.product_power hb hu hs (Q.change_sq_le hd) hn

end
end PhyslibColdAtoms.Scattering.BellLaw
