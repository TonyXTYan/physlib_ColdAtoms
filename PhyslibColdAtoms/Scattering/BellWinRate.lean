/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellRecord
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A fixed trial count for a CHSH win-rate test

## Overview

Choose the number of independent trials before sampling. For a proposed
CHSH excess δ above two, reject the local null when the fraction of wins
reaches 3/4 + δ/16. The threshold sits halfway between the local ceiling
and the alternative's guaranteed win probability. Hoeffding's inequality
gives the same upper bound exp(−n δ² / 128) on the two error probabilities.

## Key results

* `BellLaw.rate_false_alarm` bounds the chance of rejecting a local model.
* `BellLaw.rate_miss` bounds the chance of missing the alternative.
* `BellLaw.rate_errors_le_twentieth` gives a sufficient trial count
  for both errors to be at most 5%.

## Hypotheses

Each record has the same law, including the four equally likely settings
and every detection outcome. Records are independent. The count is fixed
before observing the sample. The trial count is sufficient and may be
very conservative. It gives no elapsed time without a source rate.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

/-- The empirical win probability for a record of predetermined length. -/
def winRate {n : ℕ} (r : Fin n → Shot) : ℝ := (∑ i, win (r i)) / n

/-- Reject when the empirical win rate is at least halfway from the local
ceiling to the guaranteed alternative win probability. -/
def rateReject (δ : ℝ) (n : ℕ) : Set (Fin n → Shot) :=
  {r | 3/4 + δ/16 ≤ winRate r}

variable (Q : BellLaw) {n : ℕ} {δ : ℝ}

private lemma upper_tail (hn : 0 < n) (hδ : 0 < δ)
    (Y : Shot → ℝ) (hY : ∀ s, Y s ∈ Set.Icc (0 : ℝ) 1) :
    (Q.trials n).real {r | n * (δ/16) ≤ ∑ i, (Y (r i) - ∫ s, Y s ∂Q.shot)} ≤
      Real.exp (-(n : ℝ) * δ^2 / 128) := by
  let X : Fin n → (Fin n → Shot) → ℝ :=
    fun i r => Y (r i) - ∫ s, Y s ∂Q.shot
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2)^2
  have hi : iIndepFun X (Q.trials n) :=
    iIndepFun_pi (μ := fun _ : Fin n => Q.shot)
      (X := fun _ s => Y s - ∫ t, Y t ∂Q.shot)
      (fun _ => (measurable_of_finite _).aemeasurable)
  have hs (i : Fin n) : HasSubgaussianMGF (X i) c (Q.trials n) := by
    have hm : (∫ r, Y (r i) ∂Q.trials n) = ∫ s, Y s ∂Q.shot :=
      integral_comp_eval (μ := fun _ : Fin n => Q.shot) (i := i)
        (measurable_of_finite Y).aestronglyMeasurable
    unfold X
    rw [← hm]
    exact hasSubgaussianMGF_of_mem_Icc (μ := Q.trials n)
      (X := fun r : Fin n → Shot => Y (r i))
      (measurable_of_finite _).aemeasurable (ae_of_all _ fun r => hY (r i))
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := Finset.univ)
    (c := fun _ => c) (fun i _ => hs i) (ε := n * (δ/16)) (by positivity)).trans_eq ?_
  congr 1
  simp [c]
  field_simp
  ring

/-- A local hidden-variable law has probability at most exp(−n δ² / 128)
of rejection at the stated fixed threshold. -/
theorem rate_false_alarm (hn : 0 < n) (hδ : 0 < δ) (h : Q.IsLocal) :
    (Q.trials n).real (rateReject δ n) ≤ Real.exp (-(n : ℝ) * δ^2 / 128) := by
  refine (measureReal_mono ?_).trans (Q.upper_tail hn hδ win win_mem)
  intro r hr
  change 3/4 + δ/16 ≤ (∑ i, win (r i)) / n at hr
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := (le_div_iff₀ hp).mp hr
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hh, mul_le_mul_of_nonneg_left (Q.local_win_le h) hp.le]

/-- Under a CHSH excess of at least δ, the chance that the win rate
falls below the threshold is at most exp(−n δ² / 128). -/
theorem rate_miss (hn : 0 < n) (hδ : 0 < δ) (hs : 2 + δ ≤ Q.chsh) :
    (Q.trials n).real (rateReject δ n)ᶜ ≤ Real.exp (-(n : ℝ) * δ^2 / 128) := by
  have hc (s : Shot) : 1 - win s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (win_mem s).2, sub_le_self _ (win_mem s).1⟩
  refine (measureReal_mono ?_).trans (Q.upper_tail hn hδ _ hc)
  intro r hr
  change ¬ (3/4 + δ/16 ≤ (∑ i, win (r i)) / n) at hr
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := (div_lt_iff₀ hp).mp (not_le.mp hr)
  have he : (∫ s, 1 - win s ∂Q.shot) = 1 - (1/2 + Q.chsh/8) := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, win_mean]
    simp
  simp only [Set.mem_ofPred_eq, he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hh, mul_le_mul_of_nonneg_left hs hp.le]

/-- Three units of exponential decay suffice for an error probability below 5%. -/
lemma exp_neg_three : Real.exp (-3) < 1 / 20 := by
  have h : 20 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (20 : ℝ) < 2.7182818283 ^ 3)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

/-- For one common test, n δ² ≥ 384 suffices to control both errors at 5%.
The first probability is under a local law and the second is under the alternative. -/
theorem rate_errors_le_twentieth (L : BellLaw) (hl : L.IsLocal)
    (hδ : 0 < δ) (hs : 2 + δ ≤ Q.chsh) (hn : 384 ≤ (n : ℝ) * δ^2) :
    (L.trials n).real (rateReject δ n) ≤ 1/20 ∧
    (Q.trials n).real (rateReject δ n)ᶜ ≤ 1/20 := by
  have hp : 0 < n := Nat.pos_of_ne_zero fun h => by norm_num [h] at hn
  have he : Real.exp (-(n : ℝ) * δ^2 / 128) ≤ 1/20 :=
    le_trans (Real.exp_le_exp.mpr (by linarith only [hn])) exp_neg_three.le
  exact ⟨(L.rate_false_alarm hp hδ hl).trans he, (Q.rate_miss hp hδ hs).trans he⟩

end
end PhyslibColdAtoms.Scattering.BellLaw
