/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellConcentration
import PhyslibColdAtoms.Scattering.BellEnvelope
import PhyslibColdAtoms.Scattering.BellFluctuations
import PhyslibColdAtoms.Scattering.BellSeparation
import PhyslibColdAtoms.Scattering.BellSigns
import PhyslibColdAtoms.Scattering.BinomialTails

/-!
# Finite-sample error control for the sign test

## Overview

Under a local law, a disagreement favours the positive sign with
probability at most one half. Conditional on any number of disagreements
we can therefore compare with fair signs. Under an alternative, reflect
the sign count and compare with an upper tail. At least 6400 disagreements
allow a sharper estimate than Hoeffding's inequality. For moderate
expected counts allow 0.001 for too few disagreements. From a mean of
12000 onwards average a quadratic upper bound over the count.

## Key results

* `BellLaw.sign_false_alarm` controls the rejection probability under
  every local law for every fixed trial count.
* `BellLaw.sign_miss` controls the miss probability from lower bounds
  on the expected signed total and the bias among disagreements.

## Hypotheses

Use the entire prespecified run of independent, identically distributed
trials with independent fair settings. The alternative must meet the
two quantitative count conditions. No positive disagreement rate is
required under the null.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory Set
noncomputable section

private theorem sign_mono (m : ℕ) :
    Monotone fun k => signRegion.indicator (1 : ℕ × ℕ → ℝ) (m, k) := by
  intro i j hij
  dsimp only
  by_cases hi : (m, i) ∈ signRegion
  · have hj : (m, j) ∈ signRegion := by
      refine ⟨hi.1, hi.2.trans ?_⟩
      change 2 * (i : ℝ) - m ≤ 2 * (j : ℝ) - m
      gcongr
    rw [indicator_of_mem hi, indicator_of_mem hj]
    exact le_rfl
  · rw [indicator_of_notMem hi]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem sign_anti (m : ℕ) :
    Antitone fun k => signRegionᶜ.indicator (1 : ℕ × ℕ → ℝ) (m, k) := by
  intro i j hij
  simp only [indicator_compl']
  exact sub_le_sub_left (sign_mono m hij) _

private theorem sign_upper {m : ℕ} {b : ℝ} (hb : signCut m = b) (k : ℕ) :
    signRegion.indicator (1 : ℕ × ℕ → ℝ) (m, k) ≤
      if b * Real.sqrt m ≤ 2 * ((k : ℝ) - m * 0.5) then 1 else 0 := by
  by_cases h : (m, k) ∈ signRegion
  · have he : signCut m * Real.sqrt m ≤ 2 * (k : ℝ) - m := h.2
    rw [hb] at he
    rw [indicator_of_mem h, ite_eq_left (by linarith only [he])]
    exact le_rfl
  · rw [indicator_of_notMem h]
    split <;> norm_num

private theorem sign_reflected {m : ℕ} {p b : ℝ} (hm : 0 < m)
    (h : signCut m + b ≤ (1 - 2 * p) * Real.sqrt m) (k : ℕ) (hk : k ≤ m) :
    signRegionᶜ.indicator (1 : ℕ × ℕ → ℝ) (m, m - k) ≤
      if b * Real.sqrt m ≤ 2 * ((k : ℝ) - m * p) then 1 else 0 := by
  by_cases h₁ : (m, m - k) ∈ signRegion
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h₁)]
    split <;> norm_num
  · have h₂ : 2 * ((m - k : ℕ) : ℝ) - m < signCut m * Real.sqrt m :=
      lt_of_not_ge fun hh => h₁ ⟨hm, hh⟩
    rw [Nat.cast_sub hk] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg m)
    rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg m)] at h₃
    rw [indicator_of_mem (mem_compl h₁), ite_eq_left (by linarith only [h₂, h₃])]
    exact le_rfl

private theorem sign_clip {m : ℕ} {q : ℝ} (hm : 6400 ≤ m)
    (hd : 3.34 ≤ (2 * q - 1) * Real.sqrt m) :
    signCut m + 1.675 ≤ (1 - 2 * max 0.47 (1 - q)) * Real.sqrt m := by
  rw [signCut, ite_eq_left hm]
  rcases le_total (1 - q) 0.47 with h|h
  · rw [max_eq_left h]
    have he : (80 : ℝ) ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm
    linarith only [he]
  · rw [max_eq_right h]
    linarith only [hd]

/-- Every local null has at most 5% false alarms. This applies even to
a source with no disagreements, and does not require a minimum run. -/
theorem sign_false_alarm (L : BellLaw) (hl : L.IsLocal) (n : ℕ) :
    (L.trials n).real (signReject n) ≤ 1 / 20 := by
  refine L.count_event_le_const n signRegion fun m _ => ?_
  refine (binMean_mono_param m L.signChance_mem (q := 0.5)
    (by norm_num [mem_Icc]) (by linarith only [L.local_signChance_le hl]) (sign_mono m)).trans ?_
  rcases m.eq_zero_or_pos with rfl|hm
  · have h : ((0, 0) : ℕ × ℕ) ∉ signRegion := fun e => (Nat.lt_irrefl 0) e.1
    rw [binMean_zero, indicator_of_notMem h]
    norm_num
  · by_cases hh : 6400 ≤ m
    · exact (binMean_upper_five hh (by norm_num [mem_Icc])
        (fun k _ => sign_upper (by simp [signCut, hh]) k)).trans (by norm_num)
    · exact (binMean_small hm (by norm_num [mem_Icc])
        (fun k _ => sign_upper (by simp [signCut, hh]) k)).trans (by norm_num)

private theorem sign_miss_one {m : ℕ} {q : ℝ} (hq : q ∈ Icc 0 1) :
    binMean m q (fun k => signRegionᶜ.indicator 1 (m, k)) ≤ 1 := by
  refine le_trans ?_ (binMean_const m q 1).le
  refine binMean_mono hq fun k _ => ?_
  by_cases h : (m, k) ∈ signRegionᶜ
  · rw [indicator_of_mem h]; exact le_rfl
  · rw [indicator_of_notMem h]; exact zero_le_one

private theorem sign_moderate {m : ℕ} {q : ℝ} (hq : q ∈ Icc 0 1)
    (hm : 0 < m) (h₁ : 6400 ≤ m → 3.34 ≤ (2 * q - 1) * Real.sqrt m)
    (h₂ : m < 6400 → 5 ≤ (2 * q - 1) * Real.sqrt m) (hd : 0 ≤ 2 * q - 1) :
    binMean m q (fun k => signRegionᶜ.indicator 1 (m, k)) ≤ 0.049 := by
  by_cases hh : 6400 ≤ m
  · let p := max 0.47 (1 - q)
    have hp : p ∈ Icc 0.47 0.5 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith only [hd])⟩
    have h : 1 - p ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith only [hp.1, hp.2]
    have hl : 1 - p ≤ q := by
      have h₀ : 1 - q ≤ p := le_max_right _ _
      linarith only [h₀]
    refine (binMean_anti_param m h hq hl (sign_anti m)).trans ?_
    rw [binMean_reflect]
    exact binMean_upper_margin hh hp (sign_reflected hm (sign_clip hh (h₁ hh)))
  · have hp : 1 - q ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith only [hq.1, hq.2]
    rw [← sub_sub_cancel (1 : ℝ) q, binMean_reflect]
    apply binMean_small hm hp
    apply sign_reflected hm
    rw [signCut, ite_eq_right hh]
    linarith only [h₂ (lt_of_not_ge hh)]

private theorem sign_miss_moderate {n : ℕ} {p q : ℝ} (hp : p ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) (hx : n * p ≤ 12000) (hy : 420 ≤ (2 * q - 1) * (n * p)) :
    binMean n p (fun m => binMean m q (fun k => signRegionᶜ.indicator 1 (m, k))) ≤ 0.05 := by
  have hx₀ : 0 ≤ n * p := mul_nonneg (Nat.cast_nonneg n) hp.1
  have hd : 0 < 2 * q - 1 := pos_of_mul_pos_left (by linarith only [hy]) hx₀
  have hx' : 0 < n * p := pos_of_mul_pos_right (by linarith only [hy]) hd.le
  let f := fun m : ℕ => if (m : ℝ) < n * p - 3.75 * Real.sqrt (n * p) then (1 : ℝ) else 0
  calc
    _ ≤ binMean n p (fun m => 0.049 + f m) := by
      refine binMean_mono hp fun m _ => ?_
      unfold f
      split
      · exact (sign_miss_one hq).trans (by norm_num)
      · next h =>
          obtain ⟨hm, h₁, h₂⟩ := sign_separation hx₀ hx (by linarith only [hq.2]) hy
            (le_of_not_gt h)
          rw [add_zero]
          exact sign_moderate hq hm h₁ h₂ hd.le
    _ ≤ _ := by
      rw [binMean_add, binMean_const]
      have h : binMean n p f ≤ 0.001 := binMean_few n hp hx'
      linarith only [h]


private theorem sign_high {m : ℕ} {q x : ℝ} (hq : q ∈ Icc 0 1)
    (hx : 12000 ≤ x) (hd : 0 ≤ 2 * q - 1)
    (hy : 3.325 ^ 2 ≤ (2 * q - 1) ^ 2 * x) :
    binMean m q (fun k => signRegionᶜ.indicator 1 (m, k)) ≤
      0.0498 - 0.17 * (((m : ℝ) - x) / x) + (((m : ℝ) - x) / x) ^ 2 +
        (if (m : ℝ) < 0.95 * x then 1 else 0) := by
  by_cases h : (m : ℝ) < 0.95 * x
  · rw [ite_eq_left h]
    exact (sign_miss_one hq).trans (by linarith only [sq_nonneg (((m : ℝ) - x) / x - 0.085)])
  rw [ite_eq_right h, add_zero]
  let t := ((m : ℝ) - x) / x
  have hx₀ : 0 < x := by linarith only [hx]
  have ht : -0.05 ≤ t := (le_div_iff₀ hx₀).mpr (by linarith only [h])
  have hm : 11400 ≤ m := by
    exact_mod_cast (show (11400 : ℝ) ≤ m by linarith only [hx, h])
  let p := max 0.48 (1 - q)
  have hp : p ∈ Icc 0.48 0.5 :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith only [hd])⟩
  have hr : 1 - p ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith only [hp.1, hp.2]
  have hl : 1 - p ≤ q := by
    have h₀ : 1 - q ≤ p := le_max_right _ _
    linarith only [h₀]
  have hg : signCut m + missCut t ≤ (1 - 2 * p) * Real.sqrt m := by
    rw [signCut, ite_eq_left (by omega)]
    dsimp only [p]
    rcases le_total (1 - q) 0.48 with hq'|hq'
    · rw [max_eq_left hq']
      have he : (100 : ℝ) ≤ Real.sqrt m := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
        exact_mod_cast (by omega : 10000 ≤ m)
      linarith only [he, (missCut_mem ht).2]
    · rw [max_eq_right hq', show 1 - 2 * (1 - q) = 2 * q - 1 by ring]
      exact sign_gap hx₀ hd hy (le_of_not_gt h)
  refine (binMean_anti_param m hr hq hl (sign_anti m)).trans ?_
  rw [binMean_reflect]
  exact (binMean_upper_fine hm hp (missCut_mem ht)
    (sign_reflected (by omega) hg)).trans (sign_envelope ht)

/-- A positive expected total of at least 420, together with bias
squared times expected disagreements at least 3.325², makes the miss
probability at most 5%. Both conditions concern population means. -/
theorem sign_miss (Q : BellLaw) {n : ℕ}
    (hy : 420 ≤ (2 * Q.signChance - 1) * (n * Q.activity))
    (hs : 3.325 ^ 2 ≤ (2 * Q.signChance - 1) ^ 2 * (n * Q.activity)) :
    (Q.trials n).real (signReject n)ᶜ ≤ 1 / 20 := by
  change (Q.trials n).real {r | (activeCount r, plusCount r) ∈ signRegionᶜ} ≤ _
  rw [Q.count_event]
  refine le_trans (b := (0.05 : ℝ)) ?_ (by norm_num)
  rcases le_total (n * Q.activity) 12000 with hx|hx
  · exact sign_miss_moderate Q.activity_mem Q.signChance_mem hx hy
  · have hd : 0 < 2 * Q.signChance - 1 :=
      pos_of_mul_pos_left (by linarith only [hy]) (by linarith only [hx] : 0 ≤ n * Q.activity)
    exact binMean_fluctuation_bound Q.activity_mem rfl hx
      (fun _ _ => sign_high Q.signChance_mem hx hd.le hs) (binMean_low n Q.activity_mem hx)


end
end PhyslibColdAtoms.Scattering.BellLaw
