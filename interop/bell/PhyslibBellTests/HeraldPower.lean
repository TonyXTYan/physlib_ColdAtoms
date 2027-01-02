/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Count

/-!
# Power at random herald times

## Overview

Suppose each active trial has conditional mean reciprocal factor at most
r under an alternative law. Divide the reciprocal product by r for every
herald. This gives a nonnegative supermartingale, so a single application
of Ville's inequality controls its maximum over all slots. This argument
does not require an independent sequence of accepted records.

## Key results

* `uniform_power` bounds crossings of a count-dependent lower boundary.
* `lower_tail` controls small evidence at any time after K heralds.
* `stopped_power` bounds the miss probability by c rᴷ if K heralds arrive.
* `calendar_power` adds a term for insufficient heralds by a deadline.

## Hypotheses

The score lies between −1 and 1. Both the herald and the stake are
predictable. Stakes on active trials have a common cap below one.
The discount r is positive. The bounds decay with K if r < 1. The
reciprocal bound conditions on the full history given a herald. This
power assumption under the alternative is separate from the local null
used to control false alarms.
-/

namespace PhyslibBellTests.Herald

open PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH MeasureTheory Filter
noncomputable section

variable {Ω : Type*} {r d c : ℝ}

private def compensate (s : Set Ω) (r : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  (fun _ => (1 : ℝ)) + r⁻¹ • s.indicator (f⁻¹ - (fun _ => r))

private lemma compensate_active {s : Set Ω} {f : Ω → ℝ} {ω : Ω}
    (hr : 0 < r) (hw : ω ∈ s) : compensate s r f ω = r⁻¹ * (f ω)⁻¹ := by
  simp only [compensate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hw,
    Pi.sub_apply, Pi.inv_apply, mul_sub, inv_mul_cancel₀ hr.ne']
  ring

private lemma compensate_idle {s : Set Ω} {f : Ω → ℝ} {ω : Ω}
    (hw : ω ∉ s) : compensate s r f ω = 1 := by
  simp [compensate, hw]

variable [m : MeasurableSpace Ω] {F : Filtration ℕ m} {μ : Measure Ω}
    [IsProbabilityMeasure μ]

private lemma compensate_drift {H : MeasurableSpace Ω} {s : Set Ω}
    (hH : H ≤ m) (hs : MeasurableSet[H] s) (hr : 0 < r)
    {f : Ω → ℝ} (hi : Integrable f⁻¹ μ)
    (h : μ s ≠ 0 → (ProbabilityTheory.cond μ s)[f⁻¹ | H] ≤ᵐ[
      ProbabilityTheory.cond μ s] fun _ => r) :
    μ[compensate s r f | H] ≤ᵐ[μ] 1 := by
  let _ := m
  have hg := hi.sub (integrable_const r)
  have ha : ∀ᵐ ω ∂μ, ω ∈ s → μ[f⁻¹ - (fun _ => r) | H] ω ≤ 0 := by
    refine active_drift hH hs hg fun hp => ?_
    let _ := ProbabilityTheory.cond_isProbabilityMeasure hp
    have hf : Integrable f⁻¹ (ProbabilityTheory.cond μ s) :=
      hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp)
    filter_upwards [h hp, condExp_sub hf (integrable_const r) H] with ω hw he
    rw [he, Pi.sub_apply, condExp_const hH]
    exact sub_nonpos.mpr hw
  have hj := hg.indicator (hH s hs)
  filter_upwards [ha, condExp_indicator hg hs,
    condExp_smul (μ := μ) r⁻¹ (s.indicator (f⁻¹ - (fun _ => r))) H,
    condExp_add (integrable_const (1 : ℝ)) (hj.smul r⁻¹) H] with ω hω he h₁ h₂
  unfold compensate
  rw [h₂, Pi.add_apply, condExp_const hH, h₁, Pi.smul_apply, smul_eq_mul, he]
  apply add_le_of_nonpos_right
  apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le
  by_cases hw : ω ∈ s
  · rw [Set.indicator_of_mem hw]
    exact hω hw
  · rw [Set.indicator_of_notMem hw]

variable (R : Run F) (b : Strategy F) (signal : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet[F n] (signal n)) {X : Record → ℝ}
    (hx : ∀ z, |X z| ≤ 1) (hd : d < 1)
    (hb : ∀ n ω, ω ∈ signal n → (b n).value ω ≤ d)

include hx hb in
private lemma active_lower {n : ℕ} {ω : Ω} (hw : ω ∈ signal n) :
    1 - d ≤ R.factors (masked b signal hs) X n ω := by
  rw [factor_active R b signal hs X hw]
  exact (sub_le_sub_left (hb n ω hw) 1).trans
    (factor_lower hx ((b n).range ω).1 (R.read n ω))

include hx hd hb in
private lemma inverse_bounded :
    Factors F (fun n => (R.factors (masked b signal hs) X n)⁻¹) := by
  refine ⟨fun n => ((R.bounded _ hx).known n).inv, fun n ω => ?_,
    max 1 (1-d)⁻¹, fun n ω => ?_⟩
  · exact inv_nonneg.mpr ((R.bounded _ hx).nonneg n ω)
  · rw [Pi.inv_apply]
    by_cases hw : ω ∈ signal n
    · refine le_max_of_le_right ?_
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hd)
        (active_lower R b signal hs hx hb hw)
    · rw [factor_idle R b signal hs X hw, inv_one]
      exact le_max_left _ _

include hx hd hb in
private lemma compensated_bounded (hr : 0 < r) :
    Factors F (fun n => compensate (signal n) r (R.factors (masked b signal hs) X n)) := by
  have hf := inverse_bounded R b signal hs hx hd hb
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨fun n => ?_, fun n ω => ?_, max 1 (r⁻¹ * C), fun n ω => ?_⟩
  · have hm := F.mono (Nat.le_succ n) _ (hs n)
    exact measurable_const.add ((((hf.known n).sub measurable_const).indicator hm).const_smul _)
  · by_cases hw : ω ∈ signal n
    · rw [compensate_active hr hw]
      exact mul_nonneg (inv_pos.mpr hr).le (hf.nonneg n ω)
    · rw [compensate_idle hw]
      exact zero_le_one
  · by_cases hw : ω ∈ signal n
    · rw [compensate_active hr hw]
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hC n ω) (inv_pos.mpr hr).le)
    · rw [compensate_idle hw]
      exact le_max_left _ _

include hx hd hb in
private lemma product_cancel (hr : 0 < r) (n : ℕ) (ω : Ω) :
    capital (fun i => compensate (signal i) r (R.factors (masked b signal hs) X i)) n ω *
      (R.evidence (masked b signal hs) X n ω * r ^ count signal n ω) = 1 := by
  unfold Run.evidence
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capital_succ, Pi.mul_apply, capital_succ _ n, Pi.mul_apply]
    by_cases hw : ω ∈ signal n
    · have hf := (sub_pos.mpr hd).trans_le (active_lower R b signal hs hx hb hw)
      rw [count_active signal hw, pow_succ, compensate_active hr hw]
      field_simp
      rw [mul_assoc]
      exact ih
    · rw [count_idle signal hw, compensate_idle hw, factor_idle R b signal hs X hw, mul_one,
        mul_one]
      exact ih

/-- A conditional upper bound on the mean reciprocal of the next active
factor. This is imposed only under the alternative, given the history
and a herald with positive probability. -/
def Reciprocal (μ : Measure Ω) (X : Record → ℝ) (r : ℝ) : Prop :=
  ∀ n, μ (signal n) ≠ 0 →
    (ProbabilityTheory.cond μ (signal n))[(R.factors b X n)⁻¹ | F n] ≤ᵐ[
      ProbabilityTheory.cond μ (signal n)] fun _ => r

include hx hd hb in
private lemma compensated_step (hr : 0 < r) (h : Reciprocal R b signal μ X r) (n : ℕ) :
    μ[compensate (signal n) r (R.factors (masked b signal hs) X n) | F n] ≤ᵐ[μ] 1 := by
  refine compensate_drift (F.le n) (hs n) hr
    ((inverse_bounded R b signal hs hx hd hb).integrable n) fun hp => ?_
  refine (condExp_congr_ae ?_).trans_le (h n hp)
  filter_upwards [ProbabilityTheory.ae_cond_mem (F.le n _ (hs n))] with ω hw
  rw [Pi.inv_apply, Pi.inv_apply, factor_active R b signal hs X hw]

include hx hd hb in
/-- **A uniform lower boundary under the alternative.**
The probability that the evidence ever falls to or below ε divided by
r raised to the current active count is at most ε. This allows every
history-dependent monitoring rule under the same reciprocal bound. -/
theorem uniform_power (hr : 0 < r) (h : Reciprocal R b signal μ X r) {ε : ℝ} (he : 0 < ε) :
    μ.real {ω | ∃ n, R.evidence (masked b signal hs) X n ω * r ^ count signal n ω ≤ ε} ≤ ε := by
  have hf := compensated_bounded R b signal hs hx hd hb hr
  have h₁ := hf.anytime (compensated_step R b signal hs hx hd hb hr h)
    (one_div_pos.mpr he)
  rw [one_div_one_div] at h₁
  refine (measureReal_mono ?_).trans h₁
  rintro ω ⟨n, hn⟩
  refine ⟨n, (div_le_iff₀ he).mpr ?_⟩
  exact (product_cancel R b signal hs hx hd hb hr n ω).symm.le.trans
    (mul_le_mul_of_nonneg_left hn (hf.capital_nonneg n ω))

include hx hd hb in
/-- For 0 < r ≤ 1, the probability that K trials fire and the evidence
is at most c at that time or later is at most c rᴷ. This includes paths
that had previously crossed c. No arrival assumption is needed. -/
theorem lower_tail (hr : r ∈ Set.Ioc (0 : ℝ) 1) (h : Reciprocal R b signal μ X r)
    (hc : 0 < c) (K : ℕ) :
    μ.real {ω | ∃ n, K ≤ count signal n ω ∧ R.evidence (masked b signal hs) X n ω ≤ c} ≤
      c * r^K := by
  refine (measureReal_mono ?_).trans
    (uniform_power R b signal hs hx hd hb hr.1 h (mul_pos hc (pow_pos hr.1 K)))
  rintro ω ⟨n, hn, he⟩
  exact ⟨n, mul_le_mul he (pow_le_pow_of_le_one hr.1.le hr.2 hn)
    (pow_pos hr.1 _).le hc.le⟩

include hx hd hb in
/-- A run reaching K signals almost surely has miss probability at most
c rᴷ by its Kth signal, even for dependent trials and delays. -/
theorem stopped_power (hr : 0 < r) (h : Reciprocal R b signal μ X r)
    (hc : 0 < c) (K : ℕ) (hreach : ∀ᵐ ω ∂μ, ∃ n, K ≤ count signal n ω) :
    μ.real {ω | ∀ i, count signal i ω ≤ K →
      R.evidence (masked b signal hs) X i ω < c} ≤ c * r^K := by
  refine le_trans ?_ (uniform_power R b signal hs hx hd hb hr h (mul_pos hc (pow_pos hr K)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hreach] with ω hω
  intro hw
  obtain ⟨n, hn⟩ := hω
  obtain ⟨i, _, hi⟩ := count_hit signal hn
  refine ⟨i, ?_⟩
  rw [hi]
  exact mul_le_mul_of_nonneg_right (hw i hi.le).le (pow_pos hr K).le

include hx hd hb in
/-- At a fixed calendar deadline n, add the probability of receiving fewer
than K heralds. No independence of the two possible causes of failure
is assumed. -/
theorem calendar_power (hr : 0 < r) (h : Reciprocal R b signal μ X r)
    (hc : 0 < c) (K n : ℕ) :
    μ.real {ω | ∀ i ≤ n, R.evidence (masked b signal hs) X i ω < c} ≤
      μ.real {ω | count signal n ω < K} + c * r^K := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (uniform_power R b signal hs hx hd hb hr h (mul_pos hc (pow_pos hr K)))))
  intro ω hω
  rcases lt_or_ge (count signal n ω) K with hK | hK
  · exact Or.inl hK
  obtain ⟨i, hi, he⟩ := count_hit signal hK
  refine Or.inr ⟨i, ?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_right (hω i hi).le (pow_pos hr K).le

end
end PhyslibBellTests.Herald
