/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.StoppedMoment
import PhyslibColdAtoms.Trap.CoolingWindow

/-!
# How well does the rate at rest predict a run of cooling cycles?

## Overview

At maximum linear damping the total rate at rest is a quarter of a
photon per lifetime. During 50 lifetimes the estimate at rest is 12.5
photons. Re-evaluating the six-beam rate after every cycle changes the
expected count by less than 0.0001 for sufficiently small kicks.

Up to and including the 75th kick the shift stays within 1/30 of a
linewidth. The rate is at most 0.2502 in this interval. Stop the clock
after 76 events to bound the probability of ever leaving the interval.
Use the second moment of the stopped count to control the quadratic
rate correction. On exceptional paths use a cap valid at every speed.

## Key results

* `CoolingRun.count_bound` bounds the probability of reaching 76 cycles.
* `CoolingRun.exit` bounds the probability of an excursion at any time.
* `CoolingRun.mean_sharp` bounds the bias of using the scattering rate at rest.

## Hypotheses

The model has six equal beams with shared saturation, axial motion,
zero magnetic field, detuning −1/2 and saturation 1/3 per beam. It
assumes instantaneous stationary rates at the current velocity. Counts
obey the crossing equation of `JumpLaw`. The atom starts from rest and
each completed cycle changes the Doppler shift by at most 2/4500 of a
linewidth. No independence or symmetry of the steps is needed. The
intensity cap here does not apply to a coherently driven single atom
just because it has the same mean rate at rest.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

open MeasureTheory Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total photon rate after the observed number of completed cycles.
A detector need not see these photons. -/
def cycleRate (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  movingRate 1 (-1 / 2) (1 / 3) (u (N t ω) ω)

/-- A 50-lifetime run in the six-beam model, with arbitrary allowed
changes in velocity at the completed cycles. -/
structure CoolingRun (P : Measure Ω) (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ) : Prop where
  /-- Evaluate crossing fluxes at the rate after the preceding cycles. -/
  law : JumpLaw P N (cycleRate N u) 50
  /-- Initially the atom is at rest. -/
  rest : ∀ ω, u 0 ω = 0
  /-- The step is bounded for each completed cycle. -/
  step : ∀ ω j, j < N 50 ω → |u (j + 1) ω - u j ω| ≤ 2 / 4500

set_option maxRecDepth 4096 in
private theorem small_tail : poissonTail 76 (1251 / 5000 * 50) < 1 / 10 ^ 33 := by
  rw [show (1251 : ℝ) / 5000 * 50 = 1251 / 100 by norm_num]
  refine lt_of_le_of_lt (poissonTail_geometric (by norm_num) (by norm_num)) ?_
  have h : Real.exp (-(1251 / 100)) ≤ ((2.718 : ℝ) ^ 12)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    exact le_trans ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718)
      (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) 12).trans_eq h12.symm)
      (Real.exp_le_exp.mpr (by norm_num))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) (by norm_num))
  norm_num [Nat.factorial]

variable {P : Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ} {t : ℝ}

private theorem local_shift (h : CoolingRun P N u) (ht : t ∈ Icc 0 50)
    {ω : Ω} (hn : N t ω < 76) :
    |u (N t ω) ω| ≤ N t ω * (2 / 4500 : ℝ) ∧ |u (N t ω) ω| ≤ 1 / 30 := by
  have h' := partial_shift (v := fun i => u i ω) (h.step ω)
    (h.law.increasing ω ht (show (50 : ℝ) ∈ Icc 0 50 by norm_num) ht.2)
  rw [h.rest, abs_zero, zero_add] at h'
  have hn' : (N t ω : ℝ) ≤ 75 := by exact_mod_cast Nat.le_of_lt_succ hn
  exact ⟨h', by linarith⟩

/-- Rate envelope before the threshold, regardless of the directions of
the preceding kicks. -/
theorem CoolingRun.local_rate (h : CoolingRun P N u) (ht : t ∈ Icc 0 50)
    {ω : Ω} (hn : N t ω < 76) :
    1 / 4 ≤ cycleRate N u t ω ∧ cycleRate N u t ω ≤ (1 + 1 / 1350) / 4 := by
  have hu := (local_shift h ht hn).2
  have hx := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hx
  obtain ⟨_, hlow⟩ := rate_correction (show (u (N t ω) ω) ^ 2 ≤ 1 / 24 by linarith)
  have hhigh := (abs_le.mp (cooling_window hu).1).2
  unfold cycleRate
  constructor
  · linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (u (N t ω) ω)),
      sq_nonneg (u (N t ω) ω)]
  · linarith

private theorem pre_cap (h : CoolingRun P N u) (s : ℝ) (hs : s ∈ Ioo 0 50)
    (ω : Ω) (hn : N s ω < 76) : cycleRate N u s ω ≤ 1251 / 5000 :=
  (h.local_rate (Ioo_subset_Icc_self hs) hn).2.trans (by norm_num)

variable [IsProbabilityMeasure P]

set_option maxRecDepth 4096 in
/-- Fewer than one in 10³³ runs reach 76 completed cycles. Below that
threshold the motion itself preserves the tighter rate cap. -/
theorem CoolingRun.count_bound (h : CoolingRun P N u) :
    countTail P N 76 50 < 1 / 10 ^ 33 := by
  exact lt_of_le_of_lt (h.law.before (by norm_num) (pre_cap h) ⟨by norm_num, le_rfl⟩) small_tail

/-- Excursions beyond 1/30 of a linewidth require at least 76 cycles. -/
theorem CoolingRun.exit (h : CoolingRun P N u) :
    P.real (exitSet (N 50) u (1 / 30)) < 1 / 10 ^ 33 := by
  have hs := exit_subset (m := 75) (U := 0) (by simp [h.rest]) h.step
    (by norm_num) (by norm_num : (0 : ℝ) + (75 : ℕ) * (2 / 4500 : ℝ) ≤ 1 / 30)
  exact lt_of_le_of_lt (measureReal_mono hs) h.count_bound

-- Cap times t bounds the mean of the stopped process. Its second
-- moment, times the quadratic rate correction per kick squared,
-- bounds the additional mean rate on paths with fewer than 76 kicks.
private def rateEnvelope (t : ℝ) : ℝ :=
  let x := 1251 / 5000 * t
  1 / 4 + (2 / 4500) ^ 2 / 6 * (x + x ^ 2) + 1 / 10 ^ 33

private theorem expected_rate (h : CoolingRun P N u) (ht : t ∈ Ioo 0 50) :
    (1 - 1 / 10 ^ 33) / 4 ≤ ∫ ω in {ω | N t ω < 76}, cycleRate N u t ω ∂P ∧
      (∫ ω, cycleRate N u t ω ∂P) ≤ rateEnvelope t := by
  let S := {ω | N t ω < 76}
  let c : ℝ := (2 / 4500) ^ 2 / 6
  let Y := fun ω => (↑(min (N t ω) 76) : ℝ) ^ 2
  let g := fun ω => 1 / 4 + c * Y ω
  have ht' := Ioo_subset_Icc_self ht
  have hm : MeasurableSet S := measurableSet_lt (h.law.measurable _ ht') measurable_const
  have hp : P.real Sᶜ ≤ 1 / 10 ^ 33 := by
    refine le_trans (measureReal_mono ?_) h.count_bound.le
    intro ω hω
    exact (le_of_not_gt hω).trans (h.law.increasing ω ht' ⟨by norm_num, le_rfl⟩ ht'.2)
  have hi := h.law.integrable _ ht
  have hlow := setIntegral_mono_on (integrable_const (1 / 4 : ℝ)).integrableOn
    hi.integrableOn hm (fun _ hω => (h.local_rate ht' hω).1)
  have hy : Integrable Y P := stopped_integrable (N := N) (h.law.measurable t ht') 76
  have hg : Integrable g P := (integrable_const _).add (hy.const_mul c)
  have hhigh : (∫ ω in S, cycleRate N u t ω ∂P) ≤ ∫ ω, g ω ∂P := by
    refine le_trans (setIntegral_mono_on hi.integrableOn hg.integrableOn hm ?_)
      (setIntegral_le_integral hg (ae_of_all _ (fun ω => by unfold g Y c; positivity)))
    intro ω hω
    obtain ⟨ha, hb⟩ := local_shift h ht' (ω := ω) hω
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs hs'
    have hu := (rate_correction (show (u (N t ω) ω) ^ 2 ≤ 1 / 24 by linarith)).1
    unfold g c Y cycleRate
    rw [min_eq_left (le_of_lt (show N t ω < 76 from hω))]
    linarith
  have hbad := setIntegral_mono_on hi.integrableOn
    (integrable_const (1 : ℝ)).integrableOn hm.compl (fun ω _ => by
      unfold cycleRate
      exact (moving_cap (by norm_num) (by norm_num) _ _).2.trans (by norm_num))
  rw [setIntegral_const, smul_eq_mul] at hlow hbad
  constructor
  · rw [measureReal_compl hm, probReal_univ] at hp
    apply le_trans _ hlow
    linarith
  · rw [← integral_add_compl hm hi]
    unfold g at hhigh
    rw [integral_add (integrable_const _) (hy.const_mul c), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hhigh
    have hh := h.law.stopped_second (by norm_num) (pre_cap h) ht'
    change (∫ ω, Y ω ∂P) ≤ _ at hh
    unfold rateEnvelope
    apply (add_le_add hhigh hbad).trans
    unfold c
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ c by unfold c; norm_num)]

private def countEnvelope (t : ℝ) : ℝ :=
  let a : ℝ := 1251 / 5000
  1 / 4 * t + (2 / 4500) ^ 2 / 6 * (a / 2 * t ^ 2 + a ^ 2 / 3 * t ^ 3) +
    1 / 10 ^ 33 * t

private theorem count_deriv (t : ℝ) : HasDerivAt countEnvelope (rateEnvelope t) t := by
  let a : ℝ := 1251 / 5000
  have d := hasDerivAt_id' t
  have h := (((d.fun_pow 2).const_mul (a / 2)).fun_add
    ((d.fun_pow 3).const_mul (a ^ 2 / 3))).const_mul ((2 / 4500) ^ 2 / 6)
  refine (((d.const_mul (1 / 4)).fun_add h).fun_add (d.const_mul (1 / 10 ^ 33))).congr_deriv ?_
  unfold rateEnvelope a
  norm_num
  ring

/-- Allowing every recoil to shift the next rate changes the expected
number of photons from 12.5 by less than one ten-thousandth of a photon.
The estimate includes paths which leave the controlled interval. -/
theorem CoolingRun.mean_sharp (h : CoolingRun P N u) :
    Integrable (fun ω => (N 50 ω : ℝ)) P ∧
    |(∫ ω, (N 50 ω : ℝ) ∂P) - 25 / 2| < 1 / 10000 := by
  obtain ⟨hl, hh⟩ := h.law.mean_envelope (B := countEnvelope) (by norm_num)
    (fun _ hs => (expected_rate h hs).1)
    (fun s _ => (count_deriv s).continuousAt.continuousWithinAt) (by simp [countEnvelope])
    (fun s hs => ⟨_, count_deriv s, (expected_rate h hs).2⟩)
  norm_num [countEnvelope] at hl hh
  exact ⟨Integrable.of_integral_ne_zero (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- With the rate updated after each kick, the expectation differs
from the frozen prediction of 12.5 photons by less than 0.01. -/
theorem CoolingRun.mean (h : CoolingRun P N u) :
    Integrable (fun ω => (N 50 ω : ℝ)) P ∧
    |(∫ ω, (N 50 ω : ℝ) ∂P) - 25 / 2| < 1 / 100 :=
  ⟨h.mean_sharp.1, h.mean_sharp.2.trans (by norm_num)⟩

end
end PhyslibColdAtoms.Doppler.Recoil
