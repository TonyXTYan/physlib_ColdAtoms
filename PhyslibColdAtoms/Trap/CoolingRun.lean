/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.JumpClock
import PhyslibColdAtoms.Trap.CoolingWindow

/-!
# How well does the rate at rest predict a run of cooling cycles?

## Overview

At maximum linear damping the total rate at rest is a quarter of a
photon per lifetime. During 50 lifetimes the estimate at rest is 12.5
photons. Re-evaluating the six-beam rate after every cycle changes the
expected count by less than 0.01 for sufficiently small kicks.

Up to and including the 75th kick the shift stays within 1/30 of a
linewidth. The rate is at most 0.2502 in this interval. Stop the clock
after 76 events to bound the probability of ever leaving the interval.
On the exceptional paths use a separate cap valid at every velocity.

## Key results

* `CoolingRun.count_bound` bounds the probability of reaching 76 cycles.
* `CoolingRun.exit` bounds the probability of an excursion at any time.
* `CoolingRun.mean` bounds the bias of using the scattering rate at rest.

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

/-- Rate envelope before the threshold, regardless of the directions of
the preceding kicks. -/
theorem CoolingRun.local_rate (h : CoolingRun P N u) (ht : t ∈ Icc 0 50)
    {ω : Ω} (hn : N t ω < 76) :
    1 / 4 ≤ cycleRate N u t ω ∧ cycleRate N u t ω ≤ (1 + 1 / 1350) / 4 := by
  have hu : |u (N t ω) ω| ≤ 1 / 30 := by
    have h' := partial_shift (v := fun i => u i ω) (h.step ω)
      (h.law.increasing ω ht (show (50 : ℝ) ∈ Icc 0 50 by norm_num) ht.2)
    rw [h.rest, abs_zero] at h'
    have hn' : (N t ω : ℝ) ≤ 75 := by exact_mod_cast Nat.le_of_lt_succ hn
    linarith
  have hx := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hx
  obtain ⟨_, hlow⟩ := rate_correction (show (u (N t ω) ω) ^ 2 ≤ 1 / 24 by linarith)
  have hhigh := (abs_le.mp (cooling_window hu).1).2
  unfold cycleRate
  constructor
  · linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (u (N t ω) ω)),
      sq_nonneg (u (N t ω) ω)]
  · linarith

variable [IsProbabilityMeasure P]

set_option maxRecDepth 4096 in
/-- Fewer than one in 10³³ runs reach 76 completed cycles. Below that
threshold the motion itself preserves the tighter rate cap. -/
theorem CoolingRun.count_bound (h : CoolingRun P N u) :
    countTail P N 76 50 < 1 / 10 ^ 33 := by
  refine lt_of_le_of_lt (h.law.before (by norm_num : (0 : ℝ) ≤ 1251 / 5000)
    ?_ ⟨by norm_num, le_rfl⟩) small_tail
  intro s hs ω hn
  exact (h.local_rate (Ioo_subset_Icc_self hs) hn).2.trans (by norm_num)

/-- Excursions beyond 1/30 of a linewidth require at least 76 cycles. -/
theorem CoolingRun.exit (h : CoolingRun P N u) :
    P.real (exitSet (N 50) u (1 / 30)) < 1 / 10 ^ 33 := by
  have hs := exit_subset (m := 75) (U := 0) (by simp [h.rest]) h.step
    (by norm_num) (by norm_num : (0 : ℝ) + (75 : ℕ) * (2 / 4500 : ℝ) ≤ 1 / 30)
  exact lt_of_le_of_lt (measureReal_mono hs) h.count_bound

private theorem expected_rate (h : CoolingRun P N u) (ht : t ∈ Ioo 0 50) :
    (1 - 1 / 10 ^ 33) / 4 ≤ ∫ ω in {ω | N t ω < 76}, cycleRate N u t ω ∂P ∧
      (∫ ω, cycleRate N u t ω ∂P) ≤ (1 + 1 / 1350) / 4 + 1 / 10 ^ 33 := by
  let S := {ω | N t ω < 76}
  have ht' := Ioo_subset_Icc_self ht
  have hm : MeasurableSet S := measurableSet_lt (h.law.measurable _ ht') measurable_const
  have hp : P.real Sᶜ ≤ 1 / 10 ^ 33 := by
    refine le_trans (measureReal_mono ?_) h.count_bound.le
    intro ω hω
    exact (le_of_not_gt hω).trans (h.law.increasing ω ht' ⟨by norm_num, le_rfl⟩ ht'.2)
  have hi := h.law.integrable _ ht
  have hlow := setIntegral_mono_on (integrable_const (1 / 4 : ℝ)).integrableOn
    hi.integrableOn hm (fun _ hω => (h.local_rate ht' hω).1)
  have hhigh := setIntegral_mono_on hi.integrableOn
    (integrable_const ((1 + 1 / 1350) / 4 : ℝ)).integrableOn hm
    (fun _ hω => (h.local_rate ht' hω).2)
  have hbad := setIntegral_mono_on hi.integrableOn
    (integrable_const (1 : ℝ)).integrableOn hm.compl (fun ω _ => by
      unfold cycleRate
      exact (moving_cap (by norm_num) (by norm_num) _ _).2.trans (by norm_num))
  rw [setIntegral_const, smul_eq_mul] at hlow hhigh hbad
  constructor
  · rw [measureReal_compl hm, probReal_univ] at hp
    apply le_trans _ hlow
    linarith
  · rw [← integral_add_compl hm hi]
    linarith [show P.real S ≤ 1 from measureReal_le_one]

/-- With the rate updated after each kick, the expectation differs
from the frozen prediction of 12.5 photons by less than 0.01. -/
theorem CoolingRun.mean (h : CoolingRun P N u) :
    Integrable (fun ω => (N 50 ω : ℝ)) P ∧
    |(∫ ω, (N 50 ω : ℝ) ∂P) - 25 / 2| < 1 / 100 := by
  obtain ⟨hl, hh⟩ := h.law.mean_bounds (by norm_num)
    (fun _ hs => (expected_rate h hs).1) (fun _ hs => (expected_rate h hs).2)
  exact ⟨Integrable.of_integral_ne_zero (by linarith), abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end
end PhyslibColdAtoms.Doppler.Recoil
