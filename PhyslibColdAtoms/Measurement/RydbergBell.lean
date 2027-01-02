/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.RydbergPulse
import PhyslibQuantumMechanics.Nonlocality.AtomicBell
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Equatorial analysis of a Rydberg pair

## Overview

Each station applies a resonant π/2 pulse to its logical levels.
An independent shared fair coin interchanges the two local port labels
at both stations before loss is applied. It removes the single-particle
bias from residual double excitation and leaves every product unchanged.

## Key results

* `prob_eq` derives all four joint probabilities from the coherent state.
* `equatorial_max` finds the largest absolute score attainable by changing
  only the phases. `gap` compares this with arbitrary unit Bloch axes.
* `restricted` exhibits an entangled state whose equatorial experiment
  admits a local model even though other axes yield a violation.
* `ideal_eq` recovers the full ideal circuit table at a finite detuning.

## Hypotheses

The shared coin is chosen independently of the state and settings.
The resonant analysers are ideal. The logical outputs here are the
inputs to local readout with possible loss.
-/

namespace PhyslibColdAtoms.Rydberg

open PhyslibQuantumMechanics Bragg Real
open scoped InnerProductSpace

noncomputable section

/-- Direct Born rule on the prepared atom pair. -/
def raw (B α β : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (splitter α) (splitter β) (pair B).amp

private theorem raw_rate (B α β : ℝ) :
    raw B α β = Bell.pairRate (splitter α) (splitter β) (prepared B) := by
  funext i j
  exact (Bell.pairRate_complex _ _ (pair B).amp i j).symm

theorem raw_total (B α β : ℝ) : (∑ i, ∑ j, raw B α β i j) = 1 := by
  rw [raw_rate, Bell.sum_pairRate_splitter, normalised]

/-- The 10 amplitude affects the normalisation. The absent 01
component prevents a second, phase-difference fringe. -/
theorem raw_corr (B α β : ℝ) :
    Bell.corr (raw B α β) = visibility B * -cos (α + β) := by
  have h := Bell.pairCorr_splitter (prepared B) α β
  rw [Bell.pairCorr, ← raw_rate, raw_total, div_one, normalised] at h
  obtain ⟨h₀, h₁, _, h₃⟩ := prepared_cells B
  rw [h, h₀, h₁, h₃, inner_zero_left, RCLike.inner_apply, Complex.conj_ofReal,
    mul_right_comm _ (visibility B : ℂ), ← Complex.ofReal_mul, Bell.half_sq]
  simp only [mul_zero, Complex.zero_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ph_re, cos_neg]
  ring

/-- Both ports are reversed with probability one half. -/
def prob (B α β : ℝ) (i j : Fin 2) : ℝ :=
  (raw B α β i j + raw B α β (1 - i) (1 - j)) / 2

theorem prob_eq (B α β : ℝ) :
    prob B α β = AtomicBell.fair (visibility B * -cos (α + β)) := by
  have ht := raw_total B α β
  simp only [Fin.sum_univ_two] at ht
  rw [← raw_corr]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [prob, AtomicBell.fair, Bell.corr] <;> linarith

/-- Equatorial product expectation of the logical outputs. -/
def fringe (B α β : ℝ) : ℝ := Bell.corr (prob B α β)

theorem fringe_eq (B α β : ℝ) : fringe B α β = visibility B * -cos (α + β) := by
  norm_num [fringe, prob_eq, AtomicBell.fair, Bell.corr]
  ring

private theorem score_fringe (B a b c d : ℝ) :
    Bell.bellS (fringe B) a b c d =
      visibility B * Bell.bellS (fun x y => -cos (x + y - 0)) a b c d := by
  simp only [Bell.bellS, fringe_eq, sub_zero]
  ring

/-- The phase settings 0, π/2 and 3π/4, 5π/4 attain the optimum
within this measurement family. -/
theorem equatorial_max (B : ℝ) :
    IsGreatest {s : ℝ | ∃ a b c d, s = |Bell.bellS (fringe B) a b c d|}
      (2 * √2 * visibility B) := by
  have h := (visibility_mem B).1
  constructor
  · refine ⟨0, 0 + π / 2, 3 * π / 4, 5 * π / 4, ?_⟩
    rw [score_fringe, Bell.bellS_cos_max, abs_of_nonneg (by positivity), mul_comm]
  · rintro s ⟨a,b,c,d,hs⟩
    rw [hs, score_fringe, abs_mul, abs_of_nonneg h, mul_comm (visibility B)]
    exact mul_le_mul_of_nonneg_right (Bell.abs_bellS_cos_le 0 a b c d) h

/-- The unrestricted and phase-only maxima differ in square by four
times the conditional excitation error. -/
theorem gap (B : ℝ) :
    (2 * √(2 - leak B)) ^ 2 - (2 * √2 * visibility B) ^ 2 = 4 * leak B := by
  have h := visibility_sq B
  rw [mul_pow, sq_sqrt (by nlinarith [sq_nonneg (visibility B)]), mul_pow, mul_pow,
    sq_sqrt (by norm_num), h]
  ring

/-- Positive CHSH orientation, using the same phases as the momentum pair. -/
def target (B : ℝ) (x y : Bool) : ℝ :=
  visibility B * (if x && y then -(√2 / 2) else √2 / 2)

theorem target_eq (B : ℝ) (x y : Bool) :
    prob B (if x then π / 2 else 0) (if y then 5 * π / 4 else 3 * π / 4) =
      AtomicBell.fair (target B x y) := by
  have h := Fine.corr_isotropic (√2 / 2) x y
  simp only [Fine.corr, Fine.isotropic_bragg 0, zero_add, Bool.false_eq_true, ↓reduceIte] at h
  rw [prob_eq, target, ← h]
  congr 2
  simpa only [sub_zero, Bell.corr] using
    (Bell.corr_splitter (if x then π / 2 else 0)
      (if y then 5 * π / 4 else 3 * π / 4) 0).symm

/-- Output law before detector loss, for arbitrary interaction B. -/
def ports (B : ℝ) : Fine.Table := fun x y a b =>
  prob B (if x then π / 2 else 0) (if y then 5 * π / 4 else 3 * π / 4)
    (if a then 1 else 0) (if b then 1 else 0)

theorem ports_eq (B : ℝ) : ports B = Fine.isotropic (visibility B * (√2 / 2)) := by
  funext x y a b
  rw [ports, target_eq]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [AtomicBell.fair, target, Fine.isotropic, CHSH.win] <;> ring

/-- On the recorded phases, with no detector loss, the complete table
admits a local model exactly when the conditional error reaches a half. -/
theorem phase_local_iff (B : ℝ) : ports B ∈ Fine.localPolytope ↔ 1 / 2 ≤ leak B := by
  have hv := (visibility_mem B).1
  have h : (visibility B * (√2 / 2)) ^ 2 = (1 - leak B) / 2 := by
    rw [mul_pow, visibility_sq, sq (√2 / 2), Bell.half_sq]
    ring
  rw [ports_eq, Fine.isotropic_local_iff, abs_of_nonneg (by positivity)]
  constructor
  · intro hu
    have := pow_le_pow_left₀ (by positivity) hu 2
    linarith
  · intro hu
    nlinarith [sq_nonneg (visibility B * (√2 / 2) - 1 / 2)]

/-- At B = 3/4 a phase scan cannot violate CHSH, even without loss.
A different choice of projective axes on the coherent state can. -/
theorem restricted :
    ports (3 / 4) ∈ Fine.localPolytope ∧
    (∀ a b c d, |Bell.bellS (fringe (3 / 4)) a b c d| ≤ 2) ∧
    ∃ s ∈ TwoQubit.scores (TwoQubit.tensor (pair (3 / 4)).state), 2 < s := by
  have he : leak (3 / 4) = (8 + 4 * √2) / 25 := by
    rw [leak_eq, show (1 : ℝ) + (3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num,
      sqrt_sq (by norm_num), sin_sq_eq_half_sub,
      show 2 * (5 / 4 * π / 2) = π / 4 + π by ring, cos_add_pi, cos_pi_div_four]
    ring
  have hl : 7 / 5 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : √2 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨(phase_local_iff _).mpr (by linarith), ?_, _, (maximum _).1, ?_⟩
  · intro a b c d
    apply le_trans ((equatorial_max (3 / 4)).2 ⟨a,b,c,d,rfl⟩)
    have hs : (2 * √2 * visibility (3 / 4)) ^ 2 ≤ 4 := by
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num), visibility_sq]
      linarith
    nlinarith [sq_nonneg (2 * √2 * visibility (3 / 4) - 2)]
  · have hh : 1 < √(2 - leak (3 / 4)) := (lt_sqrt (by norm_num)).mpr (by linarith)
    linarith

/-- Exact revival of the shifted arm with no detector loss. -/
def ideal : Fine.Table := ports (√3)

theorem ideal_eq : ideal = Circuit.ideal := by
  rw [ideal, ports_eq, revival, one_mul, Circuit.ideal_eq]

end
end PhyslibColdAtoms.Rydberg
