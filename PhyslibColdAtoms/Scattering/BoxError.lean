/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferError
import PhyslibColdAtoms.Scattering.TransferKernel

/-!
# The leading collision rate in a finite periodic cube

## Overview

The continuum coefficient at unit volume integrates over all outgoing wave
vectors. The periodic cube samples that integral at spacing h = 2π/L and
omits the incident channel. Its error has three contributions. Inside radius R
use the variation of the probability over one cell. Restore the missing cell
at zero transfer separately. Outside the ball use the inverse fourth power
bound on both the lattice and the continuum.

A second error comes from using only a finite set of transfers. Both errors
include the conversion from a transfer integral to a rate coefficient,
division by (2π)³t.

## Key results

* `cutoffError` bounds the effect of omitting transfers beyond Q.
* `latticeError` gives the contributions inside and outside radius R.
* `boxRate_error_le` compares the full lattice rate with the continuum rate.
* `spatialError_refine` quantifies the effect of increasing both radii and
  reducing the spacing at fixed time.

## Hypotheses

The reduced mass, box side and observation time are positive. The contact
coupling is real. Both radii are at least twice the spacing. The cut-off Q
and the inner edge R − h of the exterior estimate must each be at least
four times the incident wave number. These are leading probabilities.
-/

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open BoxSum Constants Real

noncomputable section

variable {μ L t h Q R : ℝ} {K : Space3}

/-- Upper bound on the rate coefficient lost by truncating the transfer
lattice, using the inverse fourth power estimate beyond Q. -/
def cutoffError (μ g t Q : ℝ) : ℝ :=
  1 / (2 * π) ^ 3 * (81 * π * tailConstant μ g / (2 * Q)) / t

/-- Error bound for replacing the full transfer lattice by the continuum.
The three terms come from variation within cells, the omitted incident
channel and the exterior of the ball. -/
def latticeError (μ : ℝ) (K : Space3) (g t h R : ℝ) : ℝ :=
  1 / (2 * π) ^ 3 * (4 * π / 3 * R ^ 3 * (kernelSlope μ K g t (R + h) * h) +
    h ^ 3 * (g ^ 2 * (t / ℏ) ^ 2) + 68 * π * tailConstant μ g / R) / t

/-- **Removing the cut-off at fixed spacing and time.** The left side compares
two leading rate coefficients. Each nonzero transfer through Q must be present
in the finite sum. The bound is independent of which higher modes are kept. -/
theorem transfer_cutoff_le (hμ : 0 < μ) (g : ℝ) (ht : 0 < t) (hh : 0 < h)
    (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) {S : Finset (Fin 3 → ℤ)} (hS : Covers h Q S) :
    let u := transfer (probability μ K g t) h
    |1 / (2 * π) ^ 3 * (h ^ 3 * ∑ n ∈ S, u n) / t -
      1 / (2 * π) ^ 3 * (h ^ 3 * ∑' n, u n) / t| ≤ cutoffError μ g t Q := by
  intro u
  have hq : 0 < Q := by linarith
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos ht,
    abs_of_pos (show 0 < 1 / (2 * π) ^ 3 by positivity), cutoffError]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cutoff_error_le hh hQ (tailConstant_nonneg μ g) hS (summable_probabilities hμ K g t hh)
      fun _ hx => probability_tail_le hμ g t (hK.trans hx) (hq.trans_le hx))
    (by positivity)) ht.le

/-- **Finite box at fixed time.** After multiplication by the volume, the
leading rate summed over all nonzero transfers differs from its continuum
integral by at most the stated lattice error. The radius R is free. -/
theorem boxRate_error_le (hμ : 0 < μ) (g : ℝ) (hL : 0 < L) (ht : 0 < t)
    (hR : 2 * (2 * π / L) ≤ R) (hK : 4 * ‖K‖ ≤ R - 2 * π / L) :
    |L ^ 3 * boxRate μ K g L t - rate μ 1 (kinetic μ ‖K‖) (fun _ => g) t| ≤
      latticeError μ K g t (2 * π / L) R := by
  have hh := div_pos two_pi_pos hL
  have hr : 0 < R + 2 * π / L := by linarith
  have hb := lattice_error_le hh hR (tailConstant_nonneg μ g)
    (kernelSlope_nonneg hμ K g ht hr) (integrable_probability_transfer hμ K g t)
    (summable_probabilities hμ K g t hh)
    (fun _ hx => probability_tail_le hμ g t (hK.trans hx) (by linarith))
    (probability_lipschitz hμ K g ht hr)
  rw [probability_zero_norm] at hb
  rw [boxRate_eq μ K g t hL, rate, ← integral_probability μ K g t, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_pos ht, abs_of_pos (show 0 < 1 / (2 * π) ^ 3 by positivity),
    latticeError]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) ht.le

/-- At fixed time, multiplying both radii by r and reducing the lattice spacing
by r⁵ reduces the combined spatial error bound by at least a factor of r. -/
theorem spatialError_refine {r : ℝ} (hμ : 0 < μ) (K : Space3) (g : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hR : 0 < R) (Q : ℝ) (hr : 1 ≤ r) :
    cutoffError μ g t (r * Q) + latticeError μ K g t (h / r ^ 5) (r * R) ≤
      (cutoffError μ g t Q + latticeError μ K g t h R) / r := by
  have hr' := zero_lt_one.trans_le hr
  have hs : kernelSlope μ K g t (r * R + h / r ^ 5) ≤ r * kernelSlope μ K g t (R + h) := by
    have := ℏ_pos
    have h' : h / r ^ 5 ≤ r * h :=
      (div_le_self hh.le (one_le_pow₀ hr)).trans (le_mul_of_one_le_left hh.le hr)
    unfold kernelSlope
    rw [← mul_div_assoc, mul_left_comm r]
    gcongr
    linarith only [h', le_mul_of_one_le_left (norm_nonneg K) hr]
  have hc : (h / r ^ 5) ^ 3 ≤ h ^ 3 / r := by
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) hr' (le_self_pow₀ hr (by norm_num))
  unfold cutoffError latticeError
  grw [hs, hc]
  apply le_of_eq
  field_simp

end
end PhyslibColdAtoms.Scattering.RelativeStates
