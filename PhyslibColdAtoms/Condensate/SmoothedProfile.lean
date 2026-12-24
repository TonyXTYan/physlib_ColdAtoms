/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A smooth stand-in for the square root at its edge

## Overview

The Thomas-Fermi wave is `√s` with `s = 1 - ρ²` inside the cloud and `0` outside. Its slope at the
edge `s = 0` is infinite, and so is its kinetic energy. `cap ε` replaces `√s` by `s²/(s + ε)^{3/2}`,
which has a continuous slope everywhere.

## Key results

* `contDiff_cap` : `cap ε` has a continuous derivative `capSlope ε`.
* `cap_sq_le`, `le_cap_sq` : `s - 3ε ≤ (cap ε s)² ≤ s` for `s ≥ 0`.
* `capSlope_sq_le` : `(capSlope ε s)² ≤ 4/(s + ε)` for `s ≥ 0`.
-/

namespace PhyslibColdAtoms.ThomasFermi

open Filter Topology

/-- `s²/(s + ε)^{3/2}` for `s > 0`, and `0` for `s ≤ 0`. -/
noncomputable def cap (ε s : ℝ) : ℝ := √(max 0 s + ε) * (max 0 s / (max 0 s + ε)) ^ 2

/-- The derivative of `cap ε`. -/
noncomputable def capSlope (ε s : ℝ) : ℝ :=
  max 0 s * (max 0 s / 2 + 2 * ε) / ((max 0 s + ε) ^ 2 * √(max 0 s + ε))

variable {ε : ℝ}

theorem cap_of_nonpos {s : ℝ} (hs : s ≤ 0) : cap ε s = 0 := by simp [cap, max_eq_left hs]

theorem capSlope_of_nonpos {s : ℝ} (hs : s ≤ 0) : capSlope ε s = 0 := by
  simp [capSlope, max_eq_left hs]

private theorem slope_identity {r s ε : ℝ} (hr : 0 < r) (h : s + ε = r ^ 2) :
    1 / (2 * r) * (s / (s + ε)) ^ 2 +
      r * (2 * (s / (s + ε)) * ((1 * (s + ε) - s * 1) / (s + ε) ^ 2)) =
      s * (s / 2 + 2 * ε) / ((s + ε) ^ 2 * r) := by
  obtain rfl : ε = r ^ 2 - s := by linarith
  rw [add_sub_cancel]
  field_simp

theorem hasDerivAt_cap (hε : 0 < ε) (s : ℝ) : HasDerivAt (cap ε) (capSlope ε s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [capSlope_of_nonpos hs.le]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact cap_of_nonpos (Set.mem_Iio.1 ht).le
  · rw [capSlope_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    let G : ℝ → ℝ := fun t => √(max 0 t + ε) * (max 0 t / (max 0 t + ε) ^ 2)
    have hG : Continuous G := by
      have h1 : Continuous fun t : ℝ => max 0 t / (max 0 t + ε) ^ 2 := by
        refine Continuous.div₀ (by fun_prop) (by fun_prop) fun t => ?_
        have := le_max_left 0 t
        positivity
      have h2 : Continuous fun t : ℝ => √(max 0 t + ε) := by fun_prop
      exact h2.mul h1
    have hG0 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
      have h := (hG.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [G] using h
    refine squeeze_zero_norm' ?_ hG0
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hu := le_max_left 0 t
    have e : cap ε t = max 0 t * G t := by
      simp only [cap, G]
      field_simp
    have h1 : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
    have h2 : 0 ≤ G t := by positivity
    rw [zero_add, cap_of_nonpos le_rfl, sub_zero, e, smul_eq_mul, norm_mul, norm_mul, norm_inv,
      Real.norm_eq_abs, Real.norm_of_nonneg hu, Real.norm_of_nonneg h2, ← mul_assoc]
    refine mul_le_of_le_one_left h2 ?_
    rw [inv_mul_le_iff₀ (abs_pos.2 ht'), mul_one]
    exact h1
  · have h0 : 0 < s + ε := by linarith
    have hr : 0 < √(s + ε) := Real.sqrt_pos.2 h0
    have h1 : HasDerivAt (fun t => √(t + ε)) (1 / (2 * √(s + ε))) s :=
      ((hasDerivAt_id s).add_const ε).sqrt h0.ne'
    have h2 : HasDerivAt (fun t => (t / (t + ε)) ^ 2)
        (2 * (s / (s + ε)) * ((1 * (s + ε) - s * 1) / (s + ε) ^ 2)) s := by
      have h := ((hasDerivAt_id s).div ((hasDerivAt_id s).add_const ε) h0.ne').pow 2
      refine h.congr_deriv ?_
      simp
    have h3 := h1.mul h2
    have e : capSlope ε s = 1 / (2 * √(s + ε)) * (s / (s + ε)) ^ 2 +
        √(s + ε) * (2 * (s / (s + ε)) * ((1 * (s + ε) - s * 1) / (s + ε) ^ 2)) := by
      rw [slope_identity hr (Real.sq_sqrt h0.le).symm, capSlope, max_eq_right hs.le]
    rw [e]
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp only [cap, max_eq_right (Set.mem_Ioi.1 ht).le, Pi.mul_apply]

theorem continuous_capSlope (hε : 0 < ε) : Continuous (capSlope ε) := by
  unfold capSlope
  refine Continuous.div₀ (by fun_prop) (by fun_prop) fun s => ?_
  have := le_max_left 0 s
  have h : 0 < √(max 0 s + ε) := Real.sqrt_pos.2 (by linarith)
  positivity

theorem contDiff_cap (hε : 0 < ε) : ContDiff ℝ 1 (cap ε) := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_cap hε s).differentiableAt, ?_⟩
  rw [funext fun s => (hasDerivAt_cap hε s).deriv]
  exact continuous_capSlope hε

private theorem cap_sq_eq (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    cap ε s ^ 2 = s ^ 4 / (s + ε) ^ 3 := by
  have h0 : 0 < s + ε := by linarith
  rw [cap, max_eq_right hs, mul_pow, Real.sq_sqrt h0.le]
  field_simp

theorem cap_sq_le (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : cap ε s ^ 2 ≤ s := by
  have h0 : 0 < s + ε := by linarith
  rw [cap_sq_eq hε hs, div_le_iff₀ (by positivity)]
  have h : s ^ 3 ≤ (s + ε) ^ 3 := pow_le_pow_left₀ hs (by linarith) 3
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem le_cap_sq (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : s - 3 * ε ≤ cap ε s ^ 2 := by
  have h0 : 0 < s + ε := by linarith
  rw [cap_sq_eq hε hs, le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ s ^ 2 * ε ^ 2 := by positivity
  have h2 : 0 ≤ s * ε ^ 3 := by positivity
  have h3 : 0 ≤ ε ^ 4 := by positivity
  nlinarith

theorem capSlope_sq_le (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : capSlope ε s ^ 2 ≤ 4 / (s + ε) := by
  have h0 : 0 < s + ε := by linarith
  have e : capSlope ε s ^ 2 = (s * (s / 2 + 2 * ε)) ^ 2 / (s + ε) ^ 5 := by
    rw [capSlope, max_eq_right hs, div_pow, mul_pow ((s + ε) ^ 2), Real.sq_sqrt h0.le]
    ring
  rw [e, div_le_div_iff₀ (by positivity) h0]
  have h1 : s * (s / 2 + 2 * ε) ≤ 2 * (s + ε) ^ 2 := by nlinarith [mul_nonneg hs hε.le, sq_nonneg ε]
  have h2 : (s * (s / 2 + 2 * ε)) ^ 2 ≤ (2 * (s + ε) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc _ ≤ (2 * (s + ε) ^ 2) ^ 2 * (s + ε) := mul_le_mul_of_nonneg_right h2 h0.le
    _ = _ := by ring

end PhyslibColdAtoms.ThomasFermi
