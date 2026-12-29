/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A radial integral for the inverse phase gradient

## Overview

The gradient of the phase `s k + t k²` with respect to the wave number is
`s + 2 t k`. Here we integrate its inverse fourth power over
the band `[1/8, 3/8]`. At positive time the remaining integral over
`s = 1 + r` for all positive radii is finite and can be evaluated exactly.

## Key results

* `phaseWeight_anti` bounds the weight by its value at smaller distance.
* `phaseWeight_eq` gives the weight at a fixed distance.
* `integral_phaseWeight` gives the total weight integrated over the radius.
* `integral_phaseWeight_anti_time` bounds the total weight at any later time.

## Hypotheses

The slope estimate and integral evaluation use strictly positive time and
distance. The constants use the unit hard-sphere band and kinetic coefficient.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- The integral of the inverse fourth power of the phase gradient over the shell. -/
noncomputable def phaseWeight (s t : ℝ) : ℝ :=
  ∫ k in (1 / 8 : ℝ)..3 / 8, ((s + 2 * t * k)⁻¹ ^ 2) ^ 2

/-- A nonnegative weight, including at zero time. -/
theorem phaseWeight_nonneg (s t : ℝ) : 0 ≤ phaseWeight s t :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

private lemma phaseWeight_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun k => ((s + 2 * t * k)⁻¹ ^ 2) ^ 2) volume (1 / 8) (3 / 8) := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  have hc : ContinuousOn (fun k : ℝ => s + 2 * t * k) (Icc (1 / 8) (3 / 8)) := by fun_prop
  have hn : ∀ k ∈ Icc (1 / 8 : ℝ) (3 / 8), s + 2 * t * k ≠ 0 := by
    intro k hk
    have h : 0 < k := by linarith [hk.1]
    positivity
  exact ((hc.inv₀ hn).pow 2).pow 2

private lemma phaseWeight_mono {s u t v : ℝ} (hs : 0 < s) (hsu : s ≤ u)
    (ht : 0 < t) (htv : t ≤ v) : phaseWeight u v ≤ phaseWeight s t := by
  refine intervalIntegral.integral_mono_on (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)
    (phaseWeight_integrable (hs.trans_le hsu) (ht.trans_le htv)) (phaseWeight_integrable hs ht) ?_
  intro k hk
  have hk' : 0 < k := by linarith [hk.1]
  have hu := hs.trans_le hsu
  have hv := ht.trans_le htv
  have h : s + 2 * t * k ≤ u + 2 * v * k := by gcongr
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) h) 2) 2

/-- At positive time increasing the distance can only decrease the weight. -/
theorem phaseWeight_anti {s u t : ℝ} (hs : 0 < s) (hsu : s ≤ u) (ht : 0 < t) :
    phaseWeight u t ≤ phaseWeight s t :=
  phaseWeight_mono hs hsu ht le_rfl

/-- At positive distance the weight cannot increase with time. -/
theorem phaseWeight_anti_time {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (htu : t ≤ u) :
    phaseWeight s u ≤ phaseWeight s t :=
  phaseWeight_mono hs le_rfl ht htu

/-- Integrating first in wave number gives a difference of inverse cubes. -/
theorem phaseWeight_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    phaseWeight s t = 1 / (6 * t) * (1 / (s + t / 4) ^ 3 - 1 / (s + 3 * t / 4) ^ 3) := by
  let F := fun k : ℝ => -(1 / (6 * t)) * (1 / (s + 2 * t * k) ^ 3)
  have hd : ∀ k ∈ [[(1 / 8 : ℝ), 3 / 8]], HasDerivAt F (((s + 2 * t * k)⁻¹ ^ 2) ^ 2) k := by
    intro k hk
    rw [uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)] at hk
    have hk' : 0 < k := by linarith [hk.1]
    have hn : (s + 2 * t * k) ^ 3 ≠ 0 := by positivity
    have d := (((hasDerivAt_id' k).const_mul (2*t)).const_add s).fun_pow 3
    refine (((hasDerivAt_const k (1 : ℝ)).div d hn).const_mul (-(1 / (6*t)))).congr_deriv ?_
    norm_num
    field_simp
    ring
  rw [phaseWeight, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (phaseWeight_integrable hs ht)]
  unfold F
  ring

/-- The total weight on the radial half-line, including integrability. -/
theorem integral_phaseWeight {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => phaseWeight (1 + r) t) (Ioi 0) ∧
      (∫ r in Ioi 0, phaseWeight (1 + r) t) =
        1 / (12 * t) * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2) := by
  let G (a r : ℝ) := 1 / (1 + r + a) ^ 2
  let F (r : ℝ) := -(1 / (12 * t)) * (G (t / 4) r - G (3 * t / 4) r)
  have d (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (G a) (-2 * (1 / (1 + r + a) ^ 3)) r := by
    have hd := (((hasDerivAt_id' r).const_add 1).add_const a).fun_pow 2
    have hn : (1 + r + a) ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const r (1 : ℝ)).div hd hn).congr_deriv ?_
    norm_num
    field_simp
  have hd : ∀ r ∈ Ici 0, HasDerivAt F (phaseWeight (1 + r) t) r := by
    intro r hr
    change 0 ≤ r at hr
    rw [phaseWeight_eq (by positivity) ht]
    refine (((d (t / 4) (by positivity) r hr).sub
      (d (3 * t / 4) (by positivity) r hr)).const_mul (-(1 / (12 * t)))).congr_deriv ?_
    ring
  have hg (a : ℝ) : Tendsto (G a) atTop (𝓝 0) := by
    have h₁ := tendsto_atTop_add_const_right atTop a (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ((tendsto_pow_atTop two_ne_zero).comp h₁)
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using
      (((hg (t / 4)).sub (hg (3 * t / 4))).const_mul (-(1 / (12 * t))))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => phaseWeight_nonneg _ _) hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => phaseWeight_nonneg _ _) hl]
  simp [F, G]

/-- The same total weight bounds every later time. -/
theorem integral_phaseWeight_anti_time {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    (∫ r in Ioi 0, phaseWeight (1 + r) u) ≤ ∫ r in Ioi 0, phaseWeight (1 + r) t := by
  refine setIntegral_mono_on (integral_phaseWeight (ht.trans_le htu)).1
    (integral_phaseWeight ht).1 measurableSet_Ioi ?_
  intro r hr
  exact phaseWeight_anti_time (add_pos zero_lt_one hr) ht htu

end PhyslibColdAtoms.Scattering
