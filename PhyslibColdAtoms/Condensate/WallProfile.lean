/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PhyslibColdAtoms.Condensate.Bogoliubov

/-!
# A condensate at a hard wall

## Overview

At a hard wall the wave of a condensate must vanish, and it comes back to its bulk value `√n` over the
healing length `ξ = ħ/√(m g n)`:

  `φ(z) = √n tanh(z/ξ)`.

This solves the Gross-Pitaevskii equation with the chemical potential `g n` of the uniform gas. The wall
pushes the atoms of a layer of thickness `ξ` away.

## Key results

* `wallWave_solves` : the equation `-(ħ²/2m)φ'' + gφ³ = gnφ`, with `φ(0) = 0`.
* `integral_missing` : `∫₀^∞ (n - φ²) dz = n ξ`.

## References

* C. J. Pethick, H. Smith, *Bose-Einstein Condensation in Dilute Gases*, section on the healing length.
-/

namespace PhyslibColdAtoms.WallProfile

open Constants Real MeasureTheory Set Filter Topology

/-- Healing length `ħ/√(m g n)`, in which the wave recovers as a hyperbolic tangent. -/
noncomputable def healing (m g n : ℝ) : ℝ := ℏ / √(m * g * n)

/-- The wave of a condensate with a hard wall at `z = 0`. -/
noncomputable def wallWave (m g n z : ℝ) : ℝ := √n * (sinh (z / healing m g n) / cosh (z / healing m g n))

variable {m g n : ℝ}

theorem healing_pos (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) : 0 < healing m g n :=
  div_pos ℏ_pos (sqrt_pos.2 (by positivity))

theorem healing_sq (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) :
    healing m g n ^ 2 = ℏ ^ 2 / (m * g * n) := by
  rw [healing, div_pow, sq_sqrt (by positivity)]

theorem wallWave_zero : wallWave m g n 0 = 0 := by simp [wallWave]

theorem hasDerivAt_ratio (l z : ℝ) :
    HasDerivAt (fun z => sinh (z / l) / cosh (z / l)) (1 / l / cosh (z / l) ^ 2) z := by
  have h1 := ((hasDerivAt_id z).div_const l)
  have hc := (cosh_pos (z / l)).ne'
  refine (h1.sinh.div h1.cosh hc).congr_deriv ?_
  simp only [id]
  rw [show cosh (z / l) * (1 / l) * cosh (z / l) - sinh (z / l) * (sinh (z / l) * (1 / l)) =
    (cosh (z / l) ^ 2 - sinh (z / l) ^ 2) * (1 / l) by ring, cosh_sq_sub_sinh_sq, one_mul]

theorem hasDerivAt_slope (l z : ℝ) :
    HasDerivAt (fun z => 1 / l / cosh (z / l) ^ 2)
      (-(2 / l ^ 2) * (sinh (z / l) / cosh (z / l)) / cosh (z / l) ^ 2) z := by
  have h1 := ((hasDerivAt_id z).div_const l)
  have hc := (cosh_pos (z / l)).ne'
  have h2 := (((h1.cosh).fun_pow 2).fun_inv (pow_ne_zero 2 hc)).const_mul (1 / l)
  simp only [id] at h2
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · push_cast
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · field_simp
  · simp only [div_eq_mul_inv]

/-- **The wave at a wall solves the Gross-Pitaevskii equation** with the chemical potential of the
uniform gas. -/
theorem wallWave_solves (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) (z : ℝ) :
    -(ℏ ^ 2 / (2 * m)) * deriv (deriv (wallWave m g n)) z + g * wallWave m g n z ^ 3 =
      g * n * wallWave m g n z := by
  have hξ := healing_pos hm hg hn
  have h1 : deriv (wallWave m g n) = fun z =>
      √n * (1 / healing m g n / cosh (z / healing m g n) ^ 2) :=
    funext fun z => ((hasDerivAt_ratio (healing m g n) z).const_mul (√n)).deriv
  rw [h1, ((hasDerivAt_slope (healing m g n) z).const_mul (√n)).deriv]
  have h2 : ℏ ^ 2 / (2 * m) = g * n / 2 * healing m g n ^ 2 := by
    rw [healing_sq hm hg hn]
    field_simp
  have hc := (cosh_pos (z / healing m g n)).ne'
  have h3 := cosh_sq (z / healing m g n)
  have h4 : √n ^ 2 = n := sq_sqrt hn.le
  rw [h2, wallWave]
  set S := sinh (z / healing m g n)
  set C := cosh (z / healing m g n)
  have h5 : (√n * (S / C)) ^ 3 = n * √n * (S / C) ^ 3 := by rw [mul_pow, pow_succ, h4]
  rw [h5]
  have h6 : S / C / C ^ 2 = S / C - (S / C) ^ 3 := by
    field_simp
    linear_combination -h3
  rw [show -(g * n / 2 * healing m g n ^ 2) * (√n * (-(2 / healing m g n ^ 2) * (S / C) / C ^ 2)) =
      g * n * √n * (S / C / C ^ 2) * (healing m g n ^ 2 / healing m g n ^ 2) by ring,
    div_self (pow_ne_zero 2 hξ.ne'), mul_one, h6]
  ring

/-- **The wall pushes away the atoms of a layer of one healing length.** -/
theorem integral_missing (hm : 0 < m) (hg : 0 < g) (hn : 0 < n) :
    ∫ z in Ioi (0 : ℝ), (n - wallWave m g n z ^ 2) = n * healing m g n := by
  have hξ := healing_pos hm hg hn
  set l := healing m g n with hl
  have h1 : ∀ z, n - wallWave m g n z ^ 2 = n * l * (1 / l / cosh (z / l) ^ 2) := fun z => by
    have hc := (cosh_pos (z / l)).ne'
    have h3 := cosh_sq (z / l)
    rw [wallWave, ← hl, mul_pow, sq_sqrt hn.le]
    field_simp
    linear_combination h3
  have h2 : Tendsto (fun z => sinh (z / l) / cosh (z / l)) atTop (𝓝 1) := by
    have a1 : Tendsto (fun z : ℝ => exp (-(2 * (z / l)))) atTop (𝓝 0) := by
      refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact (tendsto_id.atTop_div_const hξ).const_mul_atTop two_pos
    have a2 : Tendsto (fun z : ℝ => (1 - exp (-(2 * (z / l)))) / (1 + exp (-(2 * (z / l)))))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (a1.const_sub 1).div (a1.const_add 1) (by norm_num)
    rw [sub_zero, add_zero, div_one] at a2
    refine a2.congr fun z => ?_
    rw [sinh_eq, cosh_eq, show -(2 * (z / l)) = -(z / l) - z / l by ring, exp_sub, exp_neg]
    have := exp_pos (z / l)
    field_simp
  simp only [h1]
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun z => sinh (z / l) / cosh (z / l)) (fun z _ => hasDerivAt_ratio l z)
    (fun z _ => by positivity) h2]
  simp

end PhyslibColdAtoms.WallProfile
