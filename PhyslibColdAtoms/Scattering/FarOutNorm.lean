/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CutPacket

/-!
# The size of the radial weight in the settling estimate

## Overview

The source and the part of the free packet cut off near the core are both bounded by
multiples of `farOut`, the weight `(1 + r)⁻⁴`. In three dimensions its squared norm
is `4π` times the integral of `r² / (1 + r)⁸` from zero to infinity.

## Key results

* `norm_farOut_sq` evaluates the squared norm as `4π/105`.
* `norm_farOut_le_seven_twentieths_of_measure` bounds the norm by `7/20` on any part of space,
  in particular outside a hard core.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

private lemma integral_farOut_radial :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + r) ^ 4)⁻¹ ^ 2) = 1 / 105 := by
  let u := fun r : ℝ => (1 + r)⁻¹
  let F := fun r => u r ^ 6 / 3 - u r ^ 5 / 5 - u r ^ 7 / 7
  have hd (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
      HasDerivAt F (r ^ 2 * ((1 + r) ^ 4)⁻¹ ^ 2) r := by
    have h0 : 0 < 1 + r := by linarith [mem_Ici.mp hr]
    have hu : HasDerivAt u (-(1 : ℝ) / (1 + r) ^ 2) r :=
      ((hasDerivAt_id' r).const_add 1).inv h0.ne'
    refine ((((hu.fun_pow 6).div_const 3).fun_sub ((hu.fun_pow 5).div_const 5)).fun_sub
      ((hu.fun_pow 7).div_const 7)).congr_deriv ?_
    norm_num [u]
    field_simp
    ring
  have h0 : Tendsto u atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop 1 (tendsto_id (α := ℝ))).inv_tendsto_atTop
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using (((h0.pow 6).div_const 3).sub ((h0.pow 5).div_const 5)).sub ((h0.pow 7).div_const 7)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => by positivity) hF]
  norm_num [F, u]

/-- The squared norm of the weight in all of space. -/
theorem norm_farOut_sq : ‖memLp_farOut.toLp farOut‖ ^ 2 = 4 * Real.pi / 105 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h : (∫ x : Space3, farOut x ^ 2) = 4 * Real.pi / 105 := by
    unfold farOut
    rw [integral_radial (fun r => ((1 + r) ^ 4)⁻¹ ^ 2), integral_farOut_radial]
    ring
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [memLp_farOut.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A rational upper bound on the full norm. -/
theorem norm_farOut_le_seven_twentieths : ‖memLp_farOut.toLp farOut‖ ≤ 7 / 20 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [norm_farOut_sq]
  linarith [Real.pi_lt_d2]

/-- The same bound holds after restricting to a measurable region, including the region
beyond the core. -/
theorem norm_farOut_le_seven_twentieths_of_measure {μ : Measure Space3} (h : μ ≤ volume) :
    ‖(memLp_farOut.mono_measure h).toLp farOut‖ ≤ 7 / 20 := by
  refine le_trans ?_ norm_farOut_le_seven_twentieths
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono memLp_farOut.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

end PhyslibColdAtoms.Scattering
