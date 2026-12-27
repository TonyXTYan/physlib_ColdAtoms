/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoxRate

/-!
# Large momentum transfers in a contact collision

## Overview

When the transfer Q is at least four times the incident relative wave number,
the energy change is at least half the kinetic energy associated with Q.
The leading probability then falls at least as fast as the inverse fourth
power of the transfer, uniformly in time. In three dimensions this gives an
integrated tail of order 1/R beyond wave number R.

## Key results

* `integral_inv_fourth_tail` evaluates the radial integral outside a sphere.
* `integral_tail_le` allows an integrand that also depends on direction.
* `kinetic_gap_lower` bounds the energy gap at large transfers.
* `probability_tail_le` gives the explicit bound for contact scattering.

## Hypotheses

The radius and the reduced mass are positive. The probability is the leading
perturbative term with constant matrix element g. The bound is independent
of the sign of g and the observation time.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Real Scattering Set

variable {R C : ℝ}

private lemma exterior_indicator (R C : ℝ) :
    {x : Space3 | R ≤ ‖x‖}.indicator (fun x => C / ‖x‖ ^ 4) =
      fun x => (Ici R).indicator (fun r => C / r ^ 4) ‖x‖ := by
  ext x
  simp [indicator]

private lemma radial_weight (hR : 0 < R) (C : ℝ) :
    (fun r => r ^ 2 * (Ici R).indicator (fun y => C / y ^ 4) r) =
      (Ici R).indicator (fun r => C * r ^ (-2 : ℝ)) := by
  ext r
  by_cases h : r ∈ Ici R
  · have hr : 0 < r := hR.trans_le h
    rw [indicator_of_mem h, indicator_of_mem h, Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The inverse fourth power is absolutely integrable outside every sphere
of positive radius in three dimensions. -/
theorem integrable_inv_fourth_tail (hR : 0 < R) (C : ℝ) :
    IntegrableOn (fun x : Space3 => C / ‖x‖ ^ 4) {x | R ≤ ‖x‖} := by
  rw [← integrable_indicator_iff (measurableSet_le measurable_const measurable_norm),
    exterior_indicator, integrable_fun_norm_addHaar (volume : Measure Space3)
      (f := (Ici R).indicator fun y => C / y ^ 4)]
  simp only [Space3, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [radial_weight hR, integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
    inter_eq_self_of_subset_left (show Ici R ⊆ Ioi 0 from fun _ h => hR.trans_le h),
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul C

/-- **Integrated tail.** The volume element contributes a factor 4πr²,
leaving just the integral of C/r² from R to infinity. -/
theorem integral_inv_fourth_tail (hR : 0 < R) (C : ℝ) :
    (∫ x : Space3 in {x | R ≤ ‖x‖}, C / ‖x‖ ^ 4) = 4 * π * C / R := by
  rw [← integral_indicator (measurableSet_le measurable_const measurable_norm),
    exterior_indicator, integral_radial ((Ici R).indicator fun r => C / r ^ 4),
    radial_weight hR, setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right (show Ici R ⊆ Ioi 0 from fun _ h => hR.trans_le h),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- An inverse fourth power bound outside a sphere suffices for the same
integrated estimate, even when F has angular dependence. -/
theorem integral_tail_le {F : Space3 → ℝ} (hR : 0 < R)
    (hF : Integrable F) (hb : ∀ x, R ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4) :
    (∫ x in {x | R ≤ ‖x‖}, ‖F x‖) ≤ 4 * π * C / R := by
  rw [← integral_inv_fourth_tail hR C]
  exact setIntegral_mono_on hF.norm.integrableOn (integrable_inv_fourth_tail hR C)
    (measurableSet_le measurable_const measurable_norm) hb

end PhyslibColdAtoms.BoxSum

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open Constants

/-- Coefficient of the inverse fourth power bound for the contact probability. -/
noncomputable def tailConstant (μ g : ℝ) : ℝ := 64 * μ ^ 2 * g ^ 2 / ℏ ^ 4

/-- The coefficient is nonnegative for either sign of the interaction. -/
theorem tailConstant_nonneg (μ g : ℝ) : 0 ≤ tailConstant μ g := by
  unfold tailConstant
  positivity

/-- At transfers of length at least four times the incident wave
number the change in energy is at least half the kinetic energy of
the transfer. This also holds for zero incident momentum. -/
theorem kinetic_gap_lower {μ : ℝ} {K Q : Space3} (hμ : 0 < μ) (hK : 4 * ‖K‖ ≤ ‖Q‖) :
    ℏ ^ 2 * ‖Q‖ ^ 2 / (4 * μ) ≤ kinetic μ ‖K + Q‖ - kinetic μ ‖K‖ := by
  have h : ‖Q‖ ≤ ‖K + Q‖ + ‖K‖ := by simpa using norm_sub_le (K + Q) K
  have hk : 3 * ‖Q‖ / 4 ≤ ‖K + Q‖ := by linarith
  have hs : ‖Q‖ ^ 2 / 2 ≤ ‖K + Q‖ ^ 2 - ‖K‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hk 2, pow_le_pow_left₀ (by positivity) hK 2]
  unfold kinetic
  convert mul_le_mul_of_nonneg_left hs (show 0 ≤ (ℏ : ℝ) ^ 2 / (2 * μ) by positivity)
    using 1 <;> ring

/-- **Uniform bound at large transfer.** Once the transferred wave number
is at least four times the incident relative wave number, the leading
probability is at most 64μ²g²/(ℏ⁴‖Q‖⁴) at any observation time. -/
theorem probability_tail_le {μ : ℝ} {K : Space3} (hμ : 0 < μ) (g t : ℝ) {Q : Space3}
    (hK : 4 * ‖K‖ ≤ ‖Q‖) (hQ : 0 < ‖Q‖) :
    ‖probability μ K g t Q‖ ≤ tailConstant μ g / ‖Q‖ ^ 4 := by
  have hh := ℏ_pos
  have he := kinetic_gap_lower hμ hK
  have hb := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (norm_nonneg _)).trans (probability_gap_le μ K g t Q)
  rw [← le_div_iff₀' (by positivity)] at hb
  exact hb.trans_eq (by unfold tailConstant; field_simp; ring)

end PhyslibColdAtoms.Scattering.RelativeStates
