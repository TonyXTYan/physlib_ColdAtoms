/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoxRate

/-!
# Approximating momentum transfers by cubic cells

## Overview

For a reciprocal lattice of spacing `h`, assign every point the value at the
nearest lattice site. Each site accounts for a cube of volume `h³`. In three
dimensions the distance to the centre is at most `h`. A local bound on the
variation of the integrand then controls the error on a ball.

## Key results

* `integral_sample` converts the integral of a sampled function to a lattice sum.
* `norm_sub_nearest_le` bounds the distance to the selected lattice site.
* `interior_error_le` bounds the integrated error, including the cell of the
  omitted zero transfer.

## Hypotheses

The lattice spacing is positive and the sampled values are summable. The
interior estimate takes an integrable function with a Lipschitz bound on
the ball enlarged by one spacing. The zero transfer is excluded from the
sum because it leaves the incident pair in its original state.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Real Scattering

noncomputable section

/-- Integer index of the nearest lattice point, rounding each coordinate
after division by the spacing. Ties use the convention of `cell`. -/
def nearest (h : ℝ) (x : Space3) : Fin 3 → ℤ :=
  cell (h⁻¹ • (fun i => x i))

/-- The value at the nearest site, constant throughout its cubic cell. -/
def sample (u : (Fin 3 → ℤ) → ℝ) (h : ℝ) (x : Space3) : ℝ :=
  u (nearest h x)

variable {u : (Fin 3 → ℤ) → ℝ} {F : Space3 → ℝ} {h R D : ℝ}

/-- Summable lattice values give an integrable function on the cubic cells. -/
theorem integrable_sample (hh : 0 < h) (hu : Summable u) : Integrable (sample u h) := by
  have hc : Integrable u Measure.count := integrable_count_iff.mpr hu.norm
  have hi := measurePreserving_cell.integrable_comp_of_integrable hc
  have hs := hi.comp_smul (inv_ne_zero hh.ne')
  have he := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable hs
  exact he

/-- **Cell volume times lattice sum.** The identity holds for signed values
and counts the entire volume of each cell. -/
theorem integral_sample (hh : 0 < h) (hu : Summable u) :
    (∫ x, sample u h x) = h ^ 3 * ∑' n, u n := by
  have he : (∫ x : Fin 3 → ℝ, u (cell x)) = ∑' n, u n := by
    rw [← integral_map measurable_cell.aemeasurable
      (show Measurable u from Measurable.of_discrete).aestronglyMeasurable,
      measurePreserving_cell.map_eq, integral_countable (integrable_count_iff.mpr hu.norm)]
    simp [Measure.real]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have eq := Measure.integral_comp_smul (volume : Measure (Fin 3 → ℝ))
    (fun x => u (cell x)) h⁻¹
  rw [he, Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hh _), smul_eq_mul] at eq
  exact eq

/-- In three dimensions the half diagonal of a cubic cell is smaller than
the lattice spacing. -/
theorem norm_sub_nearest_le (hh : 0 < h) (x : Space3) :
    ‖x - point h (nearest h x)‖ ≤ h := by
  have hc (i : Fin 3) : ‖(x - point h (nearest h x)) i‖ ≤ h * (1 / 2) := by
    rw [Real.norm_eq_abs]
    change |x i - h * (round (h⁻¹ * x i) : ℝ)| ≤ _
    calc
      _ = |h * (h⁻¹ * x i - (round (h⁻¹ * x i) : ℝ))| := by
        rw [mul_sub, mul_inv_cancel_left₀ hh.ne']
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left (abs_sub_round _) hh.le
  apply le_of_sq_le_sq _ hh.le
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg h]

/-- **Error inside a ball for nonzero transfers.** The first term is the
volume of the ball times the variation within one cell. The second term
accounts for setting the sample at the incident mode to zero. -/
theorem interior_error_le (hh : 0 < h) (hR : 0 < R) (hD : 0 ≤ D)
    (hF : Integrable F) (hs : Summable (transfer F h))
    (hLip : ∀ x y : Space3, ‖x‖ ≤ R + h → ‖y‖ ≤ R + h →
      ‖F x - F y‖ ≤ D * ‖x - y‖) :
    (∫ x in Metric.ball (0 : Space3) R, ‖sample (transfer F h) h x - F x‖) ≤
      4 * π / 3 * R ^ 3 * (D * h) + h ^ 3 * ‖F 0‖ := by
  let u := fun n : Fin 3 → ℤ => if n = 0 then ‖F 0‖ else 0
  have hu : HasSum u ‖F 0‖ := hasSum_ite_eq _ _
  have hi := integrable_sample hh hu.summable
  have hc : IntegrableOn (fun _ : Space3 => D * h) (Metric.ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hp (x : Space3) (hx : x ∈ Metric.ball (0 : Space3) R) :
      ‖sample (transfer F h) h x - F x‖ ≤ D * h + sample u h x := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hd := norm_sub_nearest_le hh x
    have hy := (norm_le_norm_add_norm_sub x _).trans (add_le_add hx.le hd)
    have hl := (hLip x _ (hx.le.trans (le_add_of_nonneg_right hh.le)) hy).trans
      (mul_le_mul_of_nonneg_left hd hD)
    by_cases hz : nearest h x = 0
    · have h0 : point h (0 : Fin 3 → ℤ) = 0 := by ext; simp [point]
      rw [hz, h0] at hl
      simp only [sample, hz, transfer, ite_true, u, zero_sub, norm_neg]
      exact (norm_le_norm_sub_add (F x) (F 0)).trans (add_le_add_left hl _)
    · simp only [sample, transfer, u, ite_eq_right hz, add_zero]
      rwa [norm_sub_rev]
  refine (setIntegral_mono_on ((integrable_sample hh hs).sub hF).norm.integrableOn
    (hc.add hi.integrableOn) measurableSet_ball hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hc hi.integrableOn, setIntegral_const, smul_eq_mul]
  apply add_le_add
  · rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    exact le_of_eq (by ring)
  · refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => ?_)).trans_eq ?_
    · simp only [sample, u]
      split <;> positivity
    · rw [integral_sample hh hu.summable, hu.tsum_eq]

end

end PhyslibColdAtoms.BoxSum
