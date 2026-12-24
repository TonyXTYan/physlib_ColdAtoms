/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Clouds that only change their scale

Two facts that the expansion of a cloud from a harmonic trap uses.

* `integral_rescale` : `∫ F(x₁/c₁, …) dx = c₁ ⋯ c_d ∫ F`; `integral_scaled`, `integral_sq_scaled` : a
  density of the form `n(x/c)/(c₁ ⋯ c_d)` holds as many atoms as `n`, and its mean square along axis
  `i` is `cᵢ²` times that of `n`.
* `growth ω t = √(1 + ω²t²)`, the factor by which a cloud without interactions grows along an axis
  with trap frequency `ω`, and its derivatives. `tendsto_growth_ratio` : the lengths `growth ωᵢ t / ωᵢ`
  along any two axes become equal.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Finset

variable {d : ℕ}

/-! ## A. Rescaling the axes -/

/-- Rescaling each axis by its own factor. -/
theorem integral_rescale {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) (F : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, F (fun i => x i / c i) = (∏ i, c i) * ∫ x, F x := by
  let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (c i)⁻¹ (inv_ne_zero (hc i).ne')
  have he : ∀ x i, e x i = (c i)⁻¹ * x i := fun x i => rfl
  have hP : 0 < ∏ i, c i := prod_pos fun i _ => hc i
  have hdet : (Matrix.diagonal fun i => (c i)⁻¹).det = (∏ i, c i)⁻¹ := by
    rw [Matrix.det_diagonal, prod_inv_distrib]
  have hmap : Measure.map e volume = ENNReal.ofReal (∏ i, c i) • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
      (M := Matrix.diagonal fun i => (c i)⁻¹) (by rw [hdet]; exact inv_ne_zero hP.ne')
    rw [hdet, inv_inv, abs_of_pos hP] at h
    rw [← h]
    congr 1
    ext x i
    rw [he, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h := e.measurableEmbedding.integral_map (μ := volume) F
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hP.le, smul_eq_mul] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  funext i
  rw [he, div_eq_inv_mul]

/-- A cloud that only changes its scale keeps its atoms. -/
theorem integral_scaled {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) (n : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, (∏ i, c i)⁻¹ * n (fun i => x i / c i) = ∫ x, n x := by
  rw [integral_const_mul, integral_rescale hc, inv_mul_cancel_left₀ (prod_pos fun i _ => hc i).ne']

/-- Its mean square along axis `i` grows by `cᵢ²`. -/
theorem integral_sq_scaled {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) (n : (Fin d → ℝ) → ℝ) (i : Fin d) :
    ∫ x : Fin d → ℝ, x i ^ 2 * ((∏ i, c i)⁻¹ * n (fun i => x i / c i)) =
      c i ^ 2 * ∫ x, x i ^ 2 * n x := by
  have h := integral_scaled hc fun x => x i ^ 2 * n x
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := (hc i).ne'
  simp only
  field_simp

/-! ## B. Growth without interactions -/

/-- The factor `√(1 + ω²t²)`. -/
noncomputable def growth (ω t : ℝ) : ℝ := √(1 + ω ^ 2 * t ^ 2)

theorem growth_sq (ω t : ℝ) : growth ω t ^ 2 = 1 + ω ^ 2 * t ^ 2 := Real.sq_sqrt (by positivity)

theorem growth_pos (ω t : ℝ) : 0 < growth ω t := Real.sqrt_pos.2 (by positivity)

@[simp] theorem growth_zero (ω : ℝ) : growth ω 0 = 1 := by simp [growth]

theorem hasDerivAt_growth (ω t : ℝ) : HasDerivAt (growth ω) (ω ^ 2 * t / growth ω t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + ω ^ 2 * t ^ 2) (ω ^ 2 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (ω ^ 2)).const_add 1
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have := (growth_pos ω t).ne'
  rw [← growth]
  field_simp

/-- `growth` obeys `b̈ = ω²/b³`. -/
theorem hasDerivAt_growth_speed (ω t : ℝ) :
    HasDerivAt (fun t => ω ^ 2 * t / growth ω t) (ω ^ 2 / growth ω t ^ 3) t := by
  have h1 : HasDerivAt (fun t : ℝ => ω ^ 2 * t) (ω ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ω ^ 2)
  have hg := (growth_pos ω t).ne'
  refine (h1.div (hasDerivAt_growth ω t) hg).congr_deriv ?_
  have h2 := growth_sq ω t
  field_simp
  rw [h2]; ring

/-- `arctan(ωt)/ω` has the slope `1/b²`. -/
theorem hasDerivAt_arctan {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => Real.arctan (ω * t) / ω) (1 / growth ω t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  refine (h1.arctan.div_const ω).congr_deriv ?_
  rw [growth_sq, mul_pow]
  field_simp

/-- **Round in the end.** The lengths `growth ωᵢ t / ωᵢ` along two axes have a ratio that tends to
one, whatever the shape of the trap was. -/
theorem tendsto_growth_ratio {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) :
    Tendsto (fun t => (growth ω₁ t / ω₁) / (growth ω₂ t / ω₂)) atTop (𝓝 1) := by
  have key : ∀ {ω : ℝ}, 0 < ω → Tendsto (fun t => growth ω t / ω / t) atTop (𝓝 1) := by
    intro ω hω
    have hc : Tendsto (fun t : ℝ => √((ω ^ 2)⁻¹ * (t⁻¹) ^ 2 + 1)) atTop
        (𝓝 √((ω ^ 2)⁻¹ * 0 ^ 2 + 1)) :=
      (((tendsto_inv_atTop_zero.pow 2).const_mul _).add_const 1).sqrt
    rw [zero_pow two_ne_zero, mul_zero, zero_add, Real.sqrt_one] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [growth, div_div, eq_div_iff (mul_pos hω ht).ne', ← Real.sqrt_sq (mul_pos hω ht).le,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h := (key h₁).div (key h₂) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (growth_pos ω₂ t).ne'
  simp only [Pi.div_apply]
  field_simp

end PhyslibColdAtoms.TimeOfFlight
