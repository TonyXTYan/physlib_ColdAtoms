/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PhyslibColdAtoms.ClassicalField.FreeEnergy

/-!
# The thermal state is reached exponentially fast

## Overview

`FreeEnergy.lean` gives `d/dt ∫ (h - 1)² e^{-U} = -2 ∑ₖ Dₖ ∫ (Xₖh)² e^{-U}`. The distance to the thermal
state falls at a definite rate if the right-hand side controls the distance itself:

  `λ ∫ (f - ⟨f⟩)² e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}` with `λ > 0`, for every `f`.

This file proves such an inequality whenever some function `W ≥ 1` is driven down by damping and noise
outside a ball (a Lyapunov function). For the classical field the number of atoms does this, see
`ThermalField.lean`. The interaction may have any strength, and no convexity is needed, so a condensate is
allowed.

## Key results

* `ball_poincare` : on a ball, `∫ (f - c)² ≤ 2ⁿ(2R)² ∫ ‖f'‖²` for some constant `c`.
* `lyapunov_le` : `∫ f² (-ℒW/W) e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}`.
* `exists_gap` : the inequality above.
* `chiSq_decay` : `∫ (h - 1)² e^{-U}` falls at least like `e^{-2λt}`.
* `average_decay` : then every average approaches its thermal value at least like `e^{-λt}`.

## References

The argument is that of D. Bakry, F. Barthe, P. Cattiaux and A. Guillin, *A simple proof of the Poincaré
inequality for a large class of probability measures*, Electron. Commun. Probab. 13 (2008) 60.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter Topology Metric Module
open scoped ContDiff ENNReal

/-! ## A. An inequality on a ball -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem sq_integral_le {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ t in (0 : ℝ)..1, u t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, u t ^ 2 := by
  set m := ∫ t in (0 : ℝ)..1, u t with hm
  have h : 0 ≤ ∫ t in (0 : ℝ)..1, (u t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have e : ∫ t in (0 : ℝ)..1, (u t - m) ^ 2 = (∫ t in (0 : ℝ)..1, u t ^ 2) - m ^ 2 := by
    have h1 : ∀ t, (u t - m) ^ 2 = u t ^ 2 - (2 * m * u t - m ^ 2) := fun t => by ring
    simp only [h1]
    have c1 : Continuous fun t => u t ^ 2 := by fun_prop
    have c2 : Continuous fun t => 2 * m * u t - m ^ 2 := by fun_prop
    have c3 : Continuous fun t => 2 * m * u t := by fun_prop
    have c4 : Continuous fun _ : ℝ => m ^ 2 := continuous_const
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← hm]
    simp
    ring
  linarith

/-- The change of `f` between two points, from its derivative on the segment. -/
theorem sq_sub_le (hf : ContDiff ℝ 1 f) (x y : E) :
    (f y - f x) ^ 2 ≤ ‖y - x‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2 := by
  have hc := hf.continuous_fderiv one_ne_zero
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • (y - x)))
      (fderiv ℝ f (x + t • (y - x)) (y - x)) t := fun t =>
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hu : Continuous fun t : ℝ => fderiv ℝ f (x + t • (y - x)) (y - x) := by fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hu.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h1
  rw [← h1, ← intervalIntegral.integral_const_mul]
  have c1 : Continuous fun t : ℝ => fderiv ℝ f (x + t • (y - x)) (y - x) ^ 2 := by fun_prop
  have c2 : Continuous fun t : ℝ => ‖y - x‖ ^ 2 * ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2 := by fun_prop
  refine (sq_integral_le hu).trans (intervalIntegral.integral_mono_on zero_le_one
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) fun t _ => ?_)
  rw [mul_comm, ← mul_pow]
  refine sq_le_sq' ?_ ?_ <;>
    have := (fderiv ℝ f (x + t • (y - x))).le_opNorm (y - x) <;>
    rw [Real.norm_eq_abs, abs_le] at this <;> linarith [this.1, this.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- Shrinking a ball towards one of its points. -/
theorem lintegral_shrink {G : E → ℝ≥0∞} (hG : Measurable G) (R : ℝ) {a b : ℝ} (ha : 1 / 2 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) {y : E} (hy : y ∈ closedBall (0 : E) R) :
    ∫⁻ x in closedBall (0 : E) R, G (a • x + b • y) ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ z in closedBall (0 : E) R, G z ∂μ := by
  have ha0 : 0 < a := by linarith
  set B := closedBall (0 : E) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hGm : Measurable (B.indicator G) := hG.indicator hB
  calc ∫⁻ x in B, G (a • x + b • y) ∂μ
      ≤ ∫⁻ x in B, B.indicator G (a • x + b • y) ∂μ := by
        refine setLIntegral_mono' hB fun x hx => ?_
        rw [Set.indicator_of_mem ((convex_closedBall (0 : E) R) hx hy ha0.le hb hab)]
    _ ≤ ∫⁻ x, B.indicator G (a • x + b • y) ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, B.indicator G (z + b • y) ∂(Measure.map (a • ·) μ) := by
        rw [lintegral_map (f := fun z => B.indicator G (z + b • y))
          (hGm.comp (measurable_id.add_const _)) (measurable_const_smul a)]
    _ = ENNReal.ofReal |(a ^ finrank ℝ E)⁻¹| * ∫⁻ z, B.indicator G (z + b • y) ∂μ := by
        rw [Measure.map_addHaar_smul μ ha0.ne', lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal |(a ^ finrank ℝ E)⁻¹| * ∫⁻ z in B, G z ∂μ := by
        rw [lintegral_add_right_eq_self (fun z => B.indicator G z), lintegral_indicator hB]
    _ ≤ _ := by
        gcongr
        rw [abs_of_pos (by positivity), ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ ha0 two_pos).2 (by linarith)) _

/-- Averaging a function over the points between `x` and `y`. -/
theorem lintegral_segment {G : E → ℝ≥0∞} (hG : Measurable G) (R : ℝ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    ∫⁻ y in closedBall (0 : E) R, ∫⁻ x in closedBall (0 : E) R, G (x + t • (y - x)) ∂μ ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * (∫⁻ z in closedBall (0 : E) R, G z ∂μ) *
        μ (closedBall (0 : E) R) := by
  have e : ∀ x y : E, x + t • (y - x) = (1 - t) • x + t • y := fun x y => by module
  have hB : MeasurableSet (closedBall (0 : E) R) := measurableSet_closedBall
  simp only [e]
  rcases le_total t (1 / 2) with ht | ht
  · refine (setLIntegral_mono' hB fun y hy =>
      lintegral_shrink (μ := μ) hG R (by linarith) h0 (by ring) hy).trans ?_
    rw [setLIntegral_const]
  · rw [lintegral_lintegral_swap (by
      refine Measurable.aemeasurable (hG.comp ?_)
      exact Continuous.measurable (by fun_prop))]
    refine (setLIntegral_mono' hB fun x hx => ?_).trans (by rw [setLIntegral_const])
    simp only [add_comm ((1 - t) • x)]
    exact lintegral_shrink (μ := μ) hG R ht (by linarith) (by ring) hx

/-- The same, also averaged over the position between `x` and `y`. -/
theorem lintegral_segments {G : E → ℝ≥0∞} (hG : Measurable G) (R : ℝ) :
    ∫⁻ y in closedBall (0 : E) R, ∫⁻ x in closedBall (0 : E) R,
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, G (x + t • (y - x))) ∂μ ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * (∫⁻ z in closedBall (0 : E) R, G z ∂μ) *
        μ (closedBall (0 : E) R) := by
  set B := closedBall (0 : E) R
  have c1 : ∀ y : E, Continuous fun p : E × ℝ => p.1 + p.2 • (y - p.1) := fun y => by fun_prop
  have c2 : Continuous fun p : (E × ℝ) × E => p.2 + p.1.2 • (p.1.1 - p.2) := by fun_prop
  have s1 : ∀ y, ∫⁻ x in B, (∫⁻ t in Set.Ioc (0 : ℝ) 1, G (x + t • (y - x))) ∂μ =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x in B, G (x + t • (y - x)) ∂μ := fun y =>
    lintegral_lintegral_swap (hG.comp (c1 y).measurable).aemeasurable
  have m2 : Measurable fun p : (E × ℝ) × E => G (p.2 + p.1.2 • (p.1.1 - p.2)) :=
    hG.comp c2.measurable
  have m3 := (Measurable.lintegral_prod_right' (ν := μ.restrict B) m2).aemeasurable
    (μ := (μ.restrict B).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
  simp only [s1]
  rw [lintegral_lintegral_swap (f := fun y t => ∫⁻ x in B, G (x + t • (y - x)) ∂μ) m3]
  refine (setLIntegral_mono' measurableSet_Ioc fun t ht =>
    lintegral_segment (μ := μ) hG R ht.1.le ht.2).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **Poincaré's inequality on a ball**, with a constant that is far from the best one. -/
theorem ball_poincare (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R) :
    ∃ c, ∫ x in closedBall (0 : E) R, (f x - c) ^ 2 ∂μ ≤
      (2 * R) ^ 2 * 2 ^ finrank ℝ E * ∫ x in closedBall (0 : E) R, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hfc := hf.continuous
  have hc := hf.continuous_fderiv one_ne_zero
  set B := closedBall (0 : E) R with hBdef
  have hB : MeasurableSet B := measurableSet_closedBall
  let G : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  have hGm : Measurable G := (ENNReal.continuous_ofReal.comp (hc.norm.pow 2)).measurable
  have hμ0 : μ B ≠ 0 := (measure_closedBall_pos μ 0 hR).ne'
  have hμ1 : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  -- the double integral
  have pt : ∀ x ∈ B, ∀ y ∈ B, ENNReal.ofReal ((f x - f y) ^ 2) ≤
      ENNReal.ofReal ((2 * R) ^ 2) * ∫⁻ t in Set.Ioc (0 : ℝ) 1, G (x + t • (y - x)) := by
    intro x hx y hy
    have hn : ‖y - x‖ ≤ 2 * R := by
      rw [hBdef, mem_closedBall_zero_iff] at hx hy
      linarith [norm_sub_le y x]
    have hu : Continuous fun t : ℝ => ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2 := by fun_prop
    have h1 := sq_sub_le hf x y
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have h3 : ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, G (x + t • (y - x)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal (hu.integrableOn_Ioc) (ae_of_all _ fun t => sq_nonneg _)]
    rw [← h3, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (f x - f y) ^ 2 = (f y - f x) ^ 2 := by ring
      _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hn 2) h2)
  have total : ∫⁻ y in B, ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ∂μ ≤
      ENNReal.ofReal ((2 * R) ^ 2) *
        (ENNReal.ofReal (2 ^ finrank ℝ E) * (∫⁻ z in B, G z ∂μ) * μ B) := by
    refine (setLIntegral_mono' hB fun y hy => setLIntegral_mono' hB fun x hx =>
      pt x hx y hy).trans ?_
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (lintegral_segments (μ := μ) hGm R) zero_le
  obtain ⟨y, hy, hle⟩ := exists_le_setLAverage (μ := μ) (s := B)
    (f := fun y => ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ) hμ0 hμ1 (by
      have m2 : Measurable fun p : E × E => ENNReal.ofReal ((f p.2 - f p.1) ^ 2) :=
        (ENNReal.continuous_ofReal.comp
          (((hfc.comp continuous_snd).sub (hfc.comp continuous_fst)).pow 2)).measurable
      exact (Measurable.lintegral_prod_right' (ν := μ.restrict B) m2).aemeasurable)
  have key : ∫⁻ x in B, ENNReal.ofReal ((f x - f y) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * R) ^ 2) * (ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ z in B, G z ∂μ) := by
    refine hle.trans ?_
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (total.trans_eq ?_)
    ring
  have cB : IsCompact B := isCompact_closedBall 0 R
  have i1 : IntegrableOn (fun x => (f x - f y) ^ 2) B μ :=
    (by fun_prop : Continuous fun x => (f x - f y) ^ 2).continuousOn.integrableOn_compact cB
  have i2 : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) B μ :=
    (by fun_prop : Continuous fun x => ‖fderiv ℝ f x‖ ^ 2).continuousOn.integrableOn_compact cB
  refine ⟨f y, ?_⟩
  have n2 : 0 ≤ ∫ x in B, ‖fderiv ℝ f x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_assoc,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun t => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun t => sq_nonneg _)]
  exact key

end Ball

/-! ## B. A function that damping drives down -/

section Gap

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : Dynamics κ E} {U W f : E → ℝ}

/-- The effect of damping and noise alone on the average of `W`: `∑ₖ Dₖ (Xₖ²W - (XₖU)(XₖW))`. -/
noncomputable def Dynamics.drift (M : Dynamics κ E) (U W : E → ℝ) (x : E) : ℝ :=
  ∑ k, M.noise k * (along (M.dir k) (along (M.dir k) W) x - along (M.dir k) U x * along (M.dir k) W x)

/-- `W ≥ 1` falls at least at the rate `θ` outside a ball. -/
structure IsLyapunov (M : Dynamics κ E) (U W : E → ℝ) (θ b R : ℝ) : Prop where
  growth : W.HasTemperateGrowth
  one_le : ∀ x, 1 ≤ W x
  rate_pos : 0 < θ
  b_nonneg : 0 ≤ b
  drift_le : ∀ x, M.drift U W x ≤ -θ * W x + (closedBall (0 : E) R).indicator (fun _ => b) x

/-- The directions with noise see every slope, everywhere with at least the same strength `c`. -/
def Dynamics.Elliptic (M : Dynamics κ E) (c : ℝ) : Prop :=
  ∀ (x : E) (L : E →L[ℝ] ℝ), c * ‖L‖ ^ 2 ≤ ∑ k, M.noise k * L (M.dir k x) ^ 2

/-- Finitely many constant directions that span the space are enough. -/
theorem exists_elliptic [FiniteDimensional ℝ E] (hD : ∀ k, 0 ≤ M.noise k) (s : Finset κ) (v : κ → E)
    (hv : ∀ k ∈ s, 0 < M.noise k ∧ ∀ x, M.dir k x = v k) (hs : Submodule.span ℝ (v '' s) = ⊤) :
    ∃ c > 0, M.Elliptic c := by
  classical
  let T : (E →L[ℝ] ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun L k => if k ∈ s then √(M.noise k) * L (v k) else 0
      map_add' := fun L L' => by ext k; by_cases h : k ∈ s <;> simp [h, mul_add]
      map_smul' := fun r L => by ext k; by_cases h : k ∈ s <;> simp [h]; ring }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro L hL
    have h1 : Submodule.span ℝ (v '' s) ≤ LinearMap.ker (L : E →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have h2 := congrFun hL k
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ite_eq_left (Finset.mem_coe.1 hk)] at h2
      exact (mul_eq_zero.1 h2).resolve_left (sqrt_pos.2 (hv k hk).1).ne'
    rw [hs] at h1
    ext x
    exact h1 (Submodule.mem_top (x := x))
  obtain ⟨C, hC, hA⟩ := T.exists_antilipschitzWith hT
  refine ⟨((C : ℝ) ^ 2)⁻¹, by positivity, fun x L => ?_⟩
  have h1 : ‖L‖ ≤ C * ‖T L‖ := by simpa using hA.le_mul_dist L 0
  have h2 : ‖T L‖ ^ 2 ≤ ∑ k, M.noise k * L (M.dir k x) ^ 2 := by
    have h3 : ‖T L‖ ≤ √(∑ k, M.noise k * L (M.dir k x) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun k => ?_
      refine abs_le_sqrt ?_
      refine le_trans ?_ (single_le_sum (f := fun k => M.noise k * L (M.dir k x) ^ 2)
        (fun k _ => mul_nonneg (hD k) (sq_nonneg _)) (mem_univ k))
      by_cases h : k ∈ s
      · simp only [T, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true, (hv k h).2 x, mul_pow,
          sq_sqrt (hD k), le_refl]
      · simpa [T, h] using mul_nonneg (hD k) (sq_nonneg _)
    calc ‖T L‖ ^ 2 ≤ √(∑ k, M.noise k * L (M.dir k x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := sq_sqrt (sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _))
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖L‖ ^ 2 ≤ (C * ‖T L‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (C : ℝ) ^ 2 * ‖T L‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := by gcongr

theorem along_div_sub (X : E → E) (hf : Differentiable ℝ f) (hW : Differentiable ℝ W)
    (hW1 : ∀ x, 1 ≤ W x) (x : E) :
    along X (fun x => f x ^ 2 * (W x)⁻¹) x =
      2 * f x * along X f x * (W x)⁻¹ - f x ^ 2 * along X W x * ((W x)⁻¹) ^ 2 := by
  have hW0 : W x ≠ 0 := by linarith [hW1 x]
  have h : HasFDerivAt (fun x => f x ^ 2 * (W x)⁻¹) _ x :=
    ((hf x).hasFDerivAt.pow 2).mul ((hasDerivAt_inv hW0).comp_hasFDerivAt x (hW x).hasFDerivAt)
  rw [along, h.fderiv]
  simp only [along, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

omit [Fintype κ] in
/-- `∫ (Xf)² e^{-U}` exists. -/
theorem integrable_along_sq (hU : Confined U) (hM : M.Regular U) (hf : ContDiff ℝ 1 f)
    (hf1 : PolyBound (fderiv ℝ f)) (k : κ) :
    Integrable (fun x => along (M.dir k) f x ^ 2 * exp (-U x)) μ :=
  hU.integrable_mul (((hf.continuous_fderiv one_ne_zero).clm_apply
    (differentiable_of_temperate (hM.dir_growth k)).continuous).pow 2)
    ((polyBound_along (polyBound_of_temperate (hM.dir_growth k)) hf1).pow 2)

/-- **The step behind the gap**: `∫ f² (-ℒW/W) e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}`. -/
theorem lyapunov_le (hU : Confined U) (hM : M.Regular U) (hD : ∀ k, 0 ≤ M.noise k)
    (hW : W.HasTemperateGrowth) (hW1 : ∀ x, 1 ≤ W x) (hf : ContDiff ℝ 1 f) (hf0 : PolyBound f)
    (hf1 : PolyBound (fderiv ℝ f)) :
    Integrable (fun x => f x ^ 2 * (W x)⁻¹ * -M.drift U W x * exp (-U x)) μ ∧
    ∫ x, f x ^ 2 * (W x)⁻¹ * -M.drift U W x * exp (-U x) ∂μ ≤
      ∑ k, M.noise k * ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ := by
  have hfd := hf.differentiable one_ne_zero
  have hWd := differentiable_of_temperate hW
  have hW0 : ∀ x, W x ≠ 0 := fun x => by linarith [hW1 x]
  have hWc := hWd.continuous
  have hfc := hf.continuous
  have cg : ContDiff ℝ 1 fun x => f x ^ 2 * (W x)⁻¹ :=
    (hf.pow 2).mul ((hW.1.of_le (by simp)).inv hW0)
  have bi : PolyBound fun x => (W x)⁻¹ := (polyBound_const (1 : ℝ)).of_le fun x => by
    rw [norm_inv, norm_one, Real.norm_of_nonneg (by linarith [hW1 x])]
    exact inv_le_one_of_one_le₀ (hW1 x)
  have b0 : PolyBound fun x => f x ^ 2 * (W x)⁻¹ := (hf0.pow 2).mul bi
  have b1 : PolyBound (fderiv ℝ fun x => f x ^ 2 * (W x)⁻¹) := by
    have e : (fderiv ℝ fun x => f x ^ 2 * (W x)⁻¹) = fun x =>
        (2 * f x * (W x)⁻¹) • fderiv ℝ f x - (f x ^ 2 * (W x)⁻¹ ^ 2) • fderiv ℝ W x := by
      funext x
      ext v
      have h := along_div_sub (fun _ => v) hfd hWd hW1 x
      simp only [along] at h
      rw [h]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact ((((polyBound_const (2 : ℝ)).mul hf0).mul bi).smul hf1).sub
      (((hf0.pow 2).mul (bi.pow 2)).smul (polyBound_fderiv hW))
  have key : ∀ k, Integrable (fun x => f x ^ 2 * (W x)⁻¹ *
        (along (M.dir k) (along (M.dir k) W) x - along (M.dir k) W x * along (M.dir k) U x) *
          exp (-U x)) μ ∧
      -∫ x, f x ^ 2 * (W x)⁻¹ *
        (along (M.dir k) (along (M.dir k) W) x - along (M.dir k) W x * along (M.dir k) U x) *
          exp (-U x) ∂μ ≤ ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ := fun k => by
    have hX := hM.dir_growth k
    have tW := temperate_along hX hW
    have tWW := temperate_along hX tW
    have tU := temperate_along hX hU.growth
    have hXc := (differentiable_of_temperate hX).continuous
    refine ⟨hU.integrable_mul (cg.continuous.mul ((differentiable_of_temperate tWW).continuous.sub
      ((differentiable_of_temperate tW).continuous.mul (differentiable_of_temperate tU).continuous)))
      (b0.mul ((polyBound_of_temperate tWW).sub ((polyBound_of_temperate tW).mul
        (polyBound_of_temperate tU)))), ?_⟩
    rw [← integral_along_mul (μ := μ) hU hX (hM.dir_div k) cg b0 b1 (tW.1.of_le (by simp))
      (polyBound_of_temperate tW) (polyBound_fderiv tW)]
    refine integral_mono (hU.integrable_mul (((cg.continuous_fderiv one_ne_zero).clm_apply hXc).mul
        (differentiable_of_temperate tW).continuous)
        ((polyBound_along (polyBound_of_temperate hX) b1).mul (polyBound_of_temperate tW)))
      (integrable_along_sq hU hM hf hf1 k) fun x => ?_
    simp only [along_div_sub _ hfd hWd hW1]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    nlinarith [sq_nonneg (along (M.dir k) f x - f x * along (M.dir k) W x * (W x)⁻¹)]
  have e : ∀ x, f x ^ 2 * (W x)⁻¹ * -M.drift U W x * exp (-U x) = ∑ k, -M.noise k *
      (f x ^ 2 * (W x)⁻¹ *
        (along (M.dir k) (along (M.dir k) W) x - along (M.dir k) W x * along (M.dir k) U x) *
          exp (-U x)) := fun x => by
    rw [Dynamics.drift, ← sum_neg_distrib, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [e]
  have iK := fun k => (key k).1.const_mul (-M.noise k)
  refine ⟨integrable_finsetSum _ fun k _ => iK k, ?_⟩
  rw [integral_finsetSum _ fun k _ => iK k]
  refine sum_le_sum fun k _ => ?_
  rw [integral_const_mul, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (key k).2 (hD k)

/-- **The gap.** If damping and noise drive some `W ≥ 1` down outside a ball, and the noise sees every
slope, then there is a rate `λ > 0` with `λ ∫ (f - c)² e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}` for every `f`, with
a constant `c` that depends on `f`. -/
theorem exists_gap (hU : Confined U) (hM : M.Regular U) (hD : ∀ k, 0 ≤ M.noise k) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (he : M.Elliptic c₀) {θ b R : ℝ} (hR : 0 < R) (hW : IsLyapunov M U W θ b R) :
    ∃ lam > 0, ∀ f : E → ℝ, ContDiff ℝ 1 f → PolyBound f → PolyBound (fderiv ℝ f) →
      ∃ c, lam * ∫ x, (f x - c) ^ 2 * exp (-U x) ∂μ ≤
        ∑ k, M.noise k * ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ := by
  have hUc := hU.differentiable.continuous
  set B := closedBall (0 : E) R with hBdef
  have cB : IsCompact B := isCompact_closedBall 0 R
  have hB : MeasurableSet B := measurableSet_closedBall
  have neB : B.Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨x₁, -, h₁⟩ := cB.exists_isMinOn neB hUc.neg.rexp.continuousOn
  obtain ⟨x₂, -, h₂⟩ := cB.exists_isMaxOn neB hUc.neg.rexp.continuousOn
  set r₁ := exp (-U x₁)
  set r₂ := exp (-U x₂)
  have hr₁ : 0 < r₁ := exp_pos _
  have hr₂ : 0 < r₂ := exp_pos _
  set Q := (2 * R) ^ 2 * 2 ^ finrank ℝ E with hQ
  have hQ0 : 0 < Q := by positivity
  set C := b * (r₂ * Q * (r₁⁻¹ * c₀⁻¹)) with hC
  have hC0 : 0 ≤ C := mul_nonneg hW.b_nonneg (by positivity)
  refine ⟨θ / (1 + C), div_pos hW.rate_pos (by positivity), fun f hf hf0 hf1 => ?_⟩
  obtain ⟨c, hc⟩ := ball_poincare (μ := μ) hf hR
  refine ⟨c, ?_⟩
  set S := ∑ k, M.noise k * ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ with hS
  have hfc := hf.continuous
  have hdc := hf.continuous_fderiv one_ne_zero
  have g1 : ContDiff ℝ 1 fun x => f x - c := hf.sub contDiff_const
  have g2 : PolyBound fun x => f x - c := hf0.sub (polyBound_const c)
  have g3 : (fderiv ℝ fun x => f x - c) = fderiv ℝ f := funext fun x => fderiv_sub_const c
  obtain ⟨iL, hL⟩ := lyapunov_le (μ := μ) hU hM hD hW.growth hW.one_le g1 g2 (by rwa [g3])
  simp only [along_sub_const] at hL
  -- the whole slope is controlled by the slopes along the noise
  have iD : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2 * exp (-U x)) μ :=
    hU.integrable_mul (by fun_prop) (hf1.norm.pow 2)
  have hslope : ∫ x, ‖fderiv ℝ f x‖ ^ 2 * exp (-U x) ∂μ ≤ c₀⁻¹ * S := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm, ← integral_const_mul, hS]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (integrable_along_sq hU hM hf hf1 k).const_mul _]
    refine integral_mono (iD.const_mul _) (integrable_finsetSum _ fun k _ =>
      (integrable_along_sq hU hM hf hf1 k).const_mul _) fun x => ?_
    simp only [← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (he x (fderiv ℝ f x)) (exp_pos _).le
  -- inside the ball
  have i2 : IntegrableOn (fun x => (f x - c) ^ 2) B μ :=
    (by fun_prop : Continuous fun x => (f x - c) ^ 2).continuousOn.integrableOn_compact cB
  have i3 : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) B μ :=
    (by fun_prop : Continuous fun x => ‖fderiv ℝ f x‖ ^ 2).continuousOn.integrableOn_compact cB
  have i4 : Integrable (fun x => (f x - c) ^ 2 * exp (-U x)) μ :=
    hU.integrable_mul (by fun_prop) (g2.pow 2)
  have hball : ∫ x in B, (f x - c) ^ 2 * exp (-U x) ∂μ ≤ r₂ * Q * (r₁⁻¹ * c₀⁻¹) * S := by
    calc ∫ x in B, (f x - c) ^ 2 * exp (-U x) ∂μ ≤ ∫ x in B, r₂ * (f x - c) ^ 2 ∂μ := by
          refine setIntegral_mono_on i4.integrableOn (i2.const_mul r₂) hB fun x hx => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (h₂ hx) (sq_nonneg _)
      _ = r₂ * ∫ x in B, (f x - c) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ r₂ * (Q * ∫ x in B, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hc hr₂.le
      _ ≤ r₂ * (Q * ∫ x in B, r₁⁻¹ * (‖fderiv ℝ f x‖ ^ 2 * exp (-U x)) ∂μ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ0.le) hr₂.le
          refine setIntegral_mono_on i3 (iD.integrableOn.const_mul _) hB fun x hx => ?_
          rw [mul_left_comm, ← div_eq_inv_mul]
          exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hr₁).2 (h₁ hx))
      _ ≤ r₂ * (Q * (r₁⁻¹ * (c₀⁻¹ * S))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ0.le) hr₂.le
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hr₁).le
          refine (setIntegral_le_integral iD (ae_of_all _ fun x => ?_)).trans hslope
          exact mul_nonneg (sq_nonneg _) (exp_pos _).le
      _ = _ := by ring
  -- outside the ball
  have hmain : θ * ∫ x, (f x - c) ^ 2 * exp (-U x) ∂μ ≤
      S + b * ∫ x in B, (f x - c) ^ 2 * exp (-U x) ∂μ := by
    have iB : Integrable (B.indicator fun x => b * ((f x - c) ^ 2 * exp (-U x))) μ :=
      (i4.const_mul b).indicator hB
    rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator hB]
    refine le_trans ?_ (add_le_add_left hL _)
    rw [← integral_add iL iB]
    refine integral_mono (i4.const_mul θ) (iL.add iB) fun x => ?_
    have hw := hW.one_le x
    have hw0 : 0 < W x := by linarith
    have hd := hW.drift_le x
    have hsq := sq_nonneg (f x - c)
    have h1 : θ ≤ (W x)⁻¹ * -M.drift U W x + B.indicator (fun _ => b) x := by
      have hi : 0 ≤ B.indicator (fun _ => b) x := Set.indicator_nonneg (fun _ _ => hW.b_nonneg) x
      have h2 : (W x)⁻¹ * B.indicator (fun _ => b) x ≤ B.indicator (fun _ => b) x :=
        mul_le_of_le_one_left hi (inv_le_one_of_one_le₀ hw)
      have h3 : (W x)⁻¹ * (θ * W x) = θ := by field_simp
      have h4 := mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hw0.le)
      rw [mul_add] at h4
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hsq (exp_pos (-U x)).le)
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx] at h2 ⊢
      linarith
    · simp only [Set.indicator_of_notMem hx] at h2 ⊢
      linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hball hW.b_nonneg
  linarith

/-- The mean is the best constant. -/
theorem integral_sub_one_le (hU : Confined U) {h : E → ℝ} (hc : Continuous h) (hb : PolyBound h)
    (hm : ∫ x, h x * exp (-U x) ∂μ = partition μ U) (c : ℝ) :
    ∫ x, (h x - 1) ^ 2 * exp (-U x) ∂μ ≤ ∫ x, (h x - c) ^ 2 * exp (-U x) ∂μ := by
  have i0 := hU.integrable_exp (μ := μ)
  have i1 : Integrable (fun x => h x * exp (-U x)) μ := hU.integrable_mul hc hb
  have i2 : Integrable (fun x => h x ^ 2 * exp (-U x)) μ := hU.integrable_mul (hc.pow 2) (hb.pow 2)
  have e : ∀ c, ∫ x, (h x - c) ^ 2 * exp (-U x) ∂μ =
      (∫ x, h x ^ 2 * exp (-U x) ∂μ) - 2 * c * partition μ U + c ^ 2 * partition μ U := fun c => by
    have h1 : ∀ x, (h x - c) ^ 2 * exp (-U x) =
        h x ^ 2 * exp (-U x) - 2 * c * (h x * exp (-U x)) + c ^ 2 * exp (-U x) := fun x => by ring
    simp only [h1]
    have i3 : Integrable (fun x => h x ^ 2 * exp (-U x) - 2 * c * (h x * exp (-U x))) μ :=
      i2.sub (i1.const_mul _)
    rw [integral_add i3 (i0.const_mul _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const_mul, hm, partition]
  rw [e, e]
  nlinarith [mul_nonneg (sq_nonneg (c - 1)) (hU.partition_pos (μ := μ)).le]

/-- **Exponential approach to the thermal state.** With a gap `λ`, every solution with total probability
one has `∫ (hₜ - 1)² e^{-U} ≤ e^{-2λ(t - s)} ∫ (hₛ - 1)² e^{-U}` for `0 < s ≤ t`. -/
theorem chiSq_decay (hU : Confined U) (hM : M.Regular U) {lam : ℝ} (hlam : 0 < lam)
    (hgap : ∀ f : E → ℝ, ContDiff ℝ 1 f → PolyBound f → PolyBound (fderiv ℝ f) →
      ∃ c, lam * ∫ x, (f x - c) ^ 2 * exp (-U x) ∂μ ≤
        ∑ k, M.noise k * ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ)
    {h : ℝ → E → ℝ} (hh : IsSolution M U h)
    (hm : ∀ t, 0 < t → ∫ x, h t x * exp (-U x) ∂μ = partition μ U) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    ∫ x, (h t x - 1) ^ 2 * exp (-U x) ∂μ ≤
      exp (-(2 * lam * (t - s))) * ∫ x, (h s x - 1) ^ 2 * exp (-U x) ∂μ := by
  set y : ℝ → ℝ := fun s => ∫ x, (h s x - 1) ^ 2 * exp (-U x) ∂μ
  have hd := fun t (ht : 0 < t) => hasDerivAt_chiSq (μ := μ) hU hM hh ht
  have hg : ∀ t, 0 < t → lam * y t ≤
      ∑ k, M.noise k * ∫ x, along (M.dir k) (h t) x ^ 2 * exp (-U x) ∂μ := fun t ht => by
    have hsm := hh.smooth t ht
    obtain ⟨c, hc⟩ := hgap (h t) (hsm.of_le (by norm_num)) (hh.bound t ht).at (hh.bound₁ t ht).at
    exact (mul_le_mul_of_nonneg_left (integral_sub_one_le hU hsm.continuous (hh.bound t ht).at
      (hm t ht) c) hlam.le).trans hc
  have hz : ∀ t, 0 < t → HasDerivAt (fun t => exp (2 * lam * t) * y t)
      (exp (2 * lam * t) * (2 * lam) * y t + exp (2 * lam * t) *
        -(2 * ∑ k, M.noise k * ∫ x, along (M.dir k) (h t) x ^ 2 * exp (-U x) ∂μ)) t := fun t ht => by
    have h1 : HasDerivAt (fun t => exp (2 * lam * t)) (exp (2 * lam * t) * (2 * lam)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * lam)).exp
    exact h1.mul (hd t ht)
  have ha : AntitoneOn (fun t => exp (2 * lam * t) * y t) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hz t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hz t (interior_subset ht)).deriv]
    nlinarith [mul_le_mul_of_nonneg_left (hg t (interior_subset ht)) (exp_pos (2 * lam * t)).le]
  have h1 := ha (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 (hs.trans_le hst)) hst
  simp only at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(2 * lam * t))).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, ← mul_assoc, ← exp_add] at h2
  rwa [show -(2 * lam * (t - s)) = -(2 * lam * t) + 2 * lam * s by ring]

/-- `(∫ A g e^{-U})² ≤ ∫ A² e^{-U} ∫ g² e^{-U}`. -/
theorem sq_integral_mul_le (hU : Confined U) {A g : E → ℝ} (hA : Continuous A) (bA : PolyBound A)
    (hg : Continuous g) (bg : PolyBound g) :
    (∫ x, A x * g x * exp (-U x) ∂μ) ^ 2 ≤
      (∫ x, A x ^ 2 * exp (-U x) ∂μ) * ∫ x, g x ^ 2 * exp (-U x) ∂μ := by
  have i1 : Integrable (fun x => A x ^ 2 * exp (-U x)) μ := hU.integrable_mul (hA.pow 2) (bA.pow 2)
  have i2 : Integrable (fun x => A x * g x * exp (-U x)) μ := hU.integrable_mul (hA.mul hg) (bA.mul bg)
  have i3 : Integrable (fun x => g x ^ 2 * exp (-U x)) μ := hU.integrable_mul (hg.pow 2) (bg.pow 2)
  have h : ∀ r : ℝ, 0 ≤ (∫ x, A x ^ 2 * exp (-U x) ∂μ) * (r * r) +
      (2 * ∫ x, A x * g x * exp (-U x) ∂μ) * r + ∫ x, g x ^ 2 * exp (-U x) ∂μ := fun r => by
    have h1 : 0 ≤ ∫ x, (r * A x + g x) ^ 2 * exp (-U x) ∂μ :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le
    have h2 : ∀ x, (r * A x + g x) ^ 2 * exp (-U x) = r * r * (A x ^ 2 * exp (-U x)) +
        2 * r * (A x * g x * exp (-U x)) + g x ^ 2 * exp (-U x) := fun x => by ring
    simp only [h2] at h1
    have i4 : Integrable (fun x => r * r * (A x ^ 2 * exp (-U x)) +
        2 * r * (A x * g x * exp (-U x))) μ := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_add i4 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- **Every average approaches its thermal value**: with `pₜ = hₜ e^{-U}/Z`,
`|⟨A⟩ₜ - ⟨A⟩| ≤ e^{-λ(t - s)} √(⟨A²⟩ ⟨(hₛ - 1)²⟩)`, thermal averages on the right. -/
theorem average_decay (hU : Confined U) (hM : M.Regular U) {lam : ℝ} (hlam : 0 < lam)
    (hgap : ∀ f : E → ℝ, ContDiff ℝ 1 f → PolyBound f → PolyBound (fderiv ℝ f) →
      ∃ c, lam * ∫ x, (f x - c) ^ 2 * exp (-U x) ∂μ ≤
        ∑ k, M.noise k * ∫ x, along (M.dir k) f x ^ 2 * exp (-U x) ∂μ)
    {h : ℝ → E → ℝ} (hh : IsSolution M U h)
    (hm : ∀ t, 0 < t → ∫ x, h t x * exp (-U x) ∂μ = partition μ U) {A : E → ℝ} (hA : Continuous A)
    (bA : PolyBound A) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    |mean μ U (fun x => A x * h t x) - mean μ U A| ≤
      exp (-(lam * (t - s))) *
        √(mean μ U (fun x => A x ^ 2) * mean μ U fun x => (h s x - 1) ^ 2) := by
  have ht := hs.trans_le hst
  have hZ := hU.partition_pos (μ := μ)
  have c1 := (hh.smooth t ht).continuous
  have b1 := (hh.bound t ht).at
  have i1 : Integrable (fun x => A x * h t x * exp (-U x)) μ :=
    hU.integrable_mul (hA.mul c1) (bA.mul b1)
  have i2 : Integrable (fun x => A x * exp (-U x)) μ := hU.integrable_mul hA bA
  have h1 : mean μ U (fun x => A x * h t x) - mean μ U A =
      (∫ x, A x * (h t x - 1) * exp (-U x) ∂μ) / partition μ U := by
    rw [mean, mean, ← sub_div, ← integral_sub i1 i2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have h2 := sq_integral_mul_le (μ := μ) hU hA bA (c1.sub continuous_const)
    (b1.sub (polyBound_const (1 : ℝ)))
  have h3 := chiSq_decay (μ := μ) hU hM hlam hgap hh hm hs hst
  have h4 : 0 ≤ ∫ x, A x ^ 2 * exp (-U x) ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow, sq_sqrt (by
    refine mul_nonneg (div_nonneg h4 hZ.le) (div_nonneg ?_ hZ.le)
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le), ← exp_nat_mul, div_pow]
  simp only [mean]
  rw [div_mul_div_comm, ← pow_two (partition μ U), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (h2.trans ((mul_le_mul_of_nonneg_left h3 h4).trans_eq ?_))
    (sq_nonneg _)
  rw [show ((2 : ℕ) : ℝ) * -(lam * (t - s)) = -(2 * lam * (t - s)) by push_cast; ring]
  ring

end Gap

end PhyslibColdAtoms.ClassicalField
