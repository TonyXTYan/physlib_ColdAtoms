/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PhyslibColdAtoms.Scattering.LowEnergy

/-!
# Scattering by a potential with a long tail

## Overview

`ShortRange` potentials are zero beyond some radius. Two real atoms attract each other at every
distance, with `V ≈ -C₆/r⁶`. Here the potential only has to satisfy `∫ r²|U| dr < ∞` from the core
on, which holds for every tail that falls faster than `1/r³`. The radial wave is written as

`u(r) = 𝒜(r) sin(kr)/k + ℬ(r) cos(kr)`.

Without a tail the two factors would be constant outside; with a tail they change by integrals of
`U u`, which converge.

## Key results

* `integral_mul_radial` : integration by parts for the radial equation.
* `sinFactor_sub`, `cosFactor_sub` : how the two factors change with the distance.
* `exists_factor_bound` : they are bounded, with one bound for all wave numbers up to `κ`.
* `tendsto_u_sub_outer` : **far away the wave is the free one** with the factors `outerSin k` and
  `outerCos k`; `outer_ne_zero` : they never vanish together.
* `scatteringLength`, `tendsto_u_zero_sub` : **the scattering length of a potential with a tail**:
  the zero-energy wave approaches `α(r - a)`.
* `tendsto_cut_scatteringLength` : **cutting the tail off is allowed**: the scattering lengths of the
  cut potentials tend to `a`.
* `tendsto_amplitude`, `tendsto_crossSection` : **`f → -a` and `σ → 4πa²`** at low energy, as for a
  potential of finite range.
* `scatteringLength_ofShortRange` : for a finite range nothing changes.
* `integrable_of_inv_six`, `tail_le_of_inv_six` : a `1/r⁶` tail is allowed, and cutting it at `R`
  changes the factors by at most a constant times `R⁻³`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. Integration by parts -/

/-- `∫ₐᵇ f W u = f(b)u'(b) - f(a)u'(a) - ∫ₐᵇ f' u'` for a function `f` with a continuous
derivative. -/
theorem IsRadialWave.integral_mul_radial {W u p : ℝ → ℝ} {M : ℝ} (h : IsRadialWave W u p)
    (hW : BoundedBy W M) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (a b : ℝ) : ∫ s in a..b, f s * (W s * u s) =
      f b * p b - f a * p a - ∫ s in a..b, f' s * p s := by
  have hi := hW.intervalIntegrable_mul h.continuous a b
  have hp : p = fun r => p a + ∫ s in a..r, W s * u s := funext (h.slope_eq a)
  have hfe : f = fun r => f a + ∫ s in a..r, f' s := funext fun r => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hf'.intervalIntegrable a r)]
    ring
  have acc : ∀ C : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => C) a b := fun C =>
    ((LipschitzWith.const C).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have ac1 : AbsolutelyContinuousOnInterval f a b := by
    have h1 := (hf'.intervalIntegrable a b).absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc
    rw [hfe]
    exact (acc (f a)).add h1
  have ac2 : AbsolutelyContinuousOnInterval p a b := by
    have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    rw [hp]
    exact (acc (p a)).add h1
  have h3 := ac1.integral_mul_deriv_eq_deriv_mul ac2
  have h4 : ∫ s in a..b, f s * deriv p s = ∫ s in a..b, f s * (W s * u s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
    have := (hs (uIoc_subset_uIcc hs') a left_mem_uIcc).const_add (p a)
    rw [← hp] at this
    rw [this.deriv]
  have h5 : ∫ s in a..b, deriv f s * p s = ∫ s in a..b, f' s * p s := by
    simp only [(hf _).deriv]
  rw [← h4, h3, h5]

/-- `sin(kr)/k`, and `r` for `k = 0`. -/
noncomputable def sinOver (k r : ℝ) : ℝ := r * Real.sinc (k * r)

lemma mul_sinOver (k r : ℝ) : k * sinOver k r = Real.sin (k * r) := by
  rw [sinOver]
  by_cases h : k * r = 0
  · rcases mul_eq_zero.1 h with h1 | h1 <;> simp [h1]
  · rw [Real.sinc_of_ne_zero h]
    have hr : r ≠ 0 := fun h1 => h (by rw [h1, mul_zero])
    have hk : k ≠ 0 := fun h1 => h (by rw [h1, zero_mul])
    field_simp

@[simp] lemma sinOver_zero (r : ℝ) : sinOver 0 r = r := by simp [sinOver]

lemma sinOver_eq {k : ℝ} (hk : k ≠ 0) (r : ℝ) : sinOver k r = Real.sin (k * r) / k := by
  rw [← mul_sinOver]; field_simp

lemma abs_sinOver_le (k r : ℝ) : |sinOver k r| ≤ |r| := by
  rw [sinOver, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

lemma hasDerivAt_cos_mul (k r : ℝ) :
    HasDerivAt (fun r => Real.cos (k * r)) (-(k * Real.sin (k * r))) r := by
  have := ((hasDerivAt_id r).const_mul k).cos
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

lemma hasDerivAt_sinOver (k r : ℝ) : HasDerivAt (sinOver k) (Real.cos (k * r)) r := by
  by_cases hk : k = 0
  · subst hk
    have e : sinOver 0 = fun r => r := funext sinOver_zero
    rw [e, zero_mul, Real.cos_zero]
    exact hasDerivAt_id' r
  · have e : sinOver k = fun r => Real.sin (k * r) / k := funext (sinOver_eq hk)
    rw [e]
    refine (((hasDerivAt_id r).const_mul k).sin.div_const k).congr_deriv ?_
    simp only [id, mul_one]
    field_simp

lemma continuous_sinOver_left (r : ℝ) : Continuous fun k => sinOver k r := by
  unfold sinOver
  exact continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const))

lemma continuous_sinOver (k : ℝ) : Continuous (sinOver k) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_sinOver k r).continuousAt

/-! ## B. The potential and the two factors -/

/-- A potential in the form `U = mV/ħ²` (or `2m_r V/ħ²` for two species): hard for `r < core`,
bounded and measurable from there on, with a tail for which `∫ r²|U| dr` is finite. -/
structure LongTail where
  /-- The potential times `m/ħ²`. -/
  U : ℝ → ℝ
  /-- Radius of the hard core; `0` for no core. -/
  core : ℝ
  /-- A bound on `|U|`. -/
  bound : ℝ
  core_nonneg : 0 ≤ core
  boundedBy : BoundedBy U bound
  integrable : IntegrableOn (fun r => r ^ 2 * |U r|) (Ioi core)

namespace LongTail

variable (L : LongTail)

/-- The coefficient `U - k²` of the radial equation. -/
def coeff (k r : ℝ) : ℝ := L.U r - k ^ 2

lemma coeff_boundedBy (k : ℝ) : BoundedBy (L.coeff k) (L.bound + k ^ 2) :=
  ⟨L.boundedBy.meas.sub_const _, fun r => (abs_sub _ _).trans
    (add_le_add (L.boundedBy.abs_le r) (abs_of_nonneg (sq_nonneg k)).le)⟩

/-- The radial wave at wave number `k`: zero at the core, with slope `1` there. -/
noncomputable def u (k : ℝ) : ℝ → ℝ := wave (L.coeff k) L.core

/-- Slope of the radial wave. -/
noncomputable def p (k : ℝ) : ℝ → ℝ := waveSlope (L.coeff k) L.core

lemma isRadialWave (k : ℝ) : IsRadialWave (L.coeff k) (L.u k) (L.p k) :=
  isRadialWave_wave (L.coeff_boundedBy k) L.core

@[simp] lemma u_core (k : ℝ) : L.u k L.core = 0 := wave_self _ _

@[simp] lemma p_core (k : ℝ) : L.p k L.core = 1 := waveSlope_self (L.coeff_boundedBy k) _

/-- The potential cut off at the radius `R`. -/
noncomputable def cut (R : ℝ) (hR : L.core ≤ R) : ShortRange where
  U := fun r => if r ≤ R then L.U r else 0
  core := L.core
  range := R
  bound := L.bound
  core_nonneg := L.core_nonneg
  core_le := hR
  boundedBy := ⟨Measurable.ite measurableSet_Iic L.boundedBy.meas measurable_const, fun r => by
    split_ifs
    · exact L.boundedBy.abs_le r
    · rw [abs_zero]; exact L.boundedBy.nonneg⟩
  eq_zero r hr := by simp [not_le.2 hr]

/-- Up to the cut the waves are the same. -/
lemma u_eq_cut {R : ℝ} (hR : L.core ≤ R) (k : ℝ) {r : ℝ} (hr : r ∈ Icc L.core R) :
    L.u k r = (L.cut R hR).u k r ∧ L.p k r = (L.cut R hR).p k r := by
  refine (L.isRadialWave k).eqOn_of_initial ((L.cut R hR).isRadialWave k) (L.coeff_boundedBy k)
    ((L.cut R hR).coeff_boundedBy k) (a := L.core) (b := R) (fun s hs => ?_) ?_ ?_ hr
  · simp [coeff, ShortRange.coeff, cut, hs.2]
  · rw [u_core]; exact ((L.cut R hR).u_core k).symm
  · rw [p_core]; exact ((L.cut R hR).p_core k).symm

/-- The factor of `sin(kr)/k` in the wave at the distance `r`. -/
noncomputable def sinFactor (k r : ℝ) : ℝ :=
  L.p k r * Real.cos (k * r) + k * Real.sin (k * r) * L.u k r

/-- The factor of `cos(kr)` in the wave at the distance `r`. -/
noncomputable def cosFactor (k r : ℝ) : ℝ :=
  L.u k r * Real.cos (k * r) - L.p k r * sinOver k r

/-- `u = 𝒜 sin(kr)/k + ℬ cos(kr)`. -/
theorem u_eq_factors (k r : ℝ) :
    L.u k r = L.sinFactor k r * sinOver k r + L.cosFactor k r * Real.cos (k * r) := by
  rw [sinFactor, cosFactor]
  have h := mul_sinOver k r
  have h2 := Real.sin_sq_add_cos_sq (k * r)
  linear_combination (-(L.u k r)) * h2 - Real.sin (k * r) * L.u k r * h

/-- `u' = 𝒜 cos(kr) - ℬ k sin(kr)`. -/
theorem p_eq_factors (k r : ℝ) :
    L.p k r = L.sinFactor k r * Real.cos (k * r) - L.cosFactor k r * (k * Real.sin (k * r)) := by
  rw [sinFactor, cosFactor]
  have h := mul_sinOver k r
  have h2 := Real.sin_sq_add_cos_sq (k * r)
  linear_combination (-(L.p k r)) * h2 - Real.sin (k * r) * L.p k r * h

lemma continuous_u (k : ℝ) : Continuous (L.u k) := (L.isRadialWave k).continuous

lemma continuous_p (k : ℝ) : Continuous (L.p k) :=
  (L.isRadialWave k).continuous_slope (L.coeff_boundedBy k)

lemma continuous_sinFactor (k : ℝ) : Continuous (L.sinFactor k) := by
  have h1 := L.continuous_u k
  have h2 := L.continuous_p k
  unfold sinFactor
  fun_prop

lemma continuous_cosFactor (k : ℝ) : Continuous (L.cosFactor k) := by
  have h1 := L.continuous_u k
  have h2 := L.continuous_p k
  have h3 := continuous_sinOver k
  unfold cosFactor
  fun_prop

lemma intervalIntegrable_mul {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun s => f s * L.U s) volume a b := by
  simpa only [mul_comm] using L.boundedBy.intervalIntegrable_mul hf a b

/-- The first factor changes by `∫ cos(ks) U u ds`. -/
theorem sinFactor_sub (k a b : ℝ) : L.sinFactor k b - L.sinFactor k a =
    ∫ s in a..b, Real.cos (k * s) * L.u k s * L.U s := by
  have hu := L.continuous_u k
  have hp := L.continuous_p k
  have h1 := (L.isRadialWave k).integral_mul_radial (L.coeff_boundedBy k)
    (hasDerivAt_cos_mul k) (by fun_prop) a b
  have h2 : ∫ s in a..b, (k * (k * Real.cos (k * s)) * L.u k s + k * Real.sin (k * s) * L.p k s) =
      k * Real.sin (k * b) * L.u k b - k * Real.sin (k * a) * L.u k a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => k * Real.sin (k * s) * L.u k s) (fun s _ => ?_)
      ((by fun_prop : Continuous fun s =>
        k * (k * Real.cos (k * s)) * L.u k s + k * Real.sin (k * s) * L.p k s).intervalIntegrable _ _)
    have h3 := (((hasDerivAt_id s).const_mul k).sin.const_mul k).mul ((L.isRadialWave k).hasDerivAt s)
    refine h3.congr_deriv ?_
    simp only [id, mul_one]
    ring
  have i1 := L.intervalIntegrable_mul (f := fun s => Real.cos (k * s) * L.u k s) (by fun_prop) a b
  have i2 : IntervalIntegrable (fun s => k ^ 2 * (Real.cos (k * s) * L.u k s)) volume a b :=
    (by fun_prop : Continuous fun s => k ^ 2 * (Real.cos (k * s) * L.u k s)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => -(k * Real.sin (k * s)) * L.p k s) volume a b :=
    (by fun_prop : Continuous fun s => -(k * Real.sin (k * s)) * L.p k s).intervalIntegrable _ _
  have e1 : ∫ s in a..b, Real.cos (k * s) * (L.coeff k s * L.u k s) =
      (∫ s in a..b, Real.cos (k * s) * L.u k s * L.U s) -
        ∫ s in a..b, k ^ 2 * (Real.cos (k * s) * L.u k s) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [coeff]; ring
  have e2 : ∫ s in a..b, (k * (k * Real.cos (k * s)) * L.u k s + k * Real.sin (k * s) * L.p k s) =
      (∫ s in a..b, k ^ 2 * (Real.cos (k * s) * L.u k s)) -
        ∫ s in a..b, -(k * Real.sin (k * s)) * L.p k s := by
    rw [← intervalIntegral.integral_sub i2 i3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [sinFactor, sinFactor]
  linear_combination -h2 + e2 - h1 + e1

/-- The second factor changes by `-∫ sin(ks)/k U u ds`. -/
theorem cosFactor_sub (k a b : ℝ) : L.cosFactor k b - L.cosFactor k a =
    -∫ s in a..b, sinOver k s * L.u k s * L.U s := by
  have hu := L.continuous_u k
  have hp := L.continuous_p k
  have hs := continuous_sinOver k
  have h1 := (L.isRadialWave k).integral_mul_radial (L.coeff_boundedBy k)
    (hasDerivAt_sinOver k) (by fun_prop) a b
  have h2 : ∫ s in a..b, (Real.cos (k * s) * L.p k s - k * Real.sin (k * s) * L.u k s) =
      L.u k b * Real.cos (k * b) - L.u k a * Real.cos (k * a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => L.u k s * Real.cos (k * s)) (fun s _ => ?_)
      ((by fun_prop : Continuous fun s =>
        Real.cos (k * s) * L.p k s - k * Real.sin (k * s) * L.u k s).intervalIntegrable _ _)
    refine (((L.isRadialWave k).hasDerivAt s).mul (hasDerivAt_cos_mul k s)).congr_deriv ?_
    ring
  have i1 := L.intervalIntegrable_mul (f := fun s => sinOver k s * L.u k s) (by fun_prop) a b
  have i2 : IntervalIntegrable (fun s => k * Real.sin (k * s) * L.u k s) volume a b :=
    (by fun_prop : Continuous fun s => k * Real.sin (k * s) * L.u k s).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s => Real.cos (k * s) * L.p k s) volume a b :=
    (by fun_prop : Continuous fun s => Real.cos (k * s) * L.p k s).intervalIntegrable _ _
  have e1 : ∫ s in a..b, sinOver k s * (L.coeff k s * L.u k s) =
      (∫ s in a..b, sinOver k s * L.u k s * L.U s) -
        ∫ s in a..b, k * Real.sin (k * s) * L.u k s := by
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [coeff, ← mul_sinOver]; ring
  have e2 := intervalIntegral.integral_sub i3 i2
  rw [cosFactor, cosFactor]
  linear_combination -h2 + e2 + h1 - e1

/-! ## C. The factors far away -/

/-- The weight `(1 + r)²|U|`, which bounds all changes of the factors. -/
noncomputable def weight (r : ℝ) : ℝ := (1 + r) ^ 2 * |L.U r|

lemma weight_nonneg (r : ℝ) : 0 ≤ L.weight r := by unfold weight; positivity

lemma measurable_weight : Measurable L.weight := by
  have := L.boundedBy.meas
  unfold weight
  fun_prop

lemma integrableOn_weight : IntegrableOn L.weight (Ioi L.core) := by
  have h1 : IntegrableOn (fun r => 4 * (r ^ 2 * |L.U r|)) (Ioi L.core) := L.integrable.const_mul 4
  have h2 : IntegrableOn (fun r => (Icc 0 1).indicator (fun _ => 4 * L.bound) r) (Ioi L.core) := by
    refine Integrable.integrableOn ?_
    exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (h2.add h1).mono' L.measurable_weight.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := L.core_nonneg.trans (le_of_lt hr)
  have hU := abs_nonneg (L.U r)
  rw [Real.norm_of_nonneg (L.weight_nonneg r), Pi.add_apply, weight]
  by_cases h : r ≤ 1
  · rw [indicator_of_mem (⟨hr0, h⟩ : r ∈ Icc (0 : ℝ) 1)]
    have h3 := L.boundedBy.abs_le r
    have h4 : (1 + r) ^ 2 ≤ 4 := by nlinarith
    have h5 := mul_le_mul h4 h3 hU (by norm_num)
    have : 0 ≤ 4 * (r ^ 2 * |L.U r|) := by positivity
    linarith
  · rw [indicator_of_notMem (fun h3 : r ∈ Icc (0 : ℝ) 1 => h h3.2), zero_add, ← mul_assoc]
    push Not at h
    refine mul_le_mul_of_nonneg_right ?_ hU
    nlinarith

/-- What is left of the weight beyond `R`. -/
noncomputable def tail (R : ℝ) : ℝ := ∫ r in Ioi R, L.weight r

lemma tail_nonneg (R : ℝ) : 0 ≤ L.tail R := integral_nonneg fun r => L.weight_nonneg r

lemma integrableOn_weight_of_le {R : ℝ} (hR : L.core ≤ R) : IntegrableOn L.weight (Ioi R) :=
  L.integrableOn_weight.mono_set (Ioi_subset_Ioi hR)

lemma integral_weight_le {a b : ℝ} (ha : L.core ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, L.weight s ≤ L.tail a := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set (L.integrableOn_weight_of_le ha) (ae_of_all _ L.weight_nonneg)
    (ae_of_all _ fun x hx => hx.1)

lemma tendsto_tail : Tendsto L.tail atTop (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi L.core L.integrableOn_weight tendsto_id
  have h2 : Tendsto (fun R => (∫ r in Ioi L.core, L.weight r) - ∫ r in L.core..R, L.weight r) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ r in Ioi L.core, L.weight r)).sub h1
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop L.core] with R hR
  have h3 := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (L.integrableOn_weight.mono_set (Ioc_subset_Ioi_self : Ioc L.core R ⊆ _))
    (L.integrableOn_weight_of_le hR)
  rw [Ioc_union_Ioi_eq_Ioi hR, ← intervalIntegral.integral_of_le hR] at h3
  rw [tail]
  linarith

/-- The size of the two factors together. -/
noncomputable def size (k r : ℝ) : ℝ := |L.sinFactor k r| + |L.cosFactor k r|

lemma size_nonneg (k r : ℝ) : 0 ≤ L.size k r := by unfold size; positivity

lemma continuous_size (k : ℝ) : Continuous (L.size k) :=
  (L.continuous_sinFactor k).abs.add (L.continuous_cosFactor k).abs

lemma abs_u_le (k : ℝ) {r : ℝ} (hr : 0 ≤ r) : |L.u k r| ≤ (1 + r) * L.size k r := by
  rw [L.u_eq_factors k r]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, size]
  have h1 := abs_sinOver_le k r
  rw [abs_of_nonneg hr] at h1
  have h2 := Real.abs_cos_le_one (k * r)
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (L.sinFactor k r))
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (L.cosFactor k r))
  nlinarith [abs_nonneg (L.sinFactor k r), abs_nonneg (L.cosFactor k r),
    mul_nonneg hr (abs_nonneg (L.cosFactor k r))]

/-- The integrands of the two changes, together. -/
lemma abs_integrands_le (k : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |Real.cos (k * r) * L.u k r * L.U r| ≤ L.weight r * L.size k r ∧
      |sinOver k r * L.u k r * L.U r| ≤ L.weight r * L.size k r ∧
      |Real.cos (k * r) * L.u k r * L.U r| + |sinOver k r * L.u k r * L.U r| ≤
        L.weight r * L.size k r := by
  have h1 := abs_sinOver_le k r
  rw [abs_of_nonneg hr] at h1
  have h2 := Real.abs_cos_le_one (k * r)
  have h3 := L.abs_u_le k hr
  have h4 : |Real.cos (k * r) * L.u k r * L.U r| + |sinOver k r * L.u k r * L.U r| ≤
      L.weight r * L.size k r := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, ← add_mul, ← add_mul, weight]
    have h5 : |Real.cos (k * r)| + |sinOver k r| ≤ 1 + r := add_le_add h2 h1
    have h6 := mul_le_mul h5 h3 (abs_nonneg _) (by linarith)
    have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (L.U r))
    refine h7.trans (le_of_eq ?_)
    ring
  have h5 := abs_nonneg (Real.cos (k * r) * L.u k r * L.U r)
  have h6 := abs_nonneg (sinOver k r * L.u k r * L.U r)
  exact ⟨by linarith, by linarith, h4⟩

lemma intervalIntegrable_weight_mul {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun s => L.weight s * f s) volume a b := by
  have h := L.boundedBy.meas
  have h1 : IntervalIntegrable (fun s => ((1 + s) ^ 2 * f s) * |L.U s|) volume a b := by
    have h2 : BoundedBy (fun s => |L.U s|) L.bound :=
      ⟨(continuous_abs.measurable.comp h), fun r => by rw [abs_abs]; exact L.boundedBy.abs_le r⟩
    refine (h2.intervalIntegrable_mul (f := fun s => (1 + s) ^ 2 * f s) (by fun_prop) a b).congr
      fun s _ => ?_
    ring
  refine h1.congr fun s _ => ?_
  simp only [weight]; ring

/-- The factors change by at most `∫ weight · size`. -/
lemma abs_factor_sub_le (k : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |L.sinFactor k b - L.sinFactor k a| + |L.cosFactor k b - L.cosFactor k a| ≤
      ∫ s in a..b, L.weight s * L.size k s := by
  have hu := L.continuous_u k
  have hs := continuous_sinOver k
  have i1 := L.intervalIntegrable_mul (f := fun s => Real.cos (k * s) * L.u k s) (by fun_prop) a b
  have i2 := L.intervalIntegrable_mul (f := fun s => sinOver k s * L.u k s) (by fun_prop) a b
  rw [L.sinFactor_sub, L.cosFactor_sub, abs_neg]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s => Real.cos (k * s) * L.u k s * L.U s) hab
  have h2 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s => sinOver k s * L.u k s * L.U s) hab
  refine (add_le_add h1 h2).trans ?_
  rw [← intervalIntegral.integral_add i1.abs i2.abs]
  exact intervalIntegral.integral_mono_on hab (i1.abs.add i2.abs)
    (L.intervalIntegrable_weight_mul (L.continuous_size k) a b)
    fun s hs => (L.abs_integrands_le k (ha.trans hs.1)).2.2

/-- Beyond a radius with a small tail the factors at most double. -/
lemma size_le_two_mul (k : ℝ) {R r : ℝ} (hR : L.core ≤ R) (hT : L.tail R ≤ 1 / 2) (hr : R ≤ r) :
    L.size k r ≤ 2 * L.size k R := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hr)
    (L.continuous_size k).continuousOn
  have h0 : 0 ≤ R := L.core_nonneg.trans hR
  have h1 := L.abs_factor_sub_le k h0 hx.1
  have h2 : ∫ s in R..x, L.weight s * L.size k s ≤ (∫ s in R..x, L.weight s) * L.size k x := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hx.1
      (L.intervalIntegrable_weight_mul (L.continuous_size k) _ _)
      (L.intervalIntegrable_weight_mul continuous_const _ _) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (hmax ⟨hs.1, hs.2.trans hx.2⟩) (L.weight_nonneg s)
  have h3 := (L.integral_weight_le hR hx.1).trans hT
  have h4 := mul_le_mul_of_nonneg_right h3 (L.size_nonneg k x)
  have h5 := abs_sub_abs_le_abs_sub (L.sinFactor k x) (L.sinFactor k R)
  have h6 := abs_sub_abs_le_abs_sub (L.cosFactor k x) (L.cosFactor k R)
  have h7 : L.size k x ≤ 2 * L.size k R := by
    simp only [size] at h1 h2 h4 ⊢
    linarith
  exact (hmax (right_mem_Icc.2 hr)).trans h7

lemma exists_small_tail {ε : ℝ} (hε : 0 < ε) : ∃ R, L.core ≤ R ∧ ∀ r, R ≤ r → L.tail r ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (L.tendsto_tail.eventually (Iic_mem_nhds hε))
  exact ⟨max R L.core, le_max_right _ _, fun r hr => hR r ((le_max_left _ _).trans hr)⟩

/-- **The two factors are bounded**, with one bound for all wave numbers up to `κ`. -/
theorem exists_factor_bound (κ : ℝ) : ∃ K, 0 ≤ K ∧ ∀ k, |k| ≤ κ → ∀ r, L.core ≤ r →
    L.size k r ≤ K := by
  obtain ⟨R, hR, hT⟩ := L.exists_small_tail (ε := 1 / 2) (by norm_num)
  have hR0 : 0 ≤ R := L.core_nonneg.trans hR
  set M := L.bound + κ ^ 2 with hM
  set D := Real.exp ((1 + M) * (R - L.core)) with hD
  -- up to `R`, by the growth of the wave
  have h1 : ∀ k, |k| ≤ κ → ∀ r ∈ Icc L.core R, L.size k r ≤ (2 + κ + R) * D := fun k hk r hr => by
    have hk2 : k ^ 2 ≤ κ ^ 2 := by rw [← sq_abs k]; gcongr
    have hκ : 0 ≤ κ := (abs_nonneg k).trans hk
    have hb : BoundedBy (L.coeff k) M := ⟨(L.coeff_boundedBy k).meas, fun s =>
      ((L.coeff_boundedBy k).abs_le s).trans (by rw [hM]; linarith)⟩
    have hM0 := hb.nonneg
    have hr0 : 0 ≤ r := L.core_nonneg.trans hr.1
    have h2 := abs_add_abs_le (d := L.u k) (e := L.p k) (ε := 0) (M := M) (a := L.core) (b := R)
      (L.isRadialWave k).hasDerivAt (L.continuous_p k) hM0 le_rfl (fun x hx => by
        rw [(L.isRadialWave k).slope_sub, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ fun s _ => ?_)
          ((((L.continuous_u k).abs.const_mul M).add continuous_const).intervalIntegrable _ _)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
        exact mul_le_mul_of_nonneg_right (hb.abs_le s) (abs_nonneg _)) hr
    rw [u_core, p_core, abs_zero, abs_one, zero_mul, zero_add, add_zero, one_mul] at h2
    have h3 : Real.exp ((1 + M) * (r - L.core)) ≤ D := by
      rw [hD]; gcongr; exact hr.2
    have h4 := h2.trans h3
    have hu := abs_nonneg (L.u k r)
    have hp := abs_nonneg (L.p k r)
    have h5 := abs_sinOver_le k r
    rw [abs_of_nonneg hr0] at h5
    have c1 : |L.sinFactor k r| ≤ |L.p k r| + κ * |L.u k r| := by
      rw [sinFactor]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      refine add_le_add (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)) ?_
      refine mul_le_mul_of_nonneg_right ?_ hu
      calc |k| * |Real.sin (k * r)| ≤ κ * 1 :=
            mul_le_mul hk (Real.abs_sin_le_one _) (abs_nonneg _) hκ
        _ = κ := mul_one _
    have c2 : |L.cosFactor k r| ≤ |L.u k r| + R * |L.p k r| := by
      rw [cosFactor]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, mul_comm R]
      exact add_le_add (mul_le_of_le_one_right hu (Real.abs_cos_le_one _))
        (mul_le_mul_of_nonneg_left (h5.trans hr.2) hp)
    have hD0 : 0 ≤ D := (Real.exp_pos _).le
    have c3 : |L.u k r| ≤ D := by linarith
    have c4 : |L.p k r| ≤ D := by linarith
    calc L.size k r ≤ (|L.p k r| + κ * |L.u k r|) + (|L.u k r| + R * |L.p k r|) := add_le_add c1 c2
      _ ≤ (D + κ * D) + (D + R * D) := by gcongr
      _ = _ := by ring
  rcases lt_or_ge κ 0 with hκ | hκ
  · exact ⟨0, le_rfl, fun k hk => absurd ((abs_nonneg k).trans hk) (not_le.2 hκ)⟩
  refine ⟨2 * ((2 + κ + R) * D), by positivity, fun k hk r hr => ?_⟩
  have hK : 0 ≤ (2 + κ + R) * D := by positivity
  rcases le_total r R with h | h
  · linarith [h1 k hk r ⟨hr, h⟩]
  · exact (L.size_le_two_mul k hR (hT R le_rfl) h).trans
      (mul_le_mul_of_nonneg_left (h1 k hk R (right_mem_Icc.2 hR)) two_pos.le)

/-! ## D. The outer wave -/

lemma integrableOn_integrands (k : ℝ) :
    IntegrableOn (fun s => Real.cos (k * s) * L.u k s * L.U s) (Ioi L.core) ∧
      IntegrableOn (fun s => sinOver k s * L.u k s * L.U s) (Ioi L.core) := by
  obtain ⟨K, hK0, hK⟩ := L.exists_factor_bound |k|
  have hu := (L.continuous_u k).measurable
  have hU := L.boundedBy.meas
  have hs := (continuous_sinOver k).measurable
  have hb : ∀ s ∈ Ioi L.core, L.weight s * L.size k s ≤ K * L.weight s := fun s hs => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hK k le_rfl s (le_of_lt hs)) (L.weight_nonneg s)
  constructor
  · refine (L.integrableOn_weight.const_mul K).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (L.abs_integrands_le k (L.core_nonneg.trans (le_of_lt hs))).1.trans (hb s hs)
  · refine (L.integrableOn_weight.const_mul K).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (L.abs_integrands_le k (L.core_nonneg.trans (le_of_lt hs))).2.1.trans (hb s hs)

/-- The factor of `sin(kr)/k` far away. -/
noncomputable def outerSin (k : ℝ) : ℝ :=
  Real.cos (k * L.core) + ∫ s in Ioi L.core, Real.cos (k * s) * L.u k s * L.U s

/-- The factor of `cos(kr)` far away. -/
noncomputable def outerCos (k : ℝ) : ℝ :=
  -sinOver k L.core - ∫ s in Ioi L.core, sinOver k s * L.u k s * L.U s

lemma sinFactor_core (k : ℝ) : L.sinFactor k L.core = Real.cos (k * L.core) := by simp [sinFactor]

lemma cosFactor_core (k : ℝ) : L.cosFactor k L.core = -sinOver k L.core := by simp [cosFactor]

lemma tendsto_sinFactor (k : ℝ) : Tendsto (L.sinFactor k) atTop (𝓝 (L.outerSin k)) := by
  have h := intervalIntegral_tendsto_integral_Ioi L.core (L.integrableOn_integrands k).1 tendsto_id
  have h1 := h.const_add (Real.cos (k * L.core))
  refine h1.congr fun r => ?_
  rw [id, ← L.sinFactor_sub, sinFactor_core]
  ring

lemma tendsto_cosFactor (k : ℝ) : Tendsto (L.cosFactor k) atTop (𝓝 (L.outerCos k)) := by
  have h := intervalIntegral_tendsto_integral_Ioi L.core (L.integrableOn_integrands k).2 tendsto_id
  have h1 := h.const_sub (-sinOver k L.core)
  refine h1.congr fun r => ?_
  have h2 := L.cosFactor_sub k L.core r
  rw [cosFactor_core] at h2
  rw [id]
  linarith

/-- How far the factors at `r` are from their limits. -/
theorem abs_factor_sub_outer_le {k K : ℝ} (hK : ∀ r, L.core ≤ r → L.size k r ≤ K) {r : ℝ}
    (hr : L.core ≤ r) :
    |L.outerSin k - L.sinFactor k r| + |L.outerCos k - L.cosFactor k r| ≤ K * L.tail r := by
  have hK0 : 0 ≤ K := (L.size_nonneg k r).trans (hK r hr)
  have h1 : Tendsto (fun R => |L.sinFactor k R - L.sinFactor k r| +
      |L.cosFactor k R - L.cosFactor k r|) atTop
      (𝓝 (|L.outerSin k - L.sinFactor k r| + |L.outerCos k - L.cosFactor k r|)) :=
    ((L.tendsto_sinFactor k).sub_const _).abs.add ((L.tendsto_cosFactor k).sub_const _).abs
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  refine (L.abs_factor_sub_le k (L.core_nonneg.trans hr) hR).trans ?_
  have h2 : ∫ s in r..R, L.weight s * L.size k s ≤ ∫ s in r..R, L.weight s * K :=
    intervalIntegral.integral_mono_on hR
      (L.intervalIntegrable_weight_mul (L.continuous_size k) _ _)
      (L.intervalIntegrable_weight_mul continuous_const _ _) fun s hs =>
        mul_le_mul_of_nonneg_left (hK s (hr.trans hs.1)) (L.weight_nonneg s)
  rw [intervalIntegral.integral_mul_const] at h2
  have h3 := mul_le_mul_of_nonneg_right (L.integral_weight_le hr hR) hK0
  linarith

/-- `r` times the tail also goes to zero: this is where `∫ r²|U|` is needed. -/
lemma tendsto_factor_mul (k : ℝ) :
    Tendsto (fun r => (L.sinFactor k r - L.outerSin k) * r) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := L.exists_factor_bound |k|
  have hK' : ∀ r, L.core ≤ r → L.size k r ≤ K := hK k le_rfl
  have hi := (L.integrableOn_integrands k).1
  -- `r|U||u| ≤ K weight`
  refine squeeze_zero_norm' (a := fun r => K * L.tail r) ?_ (by
    simpa using L.tendsto_tail.const_mul K)
  filter_upwards [eventually_ge_atTop (max L.core 0)] with r hr
  have hrc : L.core ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have e : L.outerSin k - L.sinFactor k r =
      ∫ s in Ioi r, Real.cos (k * s) * L.u k s * L.U s := by
    have h1 := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (Ioc_subset_Ioi_self : Ioc L.core r ⊆ _)) (hi.mono_set (Ioi_subset_Ioi hrc))
    rw [Ioc_union_Ioi_eq_Ioi hrc, ← intervalIntegral.integral_of_le hrc, ← L.sinFactor_sub,
      sinFactor_core] at h1
    rw [outerSin, h1]
    ring
  rw [← neg_sub, e, neg_mul, norm_neg, ← integral_mul_const, tail, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L.integrableOn_weight_of_le hrc).const_mul K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hrs : r < s := hs
  have hs0 : 0 ≤ s := hr0.trans hrs.le
  have h1 := L.abs_u_le k hs0
  have h2 := mul_le_mul_of_nonneg_left (hK' s (hrc.trans hrs.le)) (by linarith : 0 ≤ 1 + s)
  have h3 := Real.abs_cos_le_one (k * s)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg hr0, weight]
  have hU := abs_nonneg (L.U s)
  calc |Real.cos (k * s)| * |L.u k s| * |L.U s| * r
      ≤ 1 * ((1 + s) * K) * |L.U s| * (1 + s) := by
        have := h1.trans h2
        gcongr
        linarith
    _ = K * ((1 + s) ^ 2 * |L.U s|) := by ring

/-- **Far away the wave is the free one**: `u - (𝒜 sin(kr)/k + ℬ cos(kr)) → 0`. -/
theorem tendsto_u_sub_outer (k : ℝ) :
    Tendsto (fun r => L.u k r - (L.outerSin k * sinOver k r + L.outerCos k * Real.cos (k * r)))
      atTop (𝓝 0) := by
  have h1 := L.tendsto_factor_mul k
  have h2 : Tendsto (fun r => L.cosFactor k r - L.outerCos k) atTop (𝓝 0) := by
    simpa using (L.tendsto_cosFactor k).sub_const (L.outerCos k)
  refine squeeze_zero_norm (a := fun r => |(L.sinFactor k r - L.outerSin k) * r| +
    |L.cosFactor k r - L.outerCos k|) (fun r => ?_) (by simpa using h1.abs.add h2.abs)
  rw [L.u_eq_factors k r, Real.norm_eq_abs,
    show L.sinFactor k r * sinOver k r + L.cosFactor k r * Real.cos (k * r) -
      (L.outerSin k * sinOver k r + L.outerCos k * Real.cos (k * r)) =
      (L.sinFactor k r - L.outerSin k) * sinOver k r +
        (L.cosFactor k r - L.outerCos k) * Real.cos (k * r) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_sinOver_le k r) (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- **The outer wave is never zero**: the two factors do not vanish together. -/
theorem outer_ne_zero (k : ℝ) : L.outerSin k ≠ 0 ∨ L.outerCos k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR, hT⟩ := L.exists_small_tail (ε := 1 / 2) (by norm_num)
  obtain ⟨K, hK0, hK⟩ := L.exists_factor_bound |k|
  -- the bound halves again and again
  have h1 : ∀ n : ℕ, ∀ r, R ≤ r → L.size k r ≤ K / 2 ^ n := by
    intro n
    induction n with
    | zero => intro r hr; simpa using hK k le_rfl r (hR.trans hr)
    | succ n ih =>
      intro r hr
      have hrc := hR.trans hr
      have h2 : Tendsto (fun x => |L.sinFactor k x - L.sinFactor k r| +
          |L.cosFactor k x - L.cosFactor k r|) atTop (𝓝 (L.size k r)) := by
        have := ((L.tendsto_sinFactor k).sub_const (L.sinFactor k r)).abs.add
          ((L.tendsto_cosFactor k).sub_const (L.cosFactor k r)).abs
        rwa [hcon.1, hcon.2, zero_sub, zero_sub, abs_neg, abs_neg] at this
      refine le_of_tendsto h2 ?_
      filter_upwards [eventually_ge_atTop r] with x hx
      refine (L.abs_factor_sub_le k (L.core_nonneg.trans hrc) hx).trans ?_
      have h3 : ∫ s in r..x, L.weight s * L.size k s ≤ ∫ s in r..x, L.weight s * (K / 2 ^ n) :=
        intervalIntegral.integral_mono_on hx
          (L.intervalIntegrable_weight_mul (L.continuous_size k) _ _)
          (L.intervalIntegrable_weight_mul continuous_const _ _) fun s hs =>
            mul_le_mul_of_nonneg_left (ih s (hr.trans hs.1)) (L.weight_nonneg s)
      rw [intervalIntegral.integral_mul_const] at h3
      have h4 := mul_le_mul_of_nonneg_right ((L.integral_weight_le hrc hx).trans (hT r hr))
        (by positivity : 0 ≤ K / 2 ^ n)
      refine h3.trans (h4.trans (le_of_eq ?_))
      rw [pow_succ]; ring
  have h2 : L.size k R ≤ 0 := by
    have h3 : Tendsto (fun n : ℕ => K / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul K
      simpa [div_eq_mul_inv] using this
    exact ge_of_tendsto' h3 fun n => h1 n R le_rfl
  have h3 : L.sinFactor k R = 0 ∧ L.cosFactor k R = 0 := by
    have a := abs_nonneg (L.sinFactor k R)
    have b := abs_nonneg (L.cosFactor k R)
    rw [size] at h2
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  have h4 : L.u k R = 0 := by rw [L.u_eq_factors, h3.1, h3.2]; ring
  have h5 : L.p k R = 0 := by rw [L.p_eq_factors, h3.1, h3.2]; ring
  exact ((L.isRadialWave k).ne_zero_of_ne_zero (L.coeff_boundedBy k) (a := L.core)
    (Or.inr (by rw [p_core]; exact one_ne_zero)) R).elim (fun h => h h4) fun h => h h5

/-! ## E. Low energy -/

lemma sinFactor_eq_cut {R : ℝ} (hR : L.core ≤ R) (k : ℝ) :
    L.sinFactor k R = (L.cut R hR).cosPart k := by
  have h := L.u_eq_cut hR k (right_mem_Icc.2 hR)
  rw [sinFactor, ShortRange.cosPart, h.1, h.2]
  simp only [cut]
  ring

lemma continuous_factor_left {R : ℝ} (hR : L.core ≤ R) :
    (Continuous fun k => L.sinFactor k R) ∧ Continuous fun k => L.cosFactor k R := by
  constructor
  · simp only [L.sinFactor_eq_cut hR]
    exact (L.cut R hR).continuous_cosPart
  · have h1 := (L.cut R hR).continuous_u_p (r := R) hR
    have h2 := continuous_sinOver_left R
    have e : (fun k => L.cosFactor k R) = fun k =>
        (L.cut R hR).u k R * Real.cos (k * R) - (L.cut R hR).p k R * sinOver k R := by
      funext k
      have h := L.u_eq_cut hR k (right_mem_Icc.2 hR)
      rw [cosFactor, h.1, h.2]
    rw [e]
    exact (h1.1.mul (by fun_prop)).sub (h1.2.mul h2)

/-- **The two factors far away are continuous in the wave number.** -/
theorem continuous_outer : Continuous L.outerSin ∧ Continuous L.outerCos := by
  have key : ∀ κ : ℝ, (TendstoUniformlyOn (fun R k => L.sinFactor k R) L.outerSin atTop
      (Metric.closedBall 0 κ)) ∧ TendstoUniformlyOn (fun R k => L.cosFactor k R) L.outerCos atTop
      (Metric.closedBall 0 κ) := fun κ => by
    obtain ⟨K, hK0, hK⟩ := L.exists_factor_bound κ
    have h1 : Tendsto (fun R => K * L.tail R) atTop (𝓝 0) := by
      simpa using L.tendsto_tail.const_mul K
    constructor <;>
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop L.core] with R hR hRc k hk
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hk
      have h2 := L.abs_factor_sub_outer_le (hK k hk) hRc
      have a := abs_nonneg (L.outerSin k - L.sinFactor k R)
      have b := abs_nonneg (L.outerCos k - L.cosFactor k R)
      rw [Real.dist_eq]
      linarith
  have nb : ∀ k : ℝ, Metric.closedBall (0 : ℝ) (|k| + 1) ∈ 𝓝 k := fun k =>
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)) Metric.ball_subset_closedBall
  constructor <;> refine continuous_iff_continuousAt.2 fun k => ?_
  · refine ((key (|k| + 1)).1.continuousOn (Eventually.frequently ?_)).continuousAt (nb k)
    filter_upwards [eventually_ge_atTop L.core] with R hR
    exact (L.continuous_factor_left hR).1.continuousOn
  · refine ((key (|k| + 1)).2.continuousOn (Eventually.frequently ?_)).continuousAt (nb k)
    filter_upwards [eventually_ge_atTop L.core] with R hR
    exact (L.continuous_factor_left hR).2.continuousOn

/-- **The scattering length** of a potential with a tail. It is meaningful when `L.outerSin 0 ≠ 0`,
that is, away from a resonance. -/
noncomputable def scatteringLength : ℝ := -(L.outerCos 0 / L.outerSin 0)

/-- `α a = c + ∫ s U u ds` with `α = 1 + ∫ U u ds`, both integrals over all distances. -/
theorem slope_mul_scatteringLength (h : L.outerSin 0 ≠ 0) :
    L.outerSin 0 * L.scatteringLength =
      L.core + ∫ s in Ioi L.core, s * L.u 0 s * L.U s := by
  rw [scatteringLength, mul_neg, mul_div_cancel₀ _ h, outerCos]
  simp only [sinOver_zero]
  ring

/-- **The zero-energy wave approaches a straight line that crosses zero at `a`.** -/
theorem tendsto_u_zero_sub (h : L.outerSin 0 ≠ 0) :
    Tendsto (fun r => L.u 0 r - L.outerSin 0 * (r - L.scatteringLength)) atTop (𝓝 0) := by
  refine (L.tendsto_u_sub_outer 0).congr fun r => ?_
  rw [sinOver_zero, zero_mul, Real.cos_zero, scatteringLength]
  field_simp
  ring

/-- A straight line that goes to zero is zero. -/
lemma line_eq_zero {a b : ℝ} (h : Tendsto (fun r : ℝ => a * r + b) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 := by
  have h1 : Tendsto (fun r : ℝ => a * (r + 1) + b) atTop (𝓝 0) :=
    h.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h2 := h1.sub h
  have ha : a = 0 := by
    refine tendsto_nhds_unique (f := fun _ : ℝ => a) (l := atTop) tendsto_const_nhds ?_
    simpa using h2.congr fun r => (by ring : a * (r + 1) + b - (a * r + b) = a)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  exact tendsto_nhds_unique (f := fun _ : ℝ => b) (l := atTop) tendsto_const_nhds (by simpa using h)

/-- **The scattering length is unique**: if a zero-energy wave that vanishes at the core approaches
`C(r - b)` with `C ≠ 0`, then `b = a`. -/
theorem eq_scatteringLength {v q : ℝ → ℝ} (h : IsRadialWave (L.coeff 0) v q) (h0 : v L.core = 0)
    {b C : ℝ} (hC : C ≠ 0) (hv : Tendsto (fun r => v r - C * (r - b)) atTop (𝓝 0)) :
    L.outerSin 0 ≠ 0 ∧ b = L.scatteringLength := by
  set N := q L.core with hN
  have hvu : ∀ r, v r = N * L.u 0 r := fun r => (h.eq_mul_wave (L.coeff_boundedBy 0) h0 r).1
  have h1 := ((L.tendsto_u_sub_outer 0).const_mul N).sub hv
  rw [mul_zero, sub_zero] at h1
  have h2 := line_eq_zero (a := C - N * L.outerSin 0) (b := -(N * L.outerCos 0) - C * b)
    (h1.congr fun r => by
      rw [hvu, sinOver_zero, zero_mul, Real.cos_zero]; ring)
  have h3 : N * L.outerSin 0 = C := by linarith [h2.1]
  have hα : L.outerSin 0 ≠ 0 := fun h => hC (by rw [← h3, h, mul_zero])
  have hN0 : N ≠ 0 := fun h => hC (by rw [← h3, h, zero_mul])
  refine ⟨hα, ?_⟩
  have h4 : N * (L.outerSin 0 * b + L.outerCos 0) = 0 := by
    linear_combination (-1) * h2.2 + b * h3
  have h5 := (mul_eq_zero.1 h4).resolve_left hN0
  rw [scatteringLength]
  field_simp
  linarith

lemma scatteringLength_cut {R : ℝ} (hR : L.core ≤ R) (h : L.sinFactor 0 R ≠ 0) :
    (L.cut R hR).scatteringLength = -(L.cosFactor 0 R / L.sinFactor 0 R) := by
  have h1 := L.u_eq_cut hR 0 (right_mem_Icc.2 hR)
  have e1 : L.sinFactor 0 R = L.p 0 R := by simp [sinFactor]
  have e2 : L.cosFactor 0 R = L.u 0 R - L.p 0 R * R := by simp [cosFactor]
  rw [e1] at h
  rw [ShortRange.scatteringLength, e1, e2]
  change R - (L.cut R hR).u 0 R / (L.cut R hR).p 0 R = _
  rw [← h1.1, ← h1.2]
  field_simp
  ring

/-- **Cutting off the tail is allowed**: the scattering lengths of the cut potentials, which have a
finite range, tend to the scattering length of the full one. -/
theorem tendsto_cut_scatteringLength (h : L.outerSin 0 ≠ 0) :
    Tendsto (fun R => (L.cut (max R L.core) (le_max_right _ _)).scatteringLength) atTop
      (𝓝 L.scatteringLength) := by
  have hm : Tendsto (fun R => max R L.core) atTop atTop :=
    tendsto_atTop_mono (fun R => le_max_left _ _) tendsto_id
  have h1 := (((L.tendsto_cosFactor 0).div (L.tendsto_sinFactor 0) h).neg).comp hm
  refine h1.congr' ?_
  filter_upwards [hm.eventually ((L.tendsto_sinFactor 0).eventually_ne h)] with R hR
  rw [L.scatteringLength_cut (le_max_right _ _) hR]
  rfl

/-- `𝒜 - ikℬ`, the factor between the wave and the one with a unit incoming plane wave. -/
noncomputable def jost (k : ℝ) : ℂ := L.outerSin k - Complex.I * (k * L.outerCos k)

lemma normSq_jost (k : ℝ) : ‖L.jost k‖ ^ 2 = L.outerSin k ^ 2 + (k * L.outerCos k) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [jost]; ring

lemma jost_ne_zero {k : ℝ} (hk : k ≠ 0) : L.jost k ≠ 0 := fun h => by
  have h1 := L.normSq_jost k
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  rcases L.outer_ne_zero k with h2 | h2
  · have : 0 < L.outerSin k ^ 2 := by positivity
    nlinarith [sq_nonneg (k * L.outerCos k)]
  · have h3 := mul_ne_zero hk h2
    have : 0 < (k * L.outerCos k) ^ 2 := by positivity
    nlinarith [sq_nonneg (L.outerSin k)]

/-- **The s-wave scattering amplitude** of a potential with a tail. -/
noncomputable def amplitude (k : ℝ) : ℂ := L.outerCos k / L.jost k

/-- Far away a multiple of the radial wave approaches `sin(kr)/k + f e^{ikr}`: the s-wave part of a
plane wave plus a scattered spherical wave. -/
theorem tendsto_amplitude_wave {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun r => (L.u k r : ℂ) / L.jost k - ((Real.sin (k * r) / k : ℝ) +
      L.amplitude k * Complex.exp (Complex.I * (k * r : ℝ)))) atTop (𝓝 0) := by
  have hj := L.jost_ne_zero hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h1 := ((Complex.continuous_ofReal.tendsto _).comp (L.tendsto_u_sub_outer k)).div_const
    (L.jost k)
  rw [Complex.ofReal_zero, zero_div] at h1
  refine h1.congr fun r => ?_
  have h6 : L.jost k = L.outerSin k - Complex.I * (k * L.outerCos k) := rfl
  rw [Function.comp_apply, sinOver_eq hk, mul_comm Complex.I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, amplitude]
  push_cast
  field_simp
  rw [h6]
  ring

/-- **Optical theorem** for the s-wave: `Im f = k |f|²`. -/
theorem im_amplitude {k : ℝ} (hk : k ≠ 0) : (L.amplitude k).im = k * ‖L.amplitude k‖ ^ 2 := by
  have hj : 0 < L.outerSin k ^ 2 + (k * L.outerCos k) ^ 2 := by
    rw [← normSq_jost]; have := norm_pos_iff.2 (L.jost_ne_zero hk); positivity
  have h1 : ‖L.amplitude k‖ ^ 2 =
      L.outerCos k ^ 2 / (L.outerSin k ^ 2 + (k * L.outerCos k) ^ 2) := by
    rw [amplitude, norm_div, div_pow, normSq_jost, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (L.amplitude k).im =
      L.outerCos k * (k * L.outerCos k) / (L.outerSin k ^ 2 + (k * L.outerCos k) ^ 2) := by
    rw [amplitude, Complex.div_im, ← Complex.sq_norm, normSq_jost]
    simp [jost]
    ring
  rw [h1, h2]
  field_simp

/-- **`f → -a`** as `k → 0`, tail or no tail. -/
theorem tendsto_amplitude (h : L.outerSin 0 ≠ 0) :
    Tendsto L.amplitude (𝓝 0) (𝓝 (-L.scatteringLength : ℝ)) := by
  have hj : L.jost 0 ≠ 0 := by
    simp only [jost, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
    exact_mod_cast h
  have h1 := L.continuous_outer
  have hc : ContinuousAt L.amplitude 0 := by
    have c1 : Continuous L.jost := by
      unfold jost
      have := h1.1
      have := h1.2
      fun_prop
    exact ((Complex.continuous_ofReal.comp h1.2).continuousAt).div c1.continuousAt hj
  have e : L.amplitude 0 = ((-L.scatteringLength : ℝ) : ℂ) := by
    rw [amplitude, jost, scatteringLength]
    push_cast
    simp
  rw [← e]
  exact hc

/-- Total s-wave cross-section `4π|f|²` of two distinguishable atoms. -/
noncomputable def crossSection (k : ℝ) : ℝ := 4 * Real.pi * ‖L.amplitude k‖ ^ 2

/-- **`σ → 4πa²`** as `k → 0`, tail or no tail. -/
theorem tendsto_crossSection (h : L.outerSin 0 ≠ 0) :
    Tendsto L.crossSection (𝓝 0) (𝓝 (4 * Real.pi * L.scatteringLength ^ 2)) := by
  have h1 := ((L.tendsto_amplitude h).norm.pow 2).const_mul (4 * Real.pi)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq] at h1
  exact h1

/-! ## F. A potential of finite range, and a `1/r⁶` tail -/

/-- A potential of finite range has a finite `∫ r²|U|`. -/
noncomputable def ofShortRange (S : ShortRange) : LongTail where
  U := S.U
  core := S.core
  bound := S.bound
  core_nonneg := S.core_nonneg
  boundedBy := S.boundedBy
  integrable := by
    have h1 : IntegrableOn (fun r => S.range ^ 2 * S.bound) (Ioc S.core S.range) :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun r => r ^ 2 * |S.U r|) (Ioc S.core S.range) := by
      have hU := S.boundedBy.meas
      refine h1.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 ≤ r := S.core_nonneg.trans hr.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      have := S.boundedBy.abs_le r
      have := hr.2
      gcongr
    refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
    have : S.range < r := by
      by_contra hcon
      exact hr.2 ⟨hr.1, not_lt.1 hcon⟩
    rw [S.eq_zero r this, abs_zero, mul_zero]

/-- For a potential of finite range this is the scattering length from before. -/
theorem scatteringLength_ofShortRange (S : ShortRange) (hp : S.p 0 S.range ≠ 0) :
    (ofShortRange S).scatteringLength = S.scatteringLength := by
  set L := ofShortRange S with hL
  have e : ∀ r, S.range ≤ r → L.sinFactor 0 r = L.sinFactor 0 S.range ∧
      L.cosFactor 0 r = L.cosFactor 0 S.range := fun r hr => by
    have h0 : ∀ f : ℝ → ℝ, ∫ s in S.range..r, f s * L.U s = 0 := fun f => by
      rw [intervalIntegral.integral_of_le hr]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      rw [show L.U s = 0 from S.eq_zero s hs.1, mul_zero]
    have h1 := L.sinFactor_sub 0 S.range r
    have h2 := L.cosFactor_sub 0 S.range r
    rw [h0] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have h1 : L.outerSin 0 = L.sinFactor 0 S.range := tendsto_nhds_unique (L.tendsto_sinFactor 0)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop S.range] with r hr; exact (e r hr).1.symm))
  have h2 : L.outerCos 0 = L.cosFactor 0 S.range := tendsto_nhds_unique (L.tendsto_cosFactor 0)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop S.range] with r hr; exact (e r hr).2.symm))
  have h3 : L.sinFactor 0 S.range = S.p 0 S.range := by
    rw [sinFactor, zero_mul, Real.cos_zero, zero_mul, zero_mul, add_zero, mul_one]; rfl
  have h4 : L.cosFactor 0 S.range = S.u 0 S.range - S.p 0 S.range * S.range := by
    rw [cosFactor, zero_mul, Real.cos_zero, sinOver_zero, mul_one]; rfl
  rw [scatteringLength, h1, h2, h3, h4, ShortRange.scatteringLength]
  field_simp
  ring

/-- **A `1/r⁶` tail is allowed.** -/
theorem integrable_of_inv_six {U : ℝ → ℝ} {M D c R : ℝ} (hU : BoundedBy U M) (hc : 0 ≤ c)
    (hR : 0 < R) (h : ∀ r, R ≤ r → |U r| ≤ D / r ^ 6) :
    IntegrableOn (fun r => r ^ 2 * |U r|) (Ioi c) := by
  have hm := hU.meas
  have h1 : IntegrableOn (fun r => r ^ 2 * |U r|) (Ioc c R) := by
    have h2 : IntegrableOn (fun r : ℝ => R ^ 2 * M) (Ioc c R) := integrableOn_const (by simp)
    refine h2.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hc.trans hr.1.le
    rw [Real.norm_of_nonneg (by positivity)]
    have := hU.abs_le r
    have := hr.2
    gcongr
  have h3 : IntegrableOn (fun r => r ^ 2 * |U r|) (Ioi R) := by
    have h4 : IntegrableOn (fun r : ℝ => D * r ^ (-4 : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul D
    refine h4.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hR.trans hr
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hr0.le]
    have h5 := mul_le_mul_of_nonneg_left (h r (le_of_lt hr)) (sq_nonneg r)
    refine h5.trans (le_of_eq ?_)
    norm_cast
    field_simp
  refine (h1.union h3).mono_set fun r hr => ?_
  rcases le_or_gt r R with h6 | h6
  · exact Or.inl ⟨hr, h6⟩
  · exact Or.inr h6

/-- **What a `1/r⁶` tail beyond `R` can do** falls like `R⁻³`; with `abs_factor_sub_outer_le` this is
the error of a cut at `R`. -/
theorem tail_le_of_inv_six {D R : ℝ} (hR : 1 ≤ R) (hc : L.core ≤ R)
    (h : ∀ r, R ≤ r → |L.U r| ≤ D / r ^ 6) : L.tail R ≤ 4 * D / (3 * R ^ 3) := by
  have hR0 : 0 < R := by linarith
  have h1 : IntegrableOn (fun r : ℝ => 4 * D * r ^ (-4 : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR0).const_mul (4 * D)
  have h2 : L.tail R ≤ ∫ r in Ioi R, 4 * D * r ^ (-4 : ℝ) := by
    refine setIntegral_mono_on (L.integrableOn_weight_of_le hc) h1 measurableSet_Ioi fun r hr => ?_
    have hr1 : 1 ≤ r := hR.trans (le_of_lt hr)
    have hr0 : 0 < r := by linarith
    have h3 := h r (le_of_lt hr)
    rw [weight, Real.rpow_neg hr0.le]
    have h4 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    refine (mul_le_mul h4 h3 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    norm_cast
    field_simp
  refine h2.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR0]
  rw [show (-4 : ℝ) + 1 = -(3 : ℕ) by norm_num, Real.rpow_neg hR0.le, Real.rpow_natCast]
  field_simp
  norm_num

end LongTail

end PhyslibColdAtoms.Scattering
