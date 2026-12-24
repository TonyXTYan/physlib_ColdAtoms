/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PhyslibColdAtoms.Scattering.RadialWave

/-!
# The scattering length

## Overview

A short-range potential is a function `U = mV/ħ²` that is bounded and measurable outside a hard
core of radius `c ≥ 0` (no core: `c = 0`) and zero beyond a range `R`. The radial wave starts from
`u(c) = 0`, `u'(c) = 1`, and solves `u'' = (U - k²) u`.

At zero energy the wave is a straight line beyond the range. The scattering length `a` is where that
line crosses zero.

## Key results

* `ShortRange` : the potential; `ShortRange.u`, `ShortRange.p` : its radial wave and slope at wave
  number `k`, unique up to a factor (`ShortRange.eq_mul_u`).
* `scatteringLength`, `u_zero_eq` : `u(r) = u'(R) (r - a)` for all `r ≥ R`, if `u'(R) ≠ 0`.
* `eq_scatteringLength` : `a` is the only number with this property, for any zero-energy wave.
* `u_zero_resonance` : if `u'(R) = 0` the zero-energy wave is flat outside: a resonance, no finite
  `a`.
* `slope_mul_scatteringLength` : `u'(R) a = c + ∫ s U(s) u(s) ds`.
* `core_le_scatteringLength`, `scatteringLength_le_range`, `scatteringLength_le_born` : a repulsive
  potential has `c ≤ a ≤ R`, and `a ≤ c + ∫ s (s - c) U(s) ds`.
* `tendsto_born` : **first Born approximation**. For the potential `λU` without core,
  `a(λ)/λ → ∫₀ᴿ s² U(s) ds` as `λ → 0`, for either sign of `U`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- For a radial wave, `∫ₐᵇ s W u = (b u'(b) - u(b)) - (a u'(a) - u(a))`. -/
theorem IsRadialWave.integral_id_mul {W u p : ℝ → ℝ} {M : ℝ} (h : IsRadialWave W u p)
    (hW : BoundedBy W M) (a b : ℝ) :
    ∫ s in a..b, s * (W s * u s) = (b * p b - u b) - (a * p a - u a) := by
  have hi := hW.intervalIntegrable_mul h.continuous a b
  have hp : p = fun r => p a + ∫ s in a..r, W s * u s := funext (h.slope_eq a)
  have ac1 : AbsolutelyContinuousOnInterval (fun s : ℝ => s) a b :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have ac2 : AbsolutelyContinuousOnInterval p a b := by
    have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => p a) a b :=
      ((LipschitzWith.const (p a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    rw [hp]
    exact h2.add h1
  have h3 := ac1.integral_mul_deriv_eq_deriv_mul ac2
  have h4 : ∫ s in a..b, s * deriv p s = ∫ s in a..b, s * (W s * u s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
    have := (hs (uIoc_subset_uIcc hs') a left_mem_uIcc).const_add (p a)
    rw [← hp] at this
    rw [this.deriv]
  have h5 : ∫ s in a..b, deriv (fun s : ℝ => s) s * p s = u b - u a := by
    simp only [deriv_id'', one_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDerivAt x)
      ((h.continuous_slope hW).intervalIntegrable a b)
  rw [← h4, h3, h5]
  ring

/-- A short-range potential in the form `U = mV/ħ²`: hard for `r < core`, bounded and measurable
from there on, and zero for `r > range`. The values of `U` inside the core are never used. -/
structure ShortRange where
  /-- The potential times `m/ħ²`, an inverse length squared. -/
  U : ℝ → ℝ
  /-- Radius of the hard core; `0` for no core. -/
  core : ℝ
  /-- Beyond this radius the potential is zero. -/
  range : ℝ
  /-- A bound on `|U|`. -/
  bound : ℝ
  core_nonneg : 0 ≤ core
  core_le : core ≤ range
  boundedBy : BoundedBy U bound
  eq_zero : ∀ r, range < r → U r = 0

namespace ShortRange

variable (S : ShortRange)

/-! ## A. The radial wave -/

/-- The coefficient `U - k²` of the radial equation at wave number `k`. -/
def coeff (k r : ℝ) : ℝ := S.U r - k ^ 2

lemma coeff_boundedBy (k : ℝ) : BoundedBy (S.coeff k) (S.bound + k ^ 2) :=
  ⟨S.boundedBy.meas.sub_const _, fun r => (abs_sub _ _).trans
    (add_le_add (S.boundedBy.abs_le r) (abs_of_nonneg (sq_nonneg k)).le)⟩

lemma coeff_zero (r : ℝ) : S.coeff 0 r = S.U r := by simp [coeff]

lemma coeff_outside (k : ℝ) {r : ℝ} (hr : S.range < r) : S.coeff k r = -k ^ 2 := by
  simp [coeff, S.eq_zero r hr]

/-- The radial wave at wave number `k`: zero at the core, with slope `1` there. -/
noncomputable def u (k : ℝ) : ℝ → ℝ := wave (S.coeff k) S.core

/-- Slope of the radial wave. -/
noncomputable def p (k : ℝ) : ℝ → ℝ := waveSlope (S.coeff k) S.core

lemma isRadialWave (k : ℝ) : IsRadialWave (S.coeff k) (S.u k) (S.p k) :=
  isRadialWave_wave (S.coeff_boundedBy k) S.core

@[simp] lemma u_core (k : ℝ) : S.u k S.core = 0 := wave_self _ _

@[simp] lemma p_core (k : ℝ) : S.p k S.core = 1 := waveSlope_self (S.coeff_boundedBy k) _

/-- Any wave at the same energy that vanishes at the core is a multiple of `S.u k`. -/
theorem eq_mul_u {k : ℝ} {v q : ℝ → ℝ} (h : IsRadialWave (S.coeff k) v q) (h0 : v S.core = 0)
    (r : ℝ) : v r = q S.core * S.u k r ∧ q r = q S.core * S.p k r :=
  h.eq_mul_wave (S.coeff_boundedBy k) h0 r

/-- The wave and its slope never vanish together. -/
theorem u_ne_zero_or_p_ne_zero (k r : ℝ) : S.u k r ≠ 0 ∨ S.p k r ≠ 0 :=
  (S.isRadialWave k).ne_zero_of_ne_zero (S.coeff_boundedBy k) (a := S.core) (Or.inr (by simp)) r

/-- Waves outside the range, at zero energy: a straight line. -/
theorem u_zero_outside {r : ℝ} (hr : S.range ≤ r) :
    S.u 0 r = S.u 0 S.range + S.p 0 S.range * (r - S.range) ∧ S.p 0 r = S.p 0 S.range := by
  have h := (S.isRadialWave 0).eqOn_of_initial
    (isRadialWave_line S.range (S.u 0 S.range) (S.p 0 S.range)) (S.coeff_boundedBy 0)
    (boundedBy_const 0) (a := S.range) (b := r)
    (fun s hs => by simp [S.coeff_outside 0 hs.1]) (by simp) rfl (right_mem_Icc.2 hr)
  exact h

/-- Waves outside the range, at wave number `k ≠ 0`. -/
theorem u_outside {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    S.u k r = S.u k S.range * Real.cos (k * (r - S.range)) +
        S.p k S.range / k * Real.sin (k * (r - S.range)) ∧
      S.p k r = k * (S.p k S.range / k * Real.cos (k * (r - S.range)) -
        S.u k S.range * Real.sin (k * (r - S.range))) := by
  have h := (S.isRadialWave k).eqOn_of_initial
    (isRadialWave_free k S.range (S.u k S.range) (S.p k S.range / k)) (S.coeff_boundedBy k)
    (boundedBy_const _) (a := S.range) (b := r)
    (fun s hs => S.coeff_outside k hs.1) (by simp) (by simp; field_simp) (right_mem_Icc.2 hr)
  exact h

/-! ## B. The scattering length -/

/-- **The scattering length**: where the straight line of the zero-energy wave crosses zero. It is
meaningful when `S.p 0 S.range ≠ 0`, that is, away from a resonance. -/
noncomputable def scatteringLength : ℝ := S.range - S.u 0 S.range / S.p 0 S.range

/-- Beyond the range the zero-energy wave is proportional to `r - a`. -/
theorem u_zero_eq (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    S.u 0 r = S.p 0 S.range * (r - S.scatteringLength) := by
  rw [(S.u_zero_outside hr).1, scatteringLength]
  field_simp
  ring

/-- The same length comes out of the wave at any radius beyond the range. -/
theorem scatteringLength_eq (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    r - S.u 0 r / S.p 0 r = S.scatteringLength := by
  rw [S.u_zero_eq hp hr, (S.u_zero_outside hr).2]
  field_simp
  ring

/-- **The scattering length is unique**: if some zero-energy wave that vanishes at the core is
`C (r - b)` beyond the range, with `C ≠ 0`, then `b = a`. -/
theorem eq_scatteringLength {v q : ℝ → ℝ} (h : IsRadialWave (S.coeff 0) v q) (h0 : v S.core = 0)
    {b C : ℝ} (hC : C ≠ 0) (hv : ∀ r, S.range ≤ r → v r = C * (r - b)) :
    S.p 0 S.range ≠ 0 ∧ b = S.scatteringLength := by
  have h1 := hv S.range le_rfl
  have h2 := hv (S.range + 1) (by linarith)
  rw [(S.eq_mul_u h h0 _).1] at h1 h2
  rw [(S.u_zero_outside (by linarith : S.range ≤ S.range + 1)).1] at h2
  have h3 : q S.core * S.p 0 S.range = C := by linear_combination h2 - h1
  have hp : S.p 0 S.range ≠ 0 := fun h => hC (by rw [← h3, h, mul_zero])
  have hq : q S.core ≠ 0 := fun h => hC (by rw [← h3, h, zero_mul])
  refine ⟨hp, ?_⟩
  have h4 : S.u 0 S.range = S.p 0 S.range * (S.range - b) :=
    mul_left_cancel₀ hq (by rw [h1, ← h3]; ring)
  rw [scatteringLength, h4]
  field_simp
  ring

/-- **At a resonance**, `u'(R) = 0`, the zero-energy wave is flat outside and not zero, so it never
crosses zero: the scattering length is infinite. -/
theorem u_zero_resonance (hp : S.p 0 S.range = 0) {r : ℝ} (hr : S.range ≤ r) :
    S.u 0 r = S.u 0 S.range ∧ S.u 0 S.range ≠ 0 :=
  ⟨by rw [(S.u_zero_outside hr).1, hp]; ring,
    (S.u_ne_zero_or_p_ne_zero 0 S.range).resolve_right (not_not.2 hp)⟩

/-- `u'(R) a = c + ∫ s U(s) u(s) ds`: the scattering length from the wave inside the range. -/
theorem slope_mul_scatteringLength (hp : S.p 0 S.range ≠ 0) :
    S.p 0 S.range * S.scatteringLength =
      S.core + ∫ s in S.core..S.range, s * (S.U s * S.u 0 s) := by
  have h := (S.isRadialWave 0).integral_id_mul (S.coeff_boundedBy 0) S.core S.range
  simp only [coeff_zero, u_core, p_core] at h
  rw [h, scatteringLength]
  field_simp
  ring

/-! ## C. Repulsive potentials -/

section Repulsive

variable (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r)
include hU

lemma one_le_p {r : ℝ} (hr : S.core ≤ r) : 1 ≤ S.p 0 r :=
  one_le_waveSlope (S.coeff_boundedBy 0) (fun s hs => by simpa [coeff_zero] using hU s hs) hr

lemma le_u {r : ℝ} (hr : S.core ≤ r) : r - S.core ≤ S.u 0 r :=
  le_wave (S.coeff_boundedBy 0) (fun s hs => by simpa [coeff_zero] using hU s hs) hr

lemma p_mono {r r' : ℝ} (hr : S.core ≤ r) (hrr : r ≤ r') : S.p 0 r ≤ S.p 0 r' :=
  waveSlope_mono (S.coeff_boundedBy 0) (fun s hs => by simpa [coeff_zero] using hU s hs) hr hrr

/-- A repulsive potential has no zero-energy resonance. -/
lemma p_ne_zero : S.p 0 S.range ≠ 0 :=
  (zero_lt_one.trans_le (S.one_le_p hU S.core_le)).ne'

/-- `u(r) ≤ (r - c) u'(R)` inside the range. -/
lemma u_le {r : ℝ} (hr : S.core ≤ r) (hr' : r ≤ S.range) :
    S.u 0 r ≤ (r - S.core) * S.p 0 S.range := by
  have h := (S.isRadialWave 0).eq_add_integral (S.coeff_boundedBy 0) S.core r
  rw [h, u_core, zero_add]
  calc ∫ s in S.core..r, S.p 0 s ≤ ∫ _ in S.core..r, S.p 0 S.range :=
        intervalIntegral.integral_mono_on hr
          (((S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => S.p_mono hU hs.1 (hs.2.trans hr')
    _ = _ := by simp

/-- A repulsive potential scatters at least as strongly as its core. -/
theorem core_le_scatteringLength : S.core ≤ S.scatteringLength := by
  have hp := zero_lt_one.trans_le (S.one_le_p hU S.core_le)
  have h := S.u_le hU S.core_le le_rfl
  rw [scatteringLength, le_sub_comm, div_le_iff₀ hp]
  exact h

/-- A repulsive potential scatters at most like a hard sphere of its range. -/
theorem scatteringLength_le_range : S.scatteringLength ≤ S.range := by
  have hp := zero_lt_one.trans_le (S.one_le_p hU S.core_le)
  have h := (sub_nonneg.2 S.core_le).trans (S.le_u hU S.core_le)
  have := div_nonneg h hp.le
  rw [scatteringLength]
  linarith

/-- **The Born value is an upper bound** for a repulsive potential:
`a ≤ c + ∫ s (s - c) U(s) ds`. -/
theorem scatteringLength_le_born :
    S.scatteringLength ≤ S.core + ∫ s in S.core..S.range, s * (s - S.core) * S.U s := by
  have hp := zero_lt_one.trans_le (S.one_le_p hU S.core_le)
  have h1 := S.slope_mul_scatteringLength hp.ne'
  have i1 : IntervalIntegrable (fun s => s * (S.U s * S.u 0 s)) volume S.core S.range := by
    have := S.boundedBy.intervalIntegrable_mul
      (continuous_id.mul (S.isRadialWave 0).continuous) S.core S.range
    refine this.congr fun s _ => ?_
    simp only [Pi.mul_apply, id]; ring
  have i2 : IntervalIntegrable (fun s => s * (s - S.core) * S.U s) volume S.core S.range := by
    have := S.boundedBy.intervalIntegrable_mul
      (f := fun s => s * (s - S.core)) (by fun_prop) S.core S.range
    refine this.congr fun s _ => ?_
    ring
  have h2 : ∫ s in S.core..S.range, s * (S.U s * S.u 0 s) ≤
      S.p 0 S.range * ∫ s in S.core..S.range, s * (s - S.core) * S.U s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on S.core_le i1 (i2.const_mul _) fun s hs => ?_
    have h3 := S.u_le hU hs.1 hs.2
    have h4 := mul_nonneg (S.core_nonneg.trans hs.1) (hU s hs.1)
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have h3 : S.core ≤ S.p 0 S.range * S.core :=
    le_mul_of_one_le_left S.core_nonneg (S.one_le_p hU S.core_le)
  refine le_of_mul_le_mul_left ?_ hp
  rw [h1, mul_add]
  exact add_le_add h3 h2

end Repulsive

/-! ## D. Weak potentials -/

/-- The potential times a number, with the same core and range. -/
@[simps] def scale (l : ℝ) : ShortRange where
  U r := l * S.U r
  core := S.core
  range := S.range
  bound := |l| * S.bound
  core_nonneg := S.core_nonneg
  core_le := S.core_le
  boundedBy := ⟨S.boundedBy.meas.const_mul l, fun r => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (S.boundedBy.abs_le r) (abs_nonneg l)⟩
  eq_zero r hr := by simp [S.eq_zero r hr]

/-- A weak potential changes the zero-energy wave little: the change is at most `C |l|`. -/
lemma exists_scale_bound : ∃ C, 0 ≤ C ∧ ∀ l, |l| ≤ 1 → ∀ r ∈ Icc S.core S.range,
    |(S.scale l).u 0 r - (r - S.core)| + |(S.scale l).p 0 r - 1| ≤ C * |l| := by
  have hB := S.boundedBy.nonneg
  have hL := sub_nonneg.2 S.core_le
  refine ⟨S.bound * (S.range - S.core) *
    Real.exp (2 * ((1 + S.bound) * (S.range - S.core))), by positivity, fun l hl r hr => ?_⟩
  have hW : BoundedBy ((S.scale l).coeff 0) S.bound := by
    refine ⟨((S.scale l).coeff_boundedBy 0).meas, fun s => ?_⟩
    rw [coeff_zero, scale_U, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (S.boundedBy.abs_le s)
  have hW0 : BoundedBy (fun _ => (0 : ℝ)) S.bound := ⟨measurable_const, fun _ => by simpa using hB⟩
  have h0 : ∀ s, wave (fun _ => (0 : ℝ)) S.core s = s - S.core ∧
      waveSlope (fun _ => (0 : ℝ)) S.core s = 1 := fun s => by
    have := (isRadialWave_line S.core 0 1).eq_mul_wave hW0 (c := S.core) (by simp) s
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h := abs_wave_sub_wave_le hW hW0 (η := |l| * S.bound) (fun s => by
    rw [coeff_zero, scale_U, sub_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left (S.boundedBy.abs_le s) (abs_nonneg l)) hr.1
  rw [(h0 r).1, (h0 r).2] at h
  refine h.trans ?_
  have h1 : r - S.core ≤ S.range - S.core := by linarith [hr.2]
  have h2 : 0 ≤ r - S.core := sub_nonneg.2 hr.1
  calc |l| * S.bound * (r - S.core) * Real.exp (2 * ((1 + S.bound) * (r - S.core)))
      ≤ |l| * S.bound * (S.range - S.core) *
        Real.exp (2 * ((1 + S.bound) * (S.range - S.core))) := by gcongr
    _ = _ := by ring

lemma tendsto_scale_p : Tendsto (fun l => (S.scale l).p 0 S.range) (𝓝 0) (𝓝 1) := by
  obtain ⟨C, hC, h⟩ := S.exists_scale_bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun l => C * |l|) ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with l hl
    have := h l (by simpa using hl) S.range (right_mem_Icc.2 S.core_le)
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg ((S.scale l).u 0 S.range - (S.range - S.core))]
  · have : Tendsto (fun l : ℝ => C * |l|) (𝓝 0) (𝓝 (C * |0|)) := by
      exact ((continuous_abs.const_mul C)).tendsto 0
    simpa using this

/-- **First Born approximation.** Without a core, the scattering length of `lU` is
`l ∫₀ᴿ s² U(s) ds` to first order in `l`, for a potential of any sign. -/
theorem tendsto_born (hc : S.core = 0) :
    Tendsto (fun l => (S.scale l).scatteringLength / l) (𝓝[≠] 0)
      (𝓝 (∫ s in (0 : ℝ)..S.range, s ^ 2 * S.U s)) := by
  obtain ⟨C, hC, h⟩ := S.exists_scale_bound
  have hR : 0 ≤ S.range := hc ▸ S.core_le
  have hB := S.boundedBy.nonneg
  have hi : ∀ l, IntervalIntegrable (fun s => s * (S.U s * (S.scale l).u 0 s)) volume 0 S.range :=
    fun l => by
      have := S.boundedBy.intervalIntegrable_mul
        (continuous_id.mul ((S.scale l).isRadialWave 0).continuous) 0 S.range
      refine this.congr fun s _ => ?_
      simp only [Pi.mul_apply, id]; ring
  have hi2 : IntervalIntegrable (fun s => s ^ 2 * S.U s) volume 0 S.range := by
    have := S.boundedBy.intervalIntegrable_mul (f := fun s => s ^ 2) (by fun_prop) 0 S.range
    refine this.congr fun s _ => ?_
    ring
  -- the integral with the true wave tends to the integral with the straight line
  have key : Tendsto (fun l => ∫ s in (0 : ℝ)..S.range, s * (S.U s * (S.scale l).u 0 s)) (𝓝 0)
      (𝓝 (∫ s in (0 : ℝ)..S.range, s ^ 2 * S.U s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun l => S.range * (S.bound * (C * |l|)) * |S.range - 0|) ?_ ?_
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with l hl
      rw [← intervalIntegral.integral_sub (hi l) hi2]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hR] at hs
      have h1 := h l (by simpa using hl) s (by rw [hc]; exact Ioc_subset_Icc_self hs)
      rw [hc, sub_zero] at h1
      have h2 : |(S.scale l).u 0 s - s| ≤ C * |l| := by
        linarith [abs_nonneg ((S.scale l).p 0 s - 1)]
      calc ‖s * (S.U s * (S.scale l).u 0 s) - s ^ 2 * S.U s‖
          = |s| * (|S.U s| * |(S.scale l).u 0 s - s|) := by
            rw [Real.norm_eq_abs, ← abs_mul, ← abs_mul]; congr 1; ring
        _ ≤ S.range * (S.bound * (C * |l|)) := by
            rw [abs_of_pos hs.1]
            exact mul_le_mul hs.2 (mul_le_mul (S.boundedBy.abs_le s) h2 (abs_nonneg _) hB)
              (by positivity) hR
    · have : Tendsto (fun l : ℝ => S.range * (S.bound * (C * |l|)) * |S.range - 0|) (𝓝 0)
          (𝓝 (S.range * (S.bound * (C * |0|)) * |S.range - 0|)) :=
        (by fun_prop : Continuous fun l : ℝ =>
          S.range * (S.bound * (C * |l|)) * |S.range - 0|).tendsto 0
      simpa using this
  have hq := (key.div S.tendsto_scale_p one_ne_zero).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [div_one] at hq
  refine hq.congr' ?_
  have hne : ∀ᶠ l in 𝓝[≠] (0 : ℝ), (S.scale l).p 0 S.range ≠ 0 :=
    (S.tendsto_scale_p.eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with l hl hl0
  have hl0 : l ≠ 0 := hl0
  have h1 := (S.scale l).slope_mul_scatteringLength hl
  simp only [scale_core, scale_range, scale_U, hc, zero_add] at h1
  have h2 : ∫ s in (0 : ℝ)..S.range, s * (l * S.U s * (S.scale l).u 0 s) =
      l * ∫ s in (0 : ℝ)..S.range, s * (S.U s * (S.scale l).u 0 s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  rw [h2] at h1
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hl hl0]
  linear_combination -h1

end ShortRange

end PhyslibColdAtoms.Scattering
