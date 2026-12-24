/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RegularWave
import PhyslibColdAtoms.Scattering.ScatteringLength

/-!
# The wave of a short-range potential with any angular momentum

## Overview

`RegularWave` solves `(rᵈv')' = rᵈ W v` for given initial data. Here `W = U - k²` belongs to a
short-range potential, with or without a hard core, and the initial data are those of the physical
wave: `v(0) = 1` without a core, `v = 0` at a core. With `d = 2l + 2` this is the wave with `l`
units of angular momentum, `r^{l+1}v(r)` being the usual radial function.

## Key results

* `ShortRange.regular`, `ShortRange.flux` : the wave `v` and `rᵈv'`.
* `ShortRange.hasDerivAt_regular`, `ShortRange.flux_sub` : the equation they solve.
* `ShortRange.regular_ne_zero_or_flux_ne_zero` : they never vanish together.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ## A. The wave of a short-range potential -/

namespace ShortRange

variable (S : ShortRange)

/-- Initial data of the wave: `1` without a core, `∫_c^r t⁻ᵈ dt` with one, so that it vanishes at
the core. -/
noncomputable def regStart (d : ℕ) (r : ℝ) : ℝ :=
  if S.core = 0 then 1 else ∫ t in S.core..r, (max t S.core ^ d)⁻¹

/-- `rᵈv'` at the start. -/
noncomputable def slopeStart : ℝ := if S.core = 0 then 0 else 1

lemma continuous_inv_max (d : ℕ) (h : S.core ≠ 0) : Continuous fun t : ℝ => (max t S.core ^ d)⁻¹ := by
  have h0 : 0 < S.core := S.core_nonneg.lt_of_ne' h
  exact (by fun_prop : Continuous fun t : ℝ => max t S.core ^ d).inv₀ fun t =>
    (pow_pos (h0.trans_le (le_max_right _ _)) d).ne'

lemma hasDerivAt_regStart (d : ℕ) {r : ℝ} (hr : S.core ≤ r) :
    HasDerivAt (S.regStart d) (S.slopeStart / r ^ d) r := by
  by_cases h : S.core = 0
  · have e : S.regStart d = fun _ => 1 := funext fun r => ite_eq_left h
    rw [e, slopeStart, ite_eq_left h, zero_div]
    exact hasDerivAt_const r 1
  · have e : S.regStart d = fun r => ∫ t in S.core..r, (max t S.core ^ d)⁻¹ :=
      funext fun r => ite_eq_right h
    rw [e, slopeStart, ite_eq_right h, one_div]
    have := ((S.continuous_inv_max d h).integral_hasStrictDerivAt S.core r).hasDerivAt
    rwa [max_eq_left hr] at this

lemma continuous_regStart (d : ℕ) : Continuous (S.regStart d) := by
  by_cases h : S.core = 0
  · have e : S.regStart d = fun _ => 1 := funext fun r => ite_eq_left h
    rw [e]; exact continuous_const
  · have e : S.regStart d = fun r => ∫ t in S.core..r, (max t S.core ^ d)⁻¹ :=
      funext fun r => ite_eq_right h
    rw [e]
    exact intervalIntegral.continuous_primitive
      (fun a b => (S.continuous_inv_max d h).intervalIntegrable a b) _

/-- **The radial part `v(r)` of the p wave** `k`. -/
noncomputable def regular (d : ℕ) (k : ℝ) : ℝ → ℝ := regWave d (S.coeff k) S.core (S.regStart d)

/-- `rᵈ v'(r)`. -/
noncomputable def flux (d : ℕ) (k r : ℝ) : ℝ := S.slopeStart + gained d (S.coeff k) (S.regular d k) S.core r

lemma continuous_regular (d : ℕ) (k : ℝ) : Continuous (S.regular d k) :=
  continuous_regWave (S.coeff_boundedBy k) (S.continuous_regStart d) S.core_nonneg

lemma continuous_flux (d : ℕ) (k : ℝ) : Continuous (S.flux d k) :=
  continuous_const.add (continuous_gained (S.coeff_boundedBy k) (S.continuous_regular d k) _)

/-- `v' = r⁻ᵈ (rᵈv')`. -/
lemma hasDerivAt_regular (d : ℕ) (k : ℝ) {r : ℝ} (hr : S.core ≤ r) :
    HasDerivAt (S.regular d k) (S.flux d k r / r ^ d) r := by
  have e : S.regular d k = fun r => S.regStart d r +
      ∫ t in S.core..r, gainSlope d (S.coeff k) (S.regular d k) S.core t :=
    funext (regWave_eq (S.coeff_boundedBy k) (S.continuous_regStart d) S.core_nonneg)
  have h := (S.hasDerivAt_regStart d hr).add ((continuous_gainSlope (d := d) (S.coeff_boundedBy k)
    (S.continuous_regular d k) S.core_nonneg).integral_hasStrictDerivAt S.core r).hasDerivAt
  rw [e]
  refine h.congr_deriv ?_
  rw [gainSlope_of_ge _ _ hr, ← add_div, flux]

/-- `(rᵈv')' = rᵈ(U - k²)v`, integrated. -/
lemma flux_sub (d : ℕ) (k a b : ℝ) : S.flux d k b - S.flux d k a =
    ∫ s in a..b, s ^ d * (S.coeff k s * S.regular d k s) := by
  have hi := intervalIntegrable_gained (d := d) (S.coeff_boundedBy k) (S.continuous_regular d k)
  rw [flux, flux, add_sub_add_left_eq_sub, gained, gained,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- `(rᵈv')' = rᵈ(U - k²)v` where the potential is continuous. -/
lemma hasDerivAt_flux (d : ℕ) (k : ℝ) {r : ℝ} (hc : ContinuousAt S.U r) :
    HasDerivAt (S.flux d k) (r ^ d * (S.coeff k r * S.regular d k r)) r := by
  have e : S.flux d k = fun x => S.flux d k 0 +
      ∫ s in (0 : ℝ)..x, s ^ d * (S.coeff k s * S.regular d k s) :=
    funext fun x => by rw [← flux_sub]; ring
  have hm := (S.coeff_boundedBy k).meas
  have cv := S.continuous_regular d k
  rw [e]
  refine (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_gained (S.coeff_boundedBy k) cv 0 r) ?_ ?_).const_add _
  · exact ((measurable_id.pow_const d).mul
      (hm.mul cv.measurable)).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (continuousAt_id.pow d).mul ((hc.sub continuousAt_const).mul cv.continuousAt)

/-- Outside the range only the kinetic term is left. -/
lemma hasDerivWithinAt_flux (d : ℕ) (k : ℝ) {r : ℝ} (hr : S.range ≤ r) :
    HasDerivWithinAt (S.flux d k) (r ^ d * (-k ^ 2 * S.regular d k r)) (Ici r) r := by
  have cg : Continuous fun s => s ^ d * (-k ^ 2 * S.regular d k s) := by
    have := S.continuous_regular d k
    fun_prop
  have e : ∀ x ∈ Ici r, S.flux d k x =
      S.flux d k r + ∫ s in r..x, s ^ d * (-k ^ 2 * S.regular d k s) := fun x hx => by
    have h := S.flux_sub d k r x
    have h2 : ∫ s in r..x, s ^ d * (S.coeff k s * S.regular d k s) =
        ∫ s in r..x, s ^ d * (-k ^ 2 * S.regular d k s) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le hx] at hs
      rw [S.coeff_outside k (hr.trans_lt hs.1)]
    rw [← h2, ← h]; ring
  exact (((cg.integral_hasStrictDerivAt r r).hasDerivAt.const_add _).hasDerivWithinAt).congr e
    (e r self_mem_Ici)

/-- The wave vanishes at a hard core. -/
lemma regular_core (d : ℕ) (k : ℝ) (h : S.core ≠ 0) : S.regular d k S.core = 0 := by
  rw [regular, regWave_eq (S.coeff_boundedBy k) (S.continuous_regStart d) S.core_nonneg, regStart,
    ite_eq_right h]
  simp

/-- It leaves the core with `rᵈv' = 1`. -/
lemma flux_core (d : ℕ) (k : ℝ) (h : S.core ≠ 0) : S.flux d k S.core = 1 := by
  rw [flux, gained_self, add_zero, slopeStart, ite_eq_right h]

/-- Without a core the wave starts at `1`. -/
lemma regular_zero (d : ℕ) (k : ℝ) (h : S.core = 0) : S.regular d k 0 = 1 := by
  rw [regular, regWave_eq (S.coeff_boundedBy k) (S.continuous_regStart d) S.core_nonneg, regStart,
    ite_eq_left h, h]
  simp

/-- Without a core `rᵈv'` starts at `0`. -/
lemma flux_zero (d : ℕ) (k : ℝ) (h : S.core = 0) : S.flux d k 0 = 0 := by
  rw [flux, h, gained_self, add_zero, slopeStart, ite_eq_left h]

/-- Value and flux of the wave never vanish together. -/
theorem regular_ne_zero_or_flux_ne_zero (d : ℕ) (k : ℝ) {R : ℝ} (hR : 0 < R) (hcR : S.core ≤ R) :
    S.regular d k R ≠ 0 ∨ S.flux d k R ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hv, hF⟩ := hcon
  have cv := S.continuous_regular d k
  have cF := S.continuous_flux d k
  have hW := S.coeff_boundedBy k
  set Mk := S.bound + k ^ 2 with hMk
  have hM := hW.nonneg
  -- going inwards from `R`, both stay zero
  have key : ∀ ε, 0 < ε → S.core ≤ ε → ε ≤ R → S.regular d k ε = 0 ∧ S.flux d k ε = 0 := by
    intro ε hε hcε hεR
    set K := (ε ^ d)⁻¹ + R ^ d * Mk with hK
    have hK0 : 0 ≤ K := by positivity
    set f : ℝ → ℝ := fun t => |S.regular d k (R - t)| + |S.flux d k (R - t)| with hf
    have cf : Continuous f := by simp only [hf]; fun_prop
    have hint : ∀ t ∈ Icc 0 (R - ε), f t ≤ 0 + K * ∫ s in (0 : ℝ)..t, f s := by
      intro t ht
      have hx : R - t ≤ R := by linarith [ht.1]
      have hεx : ε ≤ R - t := by linarith [ht.2]
      have hsub : ∫ s in (0 : ℝ)..t, f s =
          ∫ s in (R - t)..R, (|S.regular d k s| + |S.flux d k s|) := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
          (fun s => |S.regular d k s| + |S.flux d k s|) R
        rw [sub_zero] at this
        exact this
      have i1 : IntervalIntegrable (fun s => |S.regular d k s|) volume (R - t) R :=
        cv.abs.intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => |S.flux d k s|) volume (R - t) R :=
        cF.abs.intervalIntegrable _ _
      -- the value
      have h1 : |S.regular d k (R - t)| ≤ (ε ^ d)⁻¹ * ∫ s in (R - t)..R, |S.flux d k s| := by
        have hd : ∀ x ∈ uIcc (R - t) R, HasDerivAt (S.regular d k) (S.flux d k x / x ^ d) x :=
          fun x hx' => by
            rw [uIcc_of_le hx] at hx'
            exact S.hasDerivAt_regular d k (hcε.trans (hεx.trans hx'.1))
        have hc' : ContinuousOn (fun x => S.flux d k x / x ^ d) (uIcc (R - t) R) := by
          refine cF.continuousOn.div (by fun_prop) fun x hx' => ?_
          rw [uIcc_of_le hx] at hx'
          exact (pow_pos (hε.trans_le (hεx.trans hx'.1)) d).ne'
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable
        rw [hv, zero_sub] at h2
        rw [← abs_neg, ← h2, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun s hs => ?_)
          (i2.const_mul _)
        have hs0 : ε ≤ s := hεx.trans hs.1.le
        rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (hε.le.trans hs0) d), div_eq_inv_mul]
        gcongr
      -- the flux
      have h3 : |S.flux d k (R - t)| ≤ R ^ d * Mk * ∫ s in (R - t)..R, |S.regular d k s| := by
        have h2 := S.flux_sub d k (R - t) R
        rw [hF, zero_sub] at h2
        rw [← abs_neg, h2, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun s hs => ?_)
          (i1.const_mul _)
        have hs0 : 0 ≤ s := hε.le.trans (hεx.trans hs.1.le)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ s ^ d), mul_assoc]
        refine mul_le_mul (by gcongr; exact hs.2) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (hW.abs_le s) (abs_nonneg _)
      have j1 : 0 ≤ ∫ s in (R - t)..R, |S.regular d k s| :=
        intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _
      have j2 : 0 ≤ ∫ s in (R - t)..R, |S.flux d k s| :=
        intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _
      rw [zero_add, hsub, intervalIntegral.integral_add i1 i2]
      have hεd : 0 ≤ (ε ^ d)⁻¹ := by positivity
      have hRM : 0 ≤ R ^ d * Mk := by positivity
      simp only [hf]
      nlinarith [mul_nonneg hεd j1, mul_nonneg hRM j2]
    have h := le_mul_exp_of_le_integral cf hK0 hint (right_mem_Icc.2 (by linarith : 0 ≤ R - ε))
    rw [zero_mul] at h
    simp only [hf, sub_sub_cancel] at h
    have a1 := abs_nonneg (S.regular d k ε)
    have a2 := abs_nonneg (S.flux d k ε)
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  -- which contradicts the start
  by_cases hc : S.core = 0
  · have h1 : S.regular d k 0 = 1 := by
      rw [regular, regWave_eq hW (S.continuous_regStart d) S.core_nonneg, regStart, ite_eq_left hc, hc]
      simp
    have h2 : Tendsto (S.regular d k) (𝓝[>] 0) (𝓝 (S.regular d k 0)) :=
      (cv.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (S.regular d k) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with x hx
      exact (key x hx.1 (hc ▸ hx.1.le) hx.2.le).1.symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [h1] at h4
    exact one_ne_zero h4
  · have h1 := (key S.core (S.core_nonneg.lt_of_ne' hc) le_rfl hcR).2
    rw [flux, gained_self, add_zero, slopeStart, ite_eq_right hc] at h1
    exact one_ne_zero h1

end ShortRange

end PhyslibColdAtoms.Scattering
