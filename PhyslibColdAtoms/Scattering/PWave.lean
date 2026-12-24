/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Examples
import PhyslibColdAtoms.Scattering.RegularWave
import PhyslibColdAtoms.Scattering.Statistics

/-!
# The p-wave at low energy

## Overview

Identical fermions do not scatter in the s-wave. The first wave they have is the p-wave, one unit of
relative angular momentum: `ψ = (x·e) v(r)`, with `(r⁴v')' = r⁴(U - k²)v`. This file solves it for
every short-range potential, with or without a hard core, and finds what is left at low energy.

Outside the range `r²v` is a sum of the free waves `ĵ(kr)` and `ŷ(kr)` with
`ĵ(x) = sin x/x - cos x` and `ŷ(x) = -cos x/x - sin x`. At zero energy it is `v ∝ 1 - 3V_p/r³`,
which defines the scattering volume `V_p`. That `(x·e)v(|x|)` solves the equation of two atoms in
space is shown in `PWaveSpace.lean`.

## Key results

* `ShortRange.pWave_outside` : the wave outside the range; `pAmplitude_wave` : as an incoming p-wave
  plus `f₁ e^{ikr}(1/kr - i)`.
* `ShortRange.pWave_zero_eq`, `hardSphere_scatteringVolume` : the scattering volume, `R³/3` for a
  hard sphere.
* `ShortRange.im_pAmplitude`, `ShortRange.pAmplitude_le` : `Im f₁ = k|f₁|²`, `|f₁| ≤ 1/k`.
* `ShortRange.tendsto_tan_pWave` : **Wigner's threshold law** `tan δ₁/k³ → -V_p`;
  `ShortRange.tendsto_pAmplitude` : `f₁/k² → -V_p`.
* `totalCrossSection_pScattering`, `crossSection_s_add_p` : `σ = 12π|f₁|²` for the p-wave of
  different atoms, `24π|f₁|²` for identical fermions, none for identical bosons.
* `ShortRange.tendsto_crossSection_fermions` : **`σ/k⁴ → 24πV_p²`** for identical fermions: they
  stop colliding at low energy, while the cross-section of bosons stays `8πa²`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology Interval

/-! ## A. The free p-waves -/

/-- `ĵ(x) = sin x/x - cos x`, the free wave that is regular at the origin. -/
noncomputable def ricJ (x : ℝ) : ℝ := Real.sin x / x - Real.cos x

/-- `ŷ(x) = -cos x/x - sin x`, the other free wave. -/
noncomputable def ricY (x : ℝ) : ℝ := -(Real.cos x / x) - Real.sin x

/-- Slope of `ricJ`. -/
noncomputable def ricJ' (x : ℝ) : ℝ := Real.cos x / x - Real.sin x / x ^ 2 + Real.sin x

/-- Slope of `ricY`. -/
noncomputable def ricY' (x : ℝ) : ℝ := Real.sin x / x + Real.cos x / x ^ 2 - Real.cos x

/-- A free p-wave `f` with slope `f'`: `f'' = (2/x² - 1) f`. -/
structure IsFreeP (f f' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ x, x ≠ 0 → HasDerivAt f (f' x) x
  hasDerivAt' : ∀ x, x ≠ 0 → HasDerivAt f' ((2 / x ^ 2 - 1) * f x) x

lemma isFreeP_ricJ : IsFreeP ricJ ricJ' where
  hasDerivAt x hx := by
    refine (((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx).sub
      (Real.hasDerivAt_cos x)).congr_deriv ?_
    simp only [ricJ', id]
    field_simp
    ring
  hasDerivAt' x hx := by
    refine ((((Real.hasDerivAt_cos x).div (hasDerivAt_id x) hx).sub
      ((Real.hasDerivAt_sin x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx))).add
      (Real.hasDerivAt_sin x)).congr_deriv ?_
    simp only [ricJ, id]
    field_simp
    ring

lemma isFreeP_ricY : IsFreeP ricY ricY' where
  hasDerivAt x hx := by
    refine (((Real.hasDerivAt_cos x).div (hasDerivAt_id x) hx).neg.sub
      (Real.hasDerivAt_sin x)).congr_deriv ?_
    simp only [ricY', id]
    field_simp
    ring
  hasDerivAt' x hx := by
    refine ((((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx).add
      ((Real.hasDerivAt_cos x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx))).sub
      (Real.hasDerivAt_cos x)).congr_deriv ?_
    simp only [ricY, id]
    field_simp
    ring

/-- The two free waves are independent: `ĵ ŷ' - ĵ' ŷ = 1`. -/
lemma ricJ_mul_ricY' {x : ℝ} (hx : x ≠ 0) : ricJ x * ricY' x - ricJ' x * ricY x = 1 := by
  rw [ricJ, ricJ', ricY, ricY']
  have h := Real.sin_sq_add_cos_sq x
  field_simp
  linear_combination x ^ 3 * h

/-! ## B. The wave of a short-range potential -/

namespace ShortRange

variable (S : ShortRange)

/-- Initial data of the wave: `1` without a core, `∫_c^r t⁻⁴ dt` with one, so that it vanishes at
the core. -/
noncomputable def pStart (r : ℝ) : ℝ :=
  if S.core = 0 then 1 else ∫ t in S.core..r, (max t S.core ^ 4)⁻¹

/-- `r⁴v'` at the start. -/
noncomputable def pFluxStart : ℝ := if S.core = 0 then 0 else 1

lemma continuous_inv_max (h : S.core ≠ 0) : Continuous fun t : ℝ => (max t S.core ^ 4)⁻¹ := by
  have h0 : 0 < S.core := S.core_nonneg.lt_of_ne' h
  exact (by fun_prop : Continuous fun t : ℝ => max t S.core ^ 4).inv₀ fun t =>
    (pow_pos (h0.trans_le (le_max_right _ _)) 4).ne'

lemma hasDerivAt_pStart {r : ℝ} (hr : S.core ≤ r) :
    HasDerivAt S.pStart (S.pFluxStart / r ^ 4) r := by
  by_cases h : S.core = 0
  · have e : S.pStart = fun _ => 1 := funext fun r => ite_eq_left h
    rw [e, pFluxStart, ite_eq_left h, zero_div]
    exact hasDerivAt_const r 1
  · have e : S.pStart = fun r => ∫ t in S.core..r, (max t S.core ^ 4)⁻¹ :=
      funext fun r => ite_eq_right h
    rw [e, pFluxStart, ite_eq_right h, one_div]
    have := ((S.continuous_inv_max h).integral_hasStrictDerivAt S.core r).hasDerivAt
    rwa [max_eq_left hr] at this

lemma continuous_pStart : Continuous S.pStart := by
  by_cases h : S.core = 0
  · have e : S.pStart = fun _ => 1 := funext fun r => ite_eq_left h
    rw [e]; exact continuous_const
  · have e : S.pStart = fun r => ∫ t in S.core..r, (max t S.core ^ 4)⁻¹ :=
      funext fun r => ite_eq_right h
    rw [e]
    exact intervalIntegral.continuous_primitive
      (fun a b => (S.continuous_inv_max h).intervalIntegrable a b) _

/-- **The radial part `v(r)` of the p-wave** at wave number `k`. -/
noncomputable def pWave (k : ℝ) : ℝ → ℝ := regWave (S.coeff k) S.core S.pStart

/-- `r⁴ v'(r)`. -/
noncomputable def pFlux (k r : ℝ) : ℝ := S.pFluxStart + gained (S.coeff k) (S.pWave k) S.core r

lemma continuous_pWave (k : ℝ) : Continuous (S.pWave k) :=
  continuous_regWave (S.coeff_boundedBy k) S.continuous_pStart S.core_nonneg

lemma continuous_pFlux (k : ℝ) : Continuous (S.pFlux k) :=
  continuous_const.add (continuous_gained (S.coeff_boundedBy k) (S.continuous_pWave k) _)

/-- `v' = r⁻⁴ (r⁴v')`. -/
lemma hasDerivAt_pWave (k : ℝ) {r : ℝ} (hr : S.core ≤ r) :
    HasDerivAt (S.pWave k) (S.pFlux k r / r ^ 4) r := by
  have e : S.pWave k = fun r => S.pStart r +
      ∫ t in S.core..r, gainSlope (S.coeff k) (S.pWave k) S.core t :=
    funext (regWave_eq (S.coeff_boundedBy k) S.continuous_pStart S.core_nonneg)
  have h := (S.hasDerivAt_pStart hr).add ((continuous_gainSlope (S.coeff_boundedBy k)
    (S.continuous_pWave k) S.core_nonneg).integral_hasStrictDerivAt S.core r).hasDerivAt
  rw [e]
  refine h.congr_deriv ?_
  rw [gainSlope_of_ge _ _ hr, ← add_div, pFlux]

/-- `(r⁴v')' = r⁴(U - k²)v`, integrated. -/
lemma pFlux_sub (k a b : ℝ) : S.pFlux k b - S.pFlux k a =
    ∫ s in a..b, s ^ 4 * (S.coeff k s * S.pWave k s) := by
  have hi := intervalIntegrable_gained (S.coeff_boundedBy k) (S.continuous_pWave k)
  rw [pFlux, pFlux, add_sub_add_left_eq_sub, gained, gained,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- `(r⁴v')' = r⁴(U - k²)v` where the potential is continuous. -/
lemma hasDerivAt_pFlux (k : ℝ) {r : ℝ} (hc : ContinuousAt S.U r) :
    HasDerivAt (S.pFlux k) (r ^ 4 * (S.coeff k r * S.pWave k r)) r := by
  have e : S.pFlux k = fun x => S.pFlux k 0 +
      ∫ s in (0 : ℝ)..x, s ^ 4 * (S.coeff k s * S.pWave k s) :=
    funext fun x => by rw [← pFlux_sub]; ring
  have hm := (S.coeff_boundedBy k).meas
  have cv := S.continuous_pWave k
  rw [e]
  refine (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_gained (S.coeff_boundedBy k) cv 0 r) ?_ ?_).const_add _
  · exact ((measurable_id.pow_const 4).mul
      (hm.mul cv.measurable)).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (continuousAt_id.pow 4).mul ((hc.sub continuousAt_const).mul cv.continuousAt)

/-- Outside the range only the kinetic term is left. -/
lemma hasDerivWithinAt_pFlux (k : ℝ) {r : ℝ} (hr : S.range ≤ r) :
    HasDerivWithinAt (S.pFlux k) (r ^ 4 * (-k ^ 2 * S.pWave k r)) (Ici r) r := by
  have cg : Continuous fun s => s ^ 4 * (-k ^ 2 * S.pWave k s) := by
    have := S.continuous_pWave k
    fun_prop
  have e : ∀ x ∈ Ici r, S.pFlux k x =
      S.pFlux k r + ∫ s in r..x, s ^ 4 * (-k ^ 2 * S.pWave k s) := fun x hx => by
    have h := S.pFlux_sub k r x
    have h2 : ∫ s in r..x, s ^ 4 * (S.coeff k s * S.pWave k s) =
        ∫ s in r..x, s ^ 4 * (-k ^ 2 * S.pWave k s) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le hx] at hs
      rw [S.coeff_outside k (hr.trans_lt hs.1)]
    rw [← h2, ← h]; ring
  exact (((cg.integral_hasStrictDerivAt r r).hasDerivAt.const_add _).hasDerivWithinAt).congr e
    (e r self_mem_Ici)

/-- Value and flux of the wave never vanish together. -/
theorem pWave_ne_zero_or_pFlux_ne_zero (k : ℝ) {R : ℝ} (hR : 0 < R) (hcR : S.core ≤ R) :
    S.pWave k R ≠ 0 ∨ S.pFlux k R ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hv, hF⟩ := hcon
  have cv := S.continuous_pWave k
  have cF := S.continuous_pFlux k
  have hW := S.coeff_boundedBy k
  set Mk := S.bound + k ^ 2 with hMk
  have hM := hW.nonneg
  -- going inwards from `R`, both stay zero
  have key : ∀ ε, 0 < ε → S.core ≤ ε → ε ≤ R → S.pWave k ε = 0 ∧ S.pFlux k ε = 0 := by
    intro ε hε hcε hεR
    set K := (ε ^ 4)⁻¹ + R ^ 4 * Mk with hK
    have hK0 : 0 ≤ K := by positivity
    set f : ℝ → ℝ := fun t => |S.pWave k (R - t)| + |S.pFlux k (R - t)| with hf
    have cf : Continuous f := by simp only [hf]; fun_prop
    have hint : ∀ t ∈ Icc 0 (R - ε), f t ≤ 0 + K * ∫ s in (0 : ℝ)..t, f s := by
      intro t ht
      have hx : R - t ≤ R := by linarith [ht.1]
      have hεx : ε ≤ R - t := by linarith [ht.2]
      have hsub : ∫ s in (0 : ℝ)..t, f s =
          ∫ s in (R - t)..R, (|S.pWave k s| + |S.pFlux k s|) := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
          (fun s => |S.pWave k s| + |S.pFlux k s|) R
        rw [sub_zero] at this
        exact this
      have i1 : IntervalIntegrable (fun s => |S.pWave k s|) volume (R - t) R :=
        cv.abs.intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => |S.pFlux k s|) volume (R - t) R :=
        cF.abs.intervalIntegrable _ _
      -- the value
      have h1 : |S.pWave k (R - t)| ≤ (ε ^ 4)⁻¹ * ∫ s in (R - t)..R, |S.pFlux k s| := by
        have hd : ∀ x ∈ uIcc (R - t) R, HasDerivAt (S.pWave k) (S.pFlux k x / x ^ 4) x :=
          fun x hx' => by
            rw [uIcc_of_le hx] at hx'
            exact S.hasDerivAt_pWave k (hcε.trans (hεx.trans hx'.1))
        have hc' : ContinuousOn (fun x => S.pFlux k x / x ^ 4) (uIcc (R - t) R) := by
          refine cF.continuousOn.div (by fun_prop) fun x hx' => ?_
          rw [uIcc_of_le hx] at hx'
          exact (pow_pos (hε.trans_le (hεx.trans hx'.1)) 4).ne'
        have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable
        rw [hv, zero_sub] at h2
        rw [← abs_neg, ← h2, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun s hs => ?_)
          (i2.const_mul _)
        have hs0 : ε ≤ s := hεx.trans hs.1.le
        rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
        gcongr
      -- the flux
      have h3 : |S.pFlux k (R - t)| ≤ R ^ 4 * Mk * ∫ s in (R - t)..R, |S.pWave k s| := by
        have h2 := S.pFlux_sub k (R - t) R
        rw [hF, zero_sub] at h2
        rw [← abs_neg, h2, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun s hs => ?_)
          (i1.const_mul _)
        have hs0 : 0 ≤ s := hε.le.trans (hεx.trans hs.1.le)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ s ^ 4), mul_assoc]
        refine mul_le_mul (by gcongr; exact hs.2) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (hW.abs_le s) (abs_nonneg _)
      have j1 : 0 ≤ ∫ s in (R - t)..R, |S.pWave k s| :=
        intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _
      have j2 : 0 ≤ ∫ s in (R - t)..R, |S.pFlux k s| :=
        intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _
      rw [zero_add, hsub, intervalIntegral.integral_add i1 i2]
      have hε4 : 0 ≤ (ε ^ 4)⁻¹ := by positivity
      have hRM : 0 ≤ R ^ 4 * Mk := by positivity
      simp only [hf]
      nlinarith [mul_nonneg hε4 j1, mul_nonneg hRM j2]
    have h := le_mul_exp_of_le_integral cf hK0 hint (right_mem_Icc.2 (by linarith : 0 ≤ R - ε))
    rw [zero_mul] at h
    simp only [hf, sub_sub_cancel] at h
    have a1 := abs_nonneg (S.pWave k ε)
    have a2 := abs_nonneg (S.pFlux k ε)
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  -- which contradicts the start
  by_cases hc : S.core = 0
  · have h1 : S.pWave k 0 = 1 := by
      rw [pWave, regWave_eq hW S.continuous_pStart S.core_nonneg, pStart, ite_eq_left hc, hc]
      simp
    have h2 : Tendsto (S.pWave k) (𝓝[>] 0) (𝓝 (S.pWave k 0)) :=
      (cv.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (S.pWave k) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with x hx
      exact (key x hx.1 (hc ▸ hx.1.le) hx.2.le).1.symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [h1] at h4
    exact one_ne_zero h4
  · have h1 := (key S.core (S.core_nonneg.lt_of_ne' hc) le_rfl hcR).2
    rw [pFlux, gained_self, add_zero, pFluxStart, ite_eq_right hc] at h1
    exact one_ne_zero h1

/-! ## C. Outside the range -/

/-- The combination `u ∂ᵣf(kr) - u' f(kr)` with `u = r²v`, which does not depend on `r` outside the
range when `f` is a free wave. -/
noncomputable def pMatch (f f' : ℝ → ℝ) (k r : ℝ) : ℝ :=
  r ^ 2 * S.pWave k r * (k * f' (k * r)) -
    (2 * r * S.pWave k r + S.pFlux k r / r ^ 2) * f (k * r)

variable {S} in
lemma pMatch_eq {f f' : ℝ → ℝ} (hf : IsFreeP f f') {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) {r : ℝ}
    (hr : S.range ≤ r) : S.pMatch f f' k r = S.pMatch f f' k S.range := by
  have d : ∀ x, S.range ≤ x → HasDerivWithinAt (S.pMatch f f' k) 0 (Ici x) x := fun x hx => by
    have hx0 : x ≠ 0 := (hR.trans_le hx).ne'
    have hkx : k * x ≠ 0 := mul_ne_zero hk hx0
    have l : HasDerivAt (fun r => k * r) (k * 1) x := (hasDerivAt_id x).const_mul k
    have e1 : HasDerivAt (fun r => f (k * r)) (f' (k * x) * (k * 1)) x :=
      (hf.hasDerivAt _ hkx).comp x l
    have e2 : HasDerivAt (fun r => f' (k * r)) ((2 / (k * x) ^ 2 - 1) * f (k * x) * (k * 1)) x :=
      (hf.hasDerivAt' _ hkx).comp x l
    have ev := (S.hasDerivAt_pWave k (S.core_le.trans hx)).hasDerivWithinAt (s := Ici x)
    have eF := S.hasDerivWithinAt_pFlux k hx
    have p2 := (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Ici x)
    have p1 : HasDerivWithinAt (fun r : ℝ => 2 * r) (2 * 1) (Ici x) x :=
      ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt
    refine (((p2.mul ev).mul (e2.hasDerivWithinAt.const_mul k)).sub
      (((p1.mul ev).add (eF.div p2 (pow_ne_zero 2 hx0))).mul e1.hasDerivWithinAt)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply]
    field_simp
    ring
  have cn : ContinuousOn (S.pMatch f f' k) (Icc S.range r) := fun x hx => by
    have hx0 : x ≠ 0 := (hR.trans_le hx.1).ne'
    have hkx : k * x ≠ 0 := mul_ne_zero hk hx0
    have l : ContinuousAt (fun r => k * r) x := (continuous_const.mul continuous_id).continuousAt
    have e1 : ContinuousAt (fun r => f (k * r)) x :=
      ContinuousAt.comp (f := fun r => k * r) (hf.hasDerivAt _ hkx).continuousAt l
    have e2 : ContinuousAt (fun r => f' (k * r)) x :=
      ContinuousAt.comp (f := fun r => k * r) (hf.hasDerivAt' _ hkx).continuousAt l
    have ev := (S.continuous_pWave k).continuousAt (x := x)
    have eF := (S.continuous_pFlux k).continuousAt (x := x)
    have p1 : ContinuousAt (fun r : ℝ => 2 * r) x :=
      (continuous_const.mul continuous_id).continuousAt
    have p2 : ContinuousAt (fun r : ℝ => r ^ 2) x := (continuous_pow 2).continuousAt
    exact (((p2.mul ev).mul (continuousAt_const.mul e2)).sub
      (((p1.mul ev).add (eF.div p2 (pow_ne_zero 2 hx0))).mul e1)).continuousWithinAt
  exact constant_of_has_deriv_right_zero cn (fun x hx => d x hx.1) r (right_mem_Icc.2 hr)

/-- The coefficient of `ĵ(kr)` in the outside wave. -/
noncomputable def pCos (k : ℝ) : ℝ := S.pMatch ricY ricY' k S.range / k

/-- Minus the coefficient of `ŷ(kr)` in the outside wave. -/
noncomputable def pSin (k : ℝ) : ℝ := S.pMatch ricJ ricJ' k S.range / k

section Outside

variable {S} {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range)
include hk hR

/-- **The p-wave outside the range**: `r² v(r) = C ĵ(kr) - D ŷ(kr)`, with the slope to match. For
large `r` this is `sin(kr - π/2 + δ₁)` times a constant, with `tan δ₁ = D/C`. -/
theorem pWave_outside {r : ℝ} (hr : S.range ≤ r) :
    r ^ 2 * S.pWave k r = S.pCos k * ricJ (k * r) - S.pSin k * ricY (k * r) ∧
      2 * r * S.pWave k r + S.pFlux k r / r ^ 2 =
        k * (S.pCos k * ricJ' (k * r) - S.pSin k * ricY' (k * r)) := by
  have hw := ricJ_mul_ricY' (mul_ne_zero hk (hR.trans_le hr).ne')
  have h1 := pMatch_eq isFreeP_ricY hk hR hr
  have h2 := pMatch_eq isFreeP_ricJ hk hR hr
  have c1 : S.pCos k * k = S.pMatch ricY ricY' k r := by
    rw [pCos, div_mul_cancel₀ _ hk, h1]
  have c2 : S.pSin k * k = S.pMatch ricJ ricJ' k r := by
    rw [pSin, div_mul_cancel₀ _ hk, h2]
  rw [pMatch] at c1 c2
  constructor
  · refine mul_right_cancel₀ hk ?_
    linear_combination (-(r ^ 2 * S.pWave k r * k)) * hw - ricJ (k * r) * c1 + ricY (k * r) * c2
  · linear_combination (-(2 * r * S.pWave k r + S.pFlux k r / r ^ 2)) * hw - ricJ' (k * r) * c1 +
      ricY' (k * r) * c2

/-- The outside wave is never zero. -/
lemma pCos_sq_add_pSin_sq_pos : 0 < S.pCos k ^ 2 + S.pSin k ^ 2 := by
  by_contra h
  have h1 : S.pCos k = 0 := by nlinarith [sq_nonneg (S.pCos k), sq_nonneg (S.pSin k)]
  have h2 : S.pSin k = 0 := by nlinarith [sq_nonneg (S.pCos k), sq_nonneg (S.pSin k)]
  obtain ⟨e1, e2⟩ := pWave_outside hk hR le_rfl
  rw [h1, h2] at e1 e2
  have hR0 := hR.ne'
  have hv : S.pWave k S.range = 0 := by
    have : S.range ^ 2 * S.pWave k S.range = 0 := by rw [e1]; ring
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hR0)
  have hF : S.pFlux k S.range = 0 := by
    rw [hv] at e2
    have : S.pFlux k S.range / S.range ^ 2 = 0 := by linarith
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero 2 hR0)
  exact (S.pWave_ne_zero_or_pFlux_ne_zero k hR S.core_le).elim (fun h => h hv) fun h => h hF

end Outside

/-! ## D. The amplitude -/

/-- **The p-wave amplitude** `f₁ = (D/k)/(C - iD) = e^{iδ₁} sin δ₁/k`. -/
noncomputable def pAmplitude (k : ℝ) : ℂ := (S.pSin k / k : ℝ) / (S.pCos k - Complex.I * S.pSin k)

lemma normSq_pDenominator (k : ℝ) :
    ‖(S.pCos k - Complex.I * S.pSin k : ℂ)‖ ^ 2 = S.pCos k ^ 2 + S.pSin k ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma norm_pAmplitude_sq (k : ℝ) : ‖S.pAmplitude k‖ ^ 2 =
    (S.pSin k / k) ^ 2 / (S.pCos k ^ 2 + S.pSin k ^ 2) := by
  rw [pAmplitude, norm_div, div_pow, normSq_pDenominator, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

section Amplitude

variable {S} {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range)
include hk hR

/-- Outside the range a multiple of `r²v` is the incoming p-wave `ĵ(kr)` plus
`k f₁ e^{ikr}(1/kr - i)`, a wave that only goes outwards. -/
theorem pAmplitude_wave {r : ℝ} (hr : S.range ≤ r) :
    ((r ^ 2 * S.pWave k r : ℝ) : ℂ) / (S.pCos k - Complex.I * S.pSin k) =
      (ricJ (k * r) : ℝ) + k * S.pAmplitude k *
        (Complex.exp (Complex.I * (k * r : ℝ)) * (1 / (k * r : ℝ) - Complex.I)) := by
  have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hd : (S.pCos k - Complex.I * S.pSin k : ℂ) ≠ 0 := fun h => by
    have h1 := S.normSq_pDenominator k
    rw [h, norm_zero, zero_pow two_ne_zero] at h1
    exact (pCos_sq_add_pSin_sq_pos hk hR).ne h1
  have h0 : ((r ^ 2 * S.pWave k r : ℝ) : ℂ) =
      S.pCos k * (ricJ (k * r) : ℂ) - S.pSin k * (ricY (k * r) : ℂ) := by
    rw [(pWave_outside hk hR hr).1]; push_cast; ring
  have h1 : (k : ℂ) * S.pAmplitude k * (S.pCos k - Complex.I * S.pSin k) = S.pSin k := by
    rw [pAmplitude, mul_assoc, div_mul_cancel₀ _ hd]; push_cast; field_simp
  have h2 : Complex.exp (Complex.I * (k * r : ℝ)) * (1 / (k * r : ℝ) - Complex.I) =
      Complex.I * (ricJ (k * r) : ℂ) - (ricY (k * r) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ricJ,
      ricY]
    push_cast
    field_simp
    linear_combination (-(k * r) * Complex.sin (k * r) : ℂ) * Complex.I_sq
  rw [div_eq_iff hd, h0, h2]
  linear_combination (-(Complex.I * (ricJ (k * r) : ℂ) - (ricY (k * r) : ℂ))) * h1

/-- **Optical theorem** for the p-wave: `Im f₁ = k|f₁|²`. -/
theorem im_pAmplitude : (S.pAmplitude k).im = k * ‖S.pAmplitude k‖ ^ 2 := by
  have hj := (pCos_sq_add_pSin_sq_pos hk hR).ne'
  have h2 : (S.pAmplitude k).im =
      S.pSin k / k * S.pSin k / (S.pCos k ^ 2 + S.pSin k ^ 2) := by
    rw [pAmplitude, Complex.div_im, ← Complex.sq_norm, normSq_pDenominator]
    simp
    ring
  rw [norm_pAmplitude_sq, h2]
  field_simp

/-- **Unitarity**: `|f₁|² ≤ 1/k²`, whatever the potential. -/
theorem pAmplitude_le : ‖S.pAmplitude k‖ ^ 2 ≤ 1 / k ^ 2 := by
  have h := pCos_sq_add_pSin_sq_pos hk hR
  rw [norm_pAmplitude_sq, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (S.pCos k))]

end Amplitude

/-! ## E. Zero energy: the scattering volume -/

/-- Value of the zero-energy wave far away. It is zero at a p-wave resonance. -/
noncomputable def pFar : ℝ := S.pWave 0 S.range + S.pFlux 0 S.range / (3 * S.range ^ 3)

/-- **The scattering volume** `V_p`: outside the range the zero-energy p-wave is
`(x·e)(1 - 3V_p/r³)` times a constant. It is meaningful away from a resonance, `S.pFar ≠ 0`. -/
noncomputable def scatteringVolume : ℝ := S.pFlux 0 S.range / (9 * S.pFar)

variable {S} in
/-- The zero-energy wave outside the range. -/
theorem pWave_zero_eq (hR : 0 < S.range) (hA : S.pFar ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    S.pWave 0 r = S.pFar * (1 - 3 * S.scatteringVolume / r ^ 3) := by
  have hF : ∀ x, S.range ≤ x → S.pFlux 0 x = S.pFlux 0 S.range := fun x hx => by
    refine constant_of_has_deriv_right_zero (S.continuous_pFlux 0).continuousOn (fun y hy => ?_) x
      (right_mem_Icc.2 hx)
    exact (S.hasDerivWithinAt_pFlux 0 hy.1).congr_deriv (by simp)
  set F := S.pFlux 0 S.range with hFdef
  have d : ∀ x, S.range ≤ x → HasDerivAt (fun r => S.pWave 0 r + F / 3 * (r ^ 3)⁻¹) 0 x :=
    fun x hx => by
      have hx0 : x ≠ 0 := (hR.trans_le hx).ne'
      refine ((S.hasDerivAt_pWave 0 (S.core_le.trans hx)).add
        (((hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx0)).const_mul (F / 3))).congr_deriv ?_
      rw [hF x hx]
      field_simp
      ring
  have h := constant_of_has_deriv_right_zero
    (fun x hx => (d x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (d x hx.1).hasDerivWithinAt) r (right_mem_Icc.2 hr)
  have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
  have hR0 := hR.ne'
  have e : S.pFar = S.pWave 0 S.range + F / 3 * (S.range ^ 3)⁻¹ := by
    rw [pFar, ← hFdef]; field_simp
  rw [← e] at h
  rw [scatteringVolume, ← hFdef]
  have h' : S.pWave 0 r = S.pFar - F / 3 * (r ^ 3)⁻¹ := by linarith
  rw [h']
  field_simp
  ring

variable {S} in
/-- **The scattering volume is unique**: if the zero-energy wave is `C(1 - 3b/r³)` outside the range
with `C ≠ 0`, then `b = V_p`. -/
theorem eq_scatteringVolume (hR : 0 < S.range) {b C : ℝ} (hC : C ≠ 0)
    (h : ∀ r, S.range ≤ r → S.pWave 0 r = C * (1 - 3 * b / r ^ 3)) :
    S.pFar ≠ 0 ∧ b = S.scatteringVolume := by
  have hR0 := hR.ne'
  -- compare values and slopes at the range
  have hd : HasDerivWithinAt (S.pWave 0) (C * (9 * b / S.range ^ 4)) (Ici S.range) S.range := by
    have h1 : HasDerivAt (fun r : ℝ => C * (1 - 3 * b * (r ^ 3)⁻¹))
        (C * (9 * b / S.range ^ 4)) S.range := by
      refine ((((hasDerivAt_pow 3 S.range).inv (pow_ne_zero 3 hR0)).const_mul
        (3 * b)).const_sub 1 |>.const_mul C).congr_deriv ?_
      field_simp
      ring
    exact h1.hasDerivWithinAt.congr (fun x hx => by rw [h x hx, div_eq_mul_inv])
      (by rw [h _ le_rfl, div_eq_mul_inv])
  have hu := (uniqueDiffWithinAt_Ici S.range).eq_deriv _ hd
    (S.hasDerivAt_pWave 0 S.core_le).hasDerivWithinAt
  have hF : S.pFlux 0 S.range = 9 * b * C := by
    field_simp at hu
    linarith
  have hA : S.pFar = C := by
    rw [pFar, hF, h _ le_rfl]
    field_simp
    ring
  refine ⟨hA ▸ hC, ?_⟩
  rw [scatteringVolume, hA, hF]
  field_simp

end ShortRange

/-- **A hard sphere has the scattering volume `R³/3`.** -/
theorem hardSphere_scatteringVolume {R : ℝ} (hR : 0 < R) :
    (hardSphere R hR.le).pFar ≠ 0 ∧ (hardSphere R hR.le).scatteringVolume = R ^ 3 / 3 := by
  have h1 : (hardSphere R hR.le).pWave 0 R = 0 := by
    rw [ShortRange.pWave, regWave_eq ((hardSphere R hR.le).coeff_boundedBy 0)
      (hardSphere R hR.le).continuous_pStart (hardSphere R hR.le).core_nonneg, ShortRange.pStart,
      ite_eq_right (by exact hR.ne')]
    simp
  have h2 : (hardSphere R hR.le).pFlux 0 R = 1 := by
    have : gained ((hardSphere R hR.le).coeff 0) ((hardSphere R hR.le).pWave 0) R R = 0 :=
      gained_self _ _ _
    rw [ShortRange.pFlux, ShortRange.pFluxStart, ite_eq_right (by exact hR.ne')]
    simp
  have h3 : (hardSphere R hR.le).pFar = 1 / (3 * R ^ 3) := by
    rw [ShortRange.pFar, hardSphere_range, h1, h2, zero_add]
  refine ⟨by rw [h3]; positivity, ?_⟩
  rw [ShortRange.scatteringVolume, h3, hardSphere_range, h2]
  field_simp
  norm_num

namespace ShortRange

variable (S : ShortRange)

/-! ## F. The threshold law -/

/-- `kR → 0` as `k → 0`. -/
lemma tendsto_mul_range {R : ℝ} (hR : 0 < R) : Tendsto (fun k : ℝ => k * R) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun k : ℝ => k * R) (𝓝 0) (𝓝 (0 * R)) :=
      (by fun_prop : Continuous fun k : ℝ => k * R).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with k hk using mul_ne_zero hk hR.ne'

/-- `(sin x - x cos x)/x³ → 1/3`. -/
lemma tendsto_ricJ_div : Tendsto (fun x => ricJ x / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have h0 : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    have := continuous_abs.tendsto (0 : ℝ)
    rw [abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with x hx hx1
  have hx : x ≠ 0 := hx
  have hx1 : |x| ≤ 1 := by simpa using hx1
  have hs := Real.sin_bound hx1
  have hc := Real.cos_bound hx1
  have hpos : 0 < |x| := abs_pos.2 hx
  have e : ricJ x / x ^ 2 - 1 / 3 =
      ((Real.sin x - (x - x ^ 3 / 6)) - x * (Real.cos x - (1 - x ^ 2 / 2))) / x ^ 3 := by
    rw [ricJ]; field_simp; ring
  rw [e, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
  have h1 := abs_sub (Real.sin x - (x - x ^ 3 / 6)) (x * (Real.cos x - (1 - x ^ 2 / 2)))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hc hpos.le
  have h3 : |x| ^ 5 ≤ |x| ^ 4 := pow_le_pow_of_le_one hpos.le hx1 (by norm_num)
  have h4 : 0 ≤ |x| ^ 5 := by positivity
  nlinarith

/-- `ĵ'(x)/x → 2/3`. -/
lemma tendsto_ricJ'_div : Tendsto (fun x => ricJ' x / x) (𝓝[≠] 0) (𝓝 (2 / 3)) := by
  have h1 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_sin_mul_div 1
  have h := h1.sub tendsto_ricJ_div
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  rw [ricJ, ricJ']
  field_simp
  ring

/-- `x ŷ(x) → -1` and `x² ŷ'(x) → 1`. -/
lemma tendsto_ricY : Tendsto (fun x => x * ricY x) (𝓝[≠] 0) (𝓝 (-1)) ∧
    Tendsto (fun x => x ^ 2 * ricY' x) (𝓝[≠] 0) (𝓝 1) := by
  constructor
  · have h : Tendsto (fun x : ℝ => -Real.cos x - x * Real.sin x) (𝓝[≠] 0)
        (𝓝 (-Real.cos 0 - 0 * Real.sin 0)) :=
      ((by fun_prop : Continuous fun x : ℝ => -Real.cos x - x * Real.sin x).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simp only [Real.cos_zero, zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x ≠ 0 := hx
    rw [ricY]; field_simp
  · have h : Tendsto (fun x : ℝ => x * Real.sin x + Real.cos x - x ^ 2 * Real.cos x) (𝓝[≠] 0)
        (𝓝 (0 * Real.sin 0 + Real.cos 0 - 0 ^ 2 * Real.cos 0)) :=
      ((by fun_prop : Continuous fun x : ℝ =>
        x * Real.sin x + Real.cos x - x ^ 2 * Real.cos x).tendsto 0).mono_left nhdsWithin_le_nhds
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x ≠ 0 := hx
    rw [ricY']; field_simp

/-- Value and flux at the range tend to those at zero energy. -/
lemma tendsto_pWave_pFlux : Tendsto (fun k => S.pWave k S.range) (𝓝 0) (𝓝 (S.pWave 0 S.range)) ∧
    Tendsto (fun k => S.pFlux k S.range) (𝓝 0) (𝓝 (S.pFlux 0 S.range)) := by
  have h0 : BoundedBy (S.coeff 0) (S.bound + 1) := by
    refine ⟨(S.coeff_boundedBy 0).meas, fun s => ((S.coeff_boundedBy 0).abs_le s).trans ?_⟩
    norm_num
  obtain ⟨C, -, hC⟩ := exists_regWave_sub_le h0 S.continuous_pStart S.core_nonneg S.core_le
  have key : ∀ k : ℝ, |k| ≤ 1 → |S.pWave k S.range - S.pWave 0 S.range| ≤ k ^ 2 * C ∧
      |S.pFlux k S.range - S.pFlux 0 S.range| ≤ k ^ 2 * C := fun k hk => by
    have h1 : BoundedBy (S.coeff k) (S.bound + 1) := by
      refine ⟨(S.coeff_boundedBy k).meas, fun s => ((S.coeff_boundedBy k).abs_le s).trans ?_⟩
      have := (sq_le_one_iff_abs_le_one k).2 hk
      linarith
    have h := hC (S.coeff k) (k ^ 2) h1 fun s => by simp [coeff]
    refine ⟨h.1, ?_⟩
    rw [pFlux, pFlux, add_sub_add_left_eq_sub]
    exact h.2
  exact ⟨tendsto_of_sq_bound fun k hk => (key k hk).1, tendsto_of_sq_bound fun k hk => (key k hk).2⟩

section Threshold

variable {S} (hR : 0 < S.range)
include hR

/-- At low energy `D/k → -r⁴v'/3`, taken from the zero-energy wave. -/
lemma tendsto_pSin_div : Tendsto (fun k => S.pSin k / k) (𝓝[≠] 0) (𝓝 (-S.pFlux 0 S.range / 3)) := by
  have hR0 := hR.ne'
  obtain ⟨hv, hF⟩ := S.tendsto_pWave_pFlux
  replace hv := hv.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  replace hF := hF.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hs := tendsto_mul_range hR
  have j1 := (tendsto_ricJ_div.comp hs).mul_const (S.range ^ 2)
  have j2 := (tendsto_ricJ'_div.comp hs).mul_const S.range
  have h := ((hv.const_mul (S.range ^ 2)).mul j2).sub
    (((hv.const_mul (2 * S.range)).add (hF.div_const (S.range ^ 2))).mul j1)
  have e : S.range ^ 2 * S.pWave 0 S.range * (2 / 3 * S.range) -
      (2 * S.range * S.pWave 0 S.range + S.pFlux 0 S.range / S.range ^ 2) *
        (1 / 3 * S.range ^ 2) = -S.pFlux 0 S.range / 3 := by field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  simp only [Function.comp_apply, pSin, pMatch]
  field_simp

/-- At low energy `k²C → 3v(∞)`. -/
lemma tendsto_pCos_mul : Tendsto (fun k => k ^ 2 * S.pCos k) (𝓝[≠] 0) (𝓝 (3 * S.pFar)) := by
  have hR0 := hR.ne'
  obtain ⟨hv, hF⟩ := S.tendsto_pWave_pFlux
  replace hv := hv.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  replace hF := hF.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hs := tendsto_mul_range hR
  have j1 := (tendsto_ricY.1.comp hs).div_const S.range
  have j2 := (tendsto_ricY.2.comp hs).div_const (S.range ^ 2)
  have h := ((hv.const_mul (S.range ^ 2)).mul j2).sub
    (((hv.const_mul (2 * S.range)).add (hF.div_const (S.range ^ 2))).mul j1)
  have e : S.range ^ 2 * S.pWave 0 S.range * (1 / S.range ^ 2) -
      (2 * S.range * S.pWave 0 S.range + S.pFlux 0 S.range / S.range ^ 2) *
        (-1 / S.range) = 3 * S.pFar := by rw [pFar]; field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  simp only [Function.comp_apply, pCos, pMatch]
  field_simp

variable (hA : S.pFar ≠ 0)
include hA

omit hR in
lemma neg_pFlux_div : -S.pFlux 0 S.range / 3 / (3 * S.pFar) = -S.scatteringVolume := by
  rw [scatteringVolume]; field_simp; norm_num

/-- **Wigner's threshold law for the p-wave**: `tan δ₁/k³ → -V_p`, with `tan δ₁ = D/C`. The phase
shift vanishes like `k³`, not like `k` as in the s-wave. -/
theorem tendsto_tan_pWave :
    Tendsto (fun k => S.pSin k / S.pCos k / k ^ 3) (𝓝[≠] 0) (𝓝 (-S.scatteringVolume)) := by
  have h := (tendsto_pSin_div hR).div (tendsto_pCos_mul hR) (mul_ne_zero three_ne_zero hA)
  rw [neg_pFlux_div hA] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  simp only [Pi.div_apply]
  field_simp

/-- **The p-wave amplitude at low energy**: `f₁/k² → -V_p`. -/
theorem tendsto_pAmplitude :
    Tendsto (fun k => S.pAmplitude k / (k : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (-S.scatteringVolume : ℝ)) := by
  have h1 : Tendsto (fun k => ((S.pSin k / k : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 ((-S.pFlux 0 S.range / 3 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_pSin_div hR)
  have h2 : Tendsto (fun k => ((k ^ 2 * S.pCos k : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 ((3 * S.pFar : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_pCos_mul hR)
  have hk3 : Tendsto (fun k : ℝ => k ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_pow 3 (M := ℝ)).tendsto 0
    rw [zero_pow three_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun k => ((k ^ 3 * (S.pSin k / k) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (hk3.mul (tendsto_pSin_div hR))
    rw [zero_mul, Complex.ofReal_zero] at this
    exact this
  have h4 := h2.sub (h3.const_mul Complex.I)
  rw [mul_zero, sub_zero] at h4
  have hA' : ((3 * S.pFar : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero three_ne_zero hA
  have h := h1.div h4 hA'
  rw [← Complex.ofReal_div, neg_pFlux_div hA] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := hk
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  have e : ((k ^ 2 * S.pCos k : ℝ) : ℂ) - Complex.I * ((k ^ 3 * (S.pSin k / k) : ℝ) : ℂ) =
      (k : ℂ) ^ 2 * (S.pCos k - Complex.I * S.pSin k) := by
    push_cast; field_simp
  simp only [Pi.div_apply]
  rw [e, pAmplitude, div_div, mul_comm]

end Threshold

end ShortRange

/-! ## G. Cross-sections -/

/-- The scattering amplitude `3f₁ (n·e)` of the p-wave for a beam along the unit vector `e`. -/
noncomputable def pScattering (e : Space3) (f : ℂ) (n : Direction) : ℂ :=
  3 * f * (inner ℝ (n : Space3) e : ℝ)

lemma continuous_pScattering (e : Space3) (f : ℂ) : Continuous (pScattering e f) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (continuous_inner_direction e))

/-- The p-wave is odd. -/
lemma pScattering_neg (e : Space3) (f : ℂ) (n : Direction) :
    pScattering e f (-n) = -pScattering e f n := by
  simp [pScattering]

/-- **`σ = 12π|f₁|²`** for the p-wave of different atoms. -/
theorem totalCrossSection_pScattering {e : Space3} (he : ‖e‖ = 1) (f : ℂ) :
    totalCrossSection (pScattering e f) = 12 * Real.pi * ‖f‖ ^ 2 := by
  have h : ∀ n : Direction, ‖pScattering e f n‖ ^ 2 =
      9 * ‖f‖ ^ 2 * inner ℝ (n : Space3) e ^ 2 := fun n => by
    rw [pScattering, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow, Complex.norm_ofNat]
    norm_num
  simp only [totalCrossSection, h]
  rw [integral_const_mul, integral_inner_sq, he]
  ring

/-- **s-wave and p-wave together**: different atoms have `4π|f₀|² + 12π|f₁|²`, identical bosons only
`8π|f₀|²` and identical fermions only `24π|f₁|²`. -/
theorem crossSection_s_add_p {e : Space3} (he : ‖e‖ = 1) (f₀ f₁ : ℂ) :
    totalCrossSection (fun n => f₀ + pScattering e f₁ n) =
        4 * Real.pi * ‖f₀‖ ^ 2 + 12 * Real.pi * ‖f₁‖ ^ 2 ∧
      identicalCrossSection 1 (fun n => f₀ + pScattering e f₁ n) = 8 * Real.pi * ‖f₀‖ ^ 2 ∧
      identicalCrossSection (-1) (fun n => f₀ + pScattering e f₁ n) =
        24 * Real.pi * ‖f₁‖ ^ 2 := by
  have hb : identicalCrossSection 1 (fun n => f₀ + pScattering e f₁ n) =
      8 * Real.pi * ‖f₀‖ ^ 2 := by
    have h : ∀ n, exchanged 1 (fun n => f₀ + pScattering e f₁ n) n =
        exchanged 1 (fun _ => f₀) n := fun n => by
      simp only [exchanged, pScattering_neg]; push_cast; ring
    have h2 := (identicalCrossSection_const f₀).1
    rw [totalCrossSection_const] at h2
    rw [identicalCrossSection]
    simp only [h]
    rw [identicalCrossSection] at h2
    rw [h2]; ring
  have hf : identicalCrossSection (-1) (fun n => f₀ + pScattering e f₁ n) =
      24 * Real.pi * ‖f₁‖ ^ 2 := by
    have h : ∀ n, exchanged (-1) (fun n => f₀ + pScattering e f₁ n) n =
        exchanged (-1) (pScattering e f₁) n := fun n => by
      simp only [exchanged]; push_cast; ring
    have h2 := identicalCrossSection_of_parity (s := -1) (f := pScattering e f₁)
      (fun n => by rw [pScattering_neg]; push_cast; ring) (by norm_num)
    rw [totalCrossSection_pScattering he] at h2
    rw [identicalCrossSection]
    simp only [h]
    rw [identicalCrossSection] at h2
    rw [h2]; ring
  refine ⟨?_, hb, hf⟩
  have h := identicalCrossSection_add (f := fun n => f₀ + pScattering e f₁ n)
    (continuous_const.add (continuous_pScattering e f₁))
  rw [hb, hf] at h
  linarith

namespace ShortRange

variable {S : ShortRange}

/-- **Identical fermions stop colliding at low energy**: the p-wave cross-section is
`24πV_p² k⁴` to leading order, for every short-range potential away from a p-wave resonance. -/
theorem tendsto_crossSection_fermions (hR : 0 < S.range) (hA : S.pFar ≠ 0) {e : Space3}
    (he : ‖e‖ = 1) :
    Tendsto (fun k => identicalCrossSection (-1)
      (fun n => S.amplitude k + pScattering e (S.pAmplitude k) n) / k ^ 4) (𝓝[≠] 0)
      (𝓝 (24 * Real.pi * S.scatteringVolume ^ 2)) := by
  have h := ((tendsto_pAmplitude hR hA).norm.pow 2).const_mul (24 * Real.pi)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq] at h
  refine h.congr fun k => ?_
  rw [(crossSection_s_add_p he _ _).2.2, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, Even.pow_abs (by decide), mul_div_assoc]

/-- **Bosons keep colliding**: with the same two waves their cross-section tends to `8πa²`. -/
theorem tendsto_crossSection_bosons_s_add_p (hp : S.p 0 S.range ≠ 0) {e : Space3} (he : ‖e‖ = 1) :
    Tendsto (fun k => identicalCrossSection 1
      (fun n => S.amplitude k + pScattering e (S.pAmplitude k) n)) (𝓝[≠] 0)
      (𝓝 (8 * Real.pi * S.scatteringLength ^ 2)) := by
  refine (S.tendsto_crossSection_bosons hp).congr fun k => ?_
  rw [(crossSection_s_add_p he _ _).2.1, crossSectionBosons, norm_mul, mul_pow, Complex.norm_ofNat]
  ring

end ShortRange

end PhyslibColdAtoms.Scattering
