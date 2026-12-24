/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HighWaves

/-!
# How fast an outgoing wave takes its final form

## Overview

A radial wave `S'' + k²S = Q` with a source `|Q| ≤ M/r²` that ends as `f e^{ikr}` does so at the rate
`1/r`: `|S e^{-ikr} - f| ≤ M/(kr)`.

## Key results

* `norm_sub_le_of_ac` : a bound on the change of a complex function from a bound on its slope.
* `outgoing_rate` : **the rate**.

## Hypotheses

The slope of `S` is absolutely continuous and the equation holds almost everywhere, so that the
potential may jump.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- A complex function with a continuous slope is absolutely continuous. -/
lemma ac_of_hasDerivAt_complex {f f' : ℝ → ℂ} {a b : ℝ} (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (uIcc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have h : LipschitzOnWith (Real.toNNReal C) f (uIcc a b) :=
    (convex_uIcc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (Real.le_coe_toNNReal C)
  exact h.absolutelyContinuousOnInterval

/-- A bound on the change of a complex function from a bound on its slope. -/
lemma norm_sub_le_of_ac {f f' : ℝ → ℂ} {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (uIcc a b))
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt f (f' r) r ∧ ‖f' r‖ ≤ g' r) :
    ‖f b - f a‖ ≤ g b - g a := by
  -- turn the difference into a real number
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * (f b - f a) = ‖f b - f a‖ := by
    rcases eq_or_ne (f b - f a) 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨‖f b - f a‖ / (f b - f a), ?_, by field_simp⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have hle : ∀ z : ℂ, |(c * z).re| ≤ ‖z‖ := fun z =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hc, one_mul])
  have hL : LipschitzWith 1 fun z : ℂ => (c * z).re := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re, ← mul_sub]
    exact hle _
  have h := abs_sub_le_of_ac (f := fun r => (c * f r).re) (f' := fun r => (c * f' r).re) hab
    (hL.comp_absolutelyContinuousOnInterval hf) hg hg' (by
      filter_upwards [hd] with r h hr
      obtain ⟨h1, h2⟩ := h hr
      exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h1.const_mul c), (hle _).trans h2⟩)
  have e : (c * f b).re - (c * f a).re = ‖f b - f a‖ := by
    rw [← Complex.sub_re, ← mul_sub, hcz, Complex.ofReal_re]
  rw [e, abs_of_nonneg (norm_nonneg _)] at h
  exact h

section Rate

variable {S S' Q : ℝ → ℂ} {f : ℂ} {k M r₁ : ℝ} (hr₁ : 0 < r₁)
  (hS : ∀ r, r₁ ≤ r → HasDerivAt S (S' r) r)
  (hac : ∀ b, r₁ ≤ b → AbsolutelyContinuousOnInterval S' r₁ b)
  (hQ : ∀ᵐ r, r₁ < r → HasDerivAt S' (Q r - k ^ 2 * S r) r ∧ ‖Q r‖ ≤ M / r ^ 2)
include hr₁ hS hac hQ

/-- The two parts of the wave, going out and coming in, change only through the source. -/
private lemma norm_part_sub_le {κ : ℝ} (hκ : κ ^ 2 = k ^ 2) {a b : ℝ} (ha : r₁ ≤ a) (hab : a ≤ b) :
    ‖(S' b - Complex.I * κ * S b) * Complex.exp (Complex.I * (κ * b : ℝ)) -
      (S' a - Complex.I * κ * S a) * Complex.exp (Complex.I * (κ * a : ℝ))‖ ≤ M / a - M / b := by
  have hsub : uIcc a b ⊆ uIcc r₁ b := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha
  have a1 := (hac b (ha.trans hab)).mono hsub
  have hge : ∀ x ∈ uIcc a b, r₁ ≤ x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact ha.trans hx.1
  have a2 : AbsolutelyContinuousOnInterval S a b :=
    ac_of_hasDerivAt_complex (fun x hx => hS x (hge x hx)) a1.continuousOn
  have hE : ∀ x : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (κ * r : ℝ)))
      (Complex.exp (Complex.I * (κ * x : ℝ)) * (Complex.I * κ)) x := fun x => by
    have h1 : HasDerivAt (fun r : ℝ => Complex.I * ((κ * r : ℝ) : ℂ)) (Complex.I * κ) x := by
      have h2 := ((hasDerivAt_id' x).const_mul κ).ofReal_comp.const_mul Complex.I
      simpa using h2
    exact h1.cexp
  have a3 : AbsolutelyContinuousOnInterval (fun r : ℝ => Complex.exp (Complex.I * (κ * r : ℝ))) a b :=
    ac_of_hasDerivAt_complex (fun x _ => hE x) (by fun_prop)
  have hκ' : (κ : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast hκ
  have h := norm_sub_le_of_ac
    (f := fun r => (S' r - Complex.I * κ * S r) * Complex.exp (Complex.I * (κ * r : ℝ)))
    (f' := fun r => Q r * Complex.exp (Complex.I * (κ * r : ℝ))) (g := fun r => -(M / r))
    (g' := fun r => M / r ^ 2) hab ((a1.sub (a2.const_smul (Complex.I * κ))).smul a3)
    (fun x hx => by
      have hx0 : x ≠ 0 := (hr₁.trans_le (hge x hx)).ne'
      refine ((hasDerivAt_const x M).div (hasDerivAt_id' x) hx0).neg.congr_deriv ?_
      ring)
    (continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (hr₁.trans_le (hge x hx)).ne')
    (by
      filter_upwards [hQ] with r hr hrab
      obtain ⟨h1, h2⟩ := hr (ha.trans_lt hrab.1)
      refine ⟨?_, ?_⟩
      · refine ((h1.sub ((hS r (ha.trans hrab.1.le)).const_mul (Complex.I * κ))).mul (hE r)).congr_deriv ?_
        simp only [Pi.sub_apply]
        linear_combination (S r * Complex.exp (Complex.I * (κ * r : ℝ))) * hκ' -
          κ ^ 2 * S r * Complex.exp (Complex.I * (κ * r : ℝ)) * Complex.I_sq
      · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2)
  linarith

private lemma norm_part_limit_le {κ : ℝ} (hκ : κ ^ 2 = k ^ 2) {z : ℂ} {a : ℝ} (ha : r₁ ≤ a)
    (hz : Tendsto (fun b => (S' b - Complex.I * κ * S b) * Complex.exp (Complex.I * (κ * b : ℝ))) atTop
      (𝓝 z)) :
    ‖z - (S' a - Complex.I * κ * S a) * Complex.exp (Complex.I * (κ * a : ℝ))‖ ≤ M / a := by
  have h1 : Tendsto (fun b : ℝ => M / a - M / b) atTop (𝓝 (M / a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h1
  refine le_of_tendsto_of_tendsto (hz.sub_const _).norm h1 ?_
  filter_upwards [eventually_ge_atTop a] with b hb using norm_part_sub_le hr₁ hS hac hQ hκ ha hb

/-- **The rate**: a wave with a source `|Q| ≤ M/r²` that ends as `f e^{ikr}` is that close to it from
the distance `r` on. -/
theorem outgoing_rate (hk : 0 < k)
    (hf : Tendsto (fun r => S r * Complex.exp (-(Complex.I * (k * r : ℝ)))) atTop (𝓝 f))
    (h0 : Tendsto (fun r => S' r - Complex.I * k * S r) atTop (𝓝 0)) {r : ℝ} (hr : r₁ ≤ r) :
    ‖S r * Complex.exp (-(Complex.I * (k * r : ℝ))) - f‖ ≤ M / (k * r) := by
  have hr0 := hr₁.trans_le hr
  have n1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℝ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have e1 : ∀ x : ℝ, Complex.exp (Complex.I * ((-k * x : ℝ) : ℂ)) = Complex.exp (-(Complex.I * (k * x : ℝ))) :=
    fun x => by congr 1; push_cast; ring
  have t0 : ∀ κ : ℝ, Tendsto (fun b => (S' b - Complex.I * k * S b) * Complex.exp (Complex.I * (κ * b : ℝ)))
      atTop (𝓝 0) := fun κ => by
    refine squeeze_zero_norm (fun b => le_of_eq ?_) (by simpa using h0.norm)
    rw [norm_mul, n1, mul_one]
  have t1 := norm_part_limit_le hr₁ hS hac hQ rfl hr (t0 k)
  have t2 := norm_part_limit_le hr₁ hS hac hQ (κ := -k) (neg_sq k) hr (z := 2 * Complex.I * k * f) (by
    have h2 := (t0 (-k)).add (hf.const_mul (2 * Complex.I * k))
    rw [zero_add] at h2
    refine h2.congr fun b => ?_
    rw [e1]
    push_cast
    ring)
  have hE : Complex.exp (Complex.I * (k * r : ℝ)) * Complex.exp (-(Complex.I * (k * r : ℝ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have key : 2 * Complex.I * k * (S r * Complex.exp (-(Complex.I * (k * r : ℝ))) - f) =
      -(2 * Complex.I * k * f - (S' r - Complex.I * ((-k : ℝ) : ℂ) * S r) *
        Complex.exp (Complex.I * (-k * r : ℝ))) +
      (0 - (S' r - Complex.I * k * S r) * Complex.exp (Complex.I * (k * r : ℝ))) *
        Complex.exp (-(Complex.I * (k * r : ℝ))) ^ 2 := by
    rw [e1]
    push_cast at hE ⊢
    linear_combination ((S' r - Complex.I * k * S r) * Complex.exp (-(Complex.I * (k * r)))) * hE
  have h3 : ‖2 * Complex.I * k * (S r * Complex.exp (-(Complex.I * (k * r : ℝ))) - f)‖ ≤ M / r + M / r := by
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]; exact t2
    · rw [norm_mul, norm_pow, ← e1, n1, one_pow, mul_one]; exact t1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hk.le,
    Complex.norm_ofNat] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 : M / r + M / r = 2 * M / r := by ring
  rw [h4, le_div_iff₀ hr0] at h3
  linarith

end Rate

end PhyslibColdAtoms.Scattering
