/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AmplitudeFlow
import PhyslibColdAtoms.Scattering.HighWaves

/-!
# One radial wave that vanishes at the core

## Overview

Two facts about the radial equation `u'' = W u` beyond a radius `c`, for a coefficient `W` that may
jump.

1. A solution that vanishes at `c` is a multiple of the regular one: the combination `a u' - a' u`
   is constant, and if it were not zero, `a` would stay away from zero at `c`. Nothing is assumed on
   how fast `a` vanishes.
2. A real solution that is a free wave far away is a standing wave, so no multiple of it other than
   zero can only go out.

## Key results

* `RadialSolution` : a solution beyond `c`, with an absolutely continuous slope.
* `RadialSolution.wronskian_eq_zero`, `RadialSolution.exists_eq_mul` : the first fact.
* `eq_zero_of_outgoing` : the second.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- A solution of `u'' = W u` beyond the radius `c`, with the slope `p`. -/
structure RadialSolution (W : ℝ → ℝ) (c : ℝ) (u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, c < r → HasDerivAt u (p r) r
  ac : ∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval p x y
  eq : ∀ᵐ r, c < r → HasDerivAt p (W r * u r) r

namespace RadialSolution

variable {W u p a a' : ℝ → ℝ} {c : ℝ}

lemma neg (h : RadialSolution W c u p) : RadialSolution W c (fun r => -u r) fun r => -p r where
  hasDerivAt r hr := (h.hasDerivAt r hr).neg
  ac x hx y hy := (h.ac x hx y hy).neg
  eq := by
    filter_upwards [h.eq] with r hr h1
    exact (hr h1).neg.congr_deriv (by ring)

lemma ac_value (h : RadialSolution W c u p) {x y : ℝ} (hx : c < x) (hy : c < y) :
    AbsolutelyContinuousOnInterval u x y :=
  absolutelyContinuous_of_hasDerivAt (fun z hz => h.hasDerivAt z ((lt_min hx hy).trans_le hz.1))
    (h.ac x hx y hy).continuousOn

/-- An absolutely continuous function with zero slope almost everywhere is constant. -/
private lemma eq_of_ac {f : ℝ → ℝ} (hf : ∀ x, c < x → ∀ y, c < y → AbsolutelyContinuousOnInterval f x y)
    (hd : ∀ᵐ r, c < r → HasDerivAt f 0 r) {x y : ℝ} (hx : c < x) (hy : c < y) : f x = f y := by
  have key : ∀ x y, c < x → x ≤ y → f x = f y := fun x y hx hxy => by
    have h1 := abs_sub_le_of_ac (f' := fun _ => 0) (g := fun _ => 0) (g' := fun _ => 0) hxy
      (hf x hx y (hx.trans_le hxy)) (fun z _ => hasDerivAt_const z 0) continuousOn_const (by
        filter_upwards [hd] with r hr hrxy using ⟨hr (hx.trans hrxy.1), by simp⟩)
    simp only [sub_self] at h1
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h1)).symm
  rcases le_total x y with h | h
  · exact key x y hx h
  · exact (key y x hy h).symm

/-- The combination `a u' - a' u` is constant. -/
lemma wronskian_eq (ha : RadialSolution W c a a') (hu : RadialSolution W c u p) {x y : ℝ}
    (hx : c < x) (hy : c < y) : a x * p x - a' x * u x = a y * p y - a' y * u y := by
  refine eq_of_ac (f := fun r => a r * p r - a' r * u r) (fun x hx y hy =>
    ((ha.ac_value hx hy).mul (hu.ac x hx y hy)).sub ((ha.ac x hx y hy).mul (hu.ac_value hx hy))) ?_ hx hy
  filter_upwards [ha.eq, hu.eq] with r h1 h2 hr
  refine (((ha.hasDerivAt r hr).mul (h2 hr)).sub ((h1 hr).mul (hu.hasDerivAt r hr))).congr_deriv ?_
  ring

/-- **A solution that vanishes at the start does so together with the regular one**: the
combination `a u' - a' u` is zero if `u > 0` close to the start, with a bounded slope, and `a → 0`. -/
theorem wronskian_eq_zero (ha : RadialSolution W c a a') (hu : RadialSolution W c u p)
    (hu0 : Tendsto u (𝓝[>] c) (𝓝 0)) (hup : ∀ᶠ r in 𝓝[>] c, 0 < u r) {P : ℝ}
    (hp : Tendsto p (𝓝[>] c) (𝓝 P)) (ha0 : Tendsto a (𝓝[>] c) (𝓝 0)) {r : ℝ} (hr : c < r) :
    a r * p r - a' r * u r = 0 := by
  -- it cannot be positive
  have key : ∀ {a a' : ℝ → ℝ}, RadialSolution W c a a' → Tendsto a (𝓝[>] c) (𝓝 0) →
      a r * p r - a' r * u r ≤ 0 := by
    intro a a' ha ha0
    by_contra hcon
    push Not at hcon
    set w := a r * p r - a' r * u r with hw
    set B := |P| + 1 with hB
    have hB0 : 0 < B := by positivity
    have hpB : ∀ᶠ r in 𝓝[>] c, p r < B :=
      hp.eventually (gt_mem_nhds ((le_abs_self P).trans_lt (lt_add_one _)))
    obtain ⟨y, hy, hy'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hup.and hpB)
    have hy : c < y := hy
    set r₁ := (c + y) / 2 with hr₁
    have h1 : r₁ ∈ Ioo c y := ⟨by linarith, by linarith⟩
    set f : ℝ → ℝ := fun r => (a r - w / B) / u r with hf
    have hanti : AntitoneOn f (Ioc c r₁) := by
      have hsub : ∀ x ∈ Ioc c r₁, x ∈ Ioo c y := fun x hx => ⟨hx.1, hx.2.trans_lt h1.2⟩
      have hd : ∀ x ∈ Ioc c r₁, HasDerivAt f ((a' x * u x - (a x - w / B) * p x) / u x ^ 2) x :=
        fun x hx => ((ha.hasDerivAt x hx.1).sub_const _).div (hu.hasDerivAt x hx.1) (hy' (hsub x hx)).1.ne'
      refine antitoneOn_of_deriv_nonpos (convex_Ioc c r₁)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      rw [(hd x hx).deriv]
      have h2 := wronskian_eq ha hu hx.1 hr
      obtain ⟨h3, h4⟩ := hy' (hsub x hx)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h5 : w / B * p x ≤ w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hB0]
        exact mul_le_mul_of_nonneg_left h4.le hcon.le
      have h6 : a' x * u x - (a x - w / B) * p x = w / B * p x - (a x * p x - a' x * u x) := by ring
      rw [h6, h2]
      linarith
    -- so `a ≥ w/B + u f(r₁)`
    have hlow : ∀ᶠ x in 𝓝[>] c, w / B + u x * f r₁ ≤ a x := by
      filter_upwards [Ioc_mem_nhdsGT h1.1] with x hx
      have h2 := hanti hx (right_mem_Ioc.2 h1.1) hx.2
      have h3 := (hy' ⟨hx.1, hx.2.trans_lt h1.2⟩).1
      have h4 : f x = (a x - w / B) / u x := rfl
      rw [h4, le_div_iff₀ h3] at h2
      linarith
    have hl : Tendsto (fun x => w / B + u x * f r₁) (𝓝[>] c) (𝓝 (w / B)) := by
      simpa using (hu0.mul_const (f r₁)).const_add (w / B)
    have := le_of_tendsto_of_tendsto hl ha0 hlow
    have : 0 < w / B := div_pos hcon hB0
    linarith
  refine le_antisymm (key ha ha0) ?_
  have := key ha.neg (by simpa using ha0.neg)
  linarith

/-- **It is a multiple of the regular one.** -/
theorem exists_eq_mul (ha : RadialSolution W c a a') (hu : RadialSolution W c u p)
    (hw : ∀ r, c < r → a r * p r - a' r * u r = 0) (hne : ∀ r, c < r → u r ≠ 0 ∨ p r ≠ 0) :
    ∃ C : ℝ, ∀ r, c < r → a r = C * u r := by
  have hN : ∀ r, c < r → 0 < u r * u r + p r * p r := fun r hr => by
    rcases hne r hr with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (p r)]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (u r)]
  set C : ℝ → ℝ := fun r => (a r * u r + a' r * p r) * (u r * u r + p r * p r)⁻¹ with hC
  have hCu : ∀ r, c < r → a r = C r * u r ∧ a' r = C r * p r := fun r hr => by
    have h1 := (hN r hr).ne'
    have h2 := hw r hr
    constructor
    · have e : C r * u r = ((a r * u r + a' r * p r) * u r) / (u r * u r + p r * p r) := by
        simp only [hC]; ring
      rw [e, eq_div_iff h1]; linear_combination (p r) * h2
    · have e : C r * p r = ((a r * u r + a' r * p r) * p r) / (u r * u r + p r * p r) := by
        simp only [hC]; ring
      rw [e, eq_div_iff h1]; linear_combination (-u r) * h2
  have hconst : ∀ x y, c < x → c < y → C x = C y := fun x y hx hy => by
    refine eq_of_ac (c := c) (fun x hx y hy => ?_) ?_ hx hy
    · have au := ha.ac_value hx hy
      have uu := hu.ac_value hx hy
      have aa := ha.ac x hx y hy
      have pp := hu.ac x hx y hy
      exact ((au.mul uu).add (aa.mul pp)).mul (ac_inv ((uu.mul uu).add (pp.mul pp))
        fun z hz => hN z ((lt_min hx hy).trans_le hz.1))
    · filter_upwards [ha.eq, hu.eq] with r h1 h2 hr
      have d1 := (((ha.hasDerivAt r hr).mul (hu.hasDerivAt r hr)).add ((h1 hr).mul (h2 hr)))
      have d2 := (((hu.hasDerivAt r hr).mul (hu.hasDerivAt r hr)).add ((h2 hr).mul (h2 hr)))
      refine (d1.mul (d2.inv (hN r hr).ne')).congr_deriv ?_
      obtain ⟨e1, e2⟩ := hCu r hr
      have h3 := (hN r hr).ne'
      simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
      rw [e1, e2]
      field_simp
      ring
  exact ⟨C (c + 1), fun r hr => by rw [hconst (c + 1) r (by linarith) hr]; exact (hCu r hr).1⟩

end RadialSolution

/-! ## A standing wave is not an outgoing one -/

/-- If `Z u(r) e^{-ikr}` has a limit for a real `u` that is a free wave far away, then `Z = 0`. -/
theorem eq_zero_of_outgoing {l : ℕ} {k A B : ℝ} (hk : 0 < k) {u : ℝ → ℝ} {Z G : ℂ}
    (hu : Tendsto (fun r => u r - (A * freeS l (k * r) + B * freeC l (k * r))) atTop (𝓝 0))
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (h : Tendsto (fun r : ℝ => Z * u r * Complex.exp (-(Complex.I * (k * r : ℝ)))) atTop (𝓝 G)) :
    Z = 0 := by
  by_contra hZ
  -- at the distances `(2πn + θ)/k` the exponential is fixed
  have hseq : ∀ θ : ℝ, Tendsto (fun n : ℕ => (2 * Real.pi * n + θ) / k) atTop atTop := fun θ => by
    have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    exact (tendsto_atTop_add_const_right _ θ h1).atTop_div_const hk
  have hkr : ∀ (θ : ℝ) (n : ℕ), k * ((2 * Real.pi * n + θ) / k) = θ + n * (2 * Real.pi) := fun θ n => by
    field_simp; ring
  have hexp : ∀ (θ : ℝ) (n : ℕ), Complex.exp (-(Complex.I * (θ + n * (2 * Real.pi) : ℝ))) =
      Complex.exp (-(Complex.I * θ)) := fun θ n => by
    rw [show -(Complex.I * ((θ + n * (2 * Real.pi) : ℝ) : ℂ)) =
      -(Complex.I * θ) - (n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hval : ∀ θ : ℝ, Tendsto (fun n : ℕ => (u ((2 * Real.pi * n + θ) / k) : ℂ)) atTop
      (𝓝 (G / Z * Complex.exp (Complex.I * θ))) := fun θ => by
    have h1 := ((h.comp (hseq θ)).div_const Z).mul_const (Complex.exp (Complex.I * θ))
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [hkr, hexp, Complex.exp_neg]
    have := Complex.exp_ne_zero (Complex.I * θ)
    field_simp
  -- the limits are real for every `θ`, so `G = 0`
  have him : ∀ θ : ℝ, (G / Z * Complex.exp (Complex.I * θ)).im = 0 := fun θ => by
    have h1 := (Complex.continuous_im.tendsto _).comp (hval θ)
    exact tendsto_nhds_unique h1 (by simp [Function.comp_def])
  have hG : G / Z = 0 := by
    have h1 := him 0
    have h2 := him (Real.pi / 2)
    have h3 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
    rw [h3] at h2
    simp at h1 h2
    exact Complex.ext h2 h1
  have hu2 : ∀ θ : ℝ, Tendsto (fun n : ℕ => u ((2 * Real.pi * n + θ) / k)) atTop (𝓝 0) := fun θ => by
    have h1 := (Complex.continuous_re.tendsto _).comp (hval θ)
    simpa [hG, Function.comp_def] using h1
  -- the free wave at the same distances
  have hfree : ∀ θ : ℝ, A * Real.sin (θ - l * (Real.pi / 2)) + B * Real.cos (θ - l * (Real.pi / 2)) = 0 := by
    intro θ
    have hkx : Tendsto (fun n : ℕ => k * ((2 * Real.pi * n + θ) / k)) atTop atTop :=
      (hseq θ).const_mul_atTop hk
    have s := ((tendsto_freeS l).comp hkx).const_mul A
    have c := ((tendsto_freeC l).comp hkx).const_mul B
    have h1 := (((hu2 θ).sub (hu.comp (hseq θ))).sub s).sub c
    simp only [mul_zero, sub_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
    simp only [Function.comp, hkr]
    have e1 : Real.sin (θ + n * (2 * Real.pi) - l * (Real.pi / 2)) = Real.sin (θ - l * (Real.pi / 2)) := by
      rw [show θ + n * (2 * Real.pi) - l * (Real.pi / 2) = θ - l * (Real.pi / 2) + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi]
    have e2 : Real.cos (θ + n * (2 * Real.pi) - l * (Real.pi / 2)) = Real.cos (θ - l * (Real.pi / 2)) := by
      rw [show θ + n * (2 * Real.pi) - l * (Real.pi / 2) = θ - l * (Real.pi / 2) + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi]
    rw [e1, e2]
    ring
  have h1 := hfree (l * (Real.pi / 2))
  have h2 := hfree (l * (Real.pi / 2) + Real.pi / 2)
  rw [show (l : ℝ) * (Real.pi / 2) + Real.pi / 2 - l * (Real.pi / 2) = Real.pi / 2 by ring] at h2
  simp at h1 h2
  exact hAB.elim (· h2) (· h1)

end PhyslibColdAtoms.Scattering
