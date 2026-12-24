/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The radial equation `u'' = W u`

## Overview

For two atoms with no relative angular momentum the relative wave is `ψ = u(r)/r`, and `u` obeys
`u'' = W u` with `W = mV/ħ² - k²`. A square well has a jump, so the equation is used in integrated
form: `u' = p` and `p(b) - p(a) = ∫ₐᵇ W u`, for a measurable and bounded `W`. Where `W` is
continuous this is the usual equation.

## Key results

* `IsRadialWave` : the equation for a wave `u` with slope `p`; `IsRadialWave.hasDerivAt_slope`
  recovers `u'' = W u` where `W` is continuous.
* `isRadialWave_wave` : **existence**. The series `wave W c` of repeated integrals solves the
  equation, vanishes at `c` and has slope `1` there.
* `IsRadialWave.eqOn_of_initial`, `IsRadialWave.unique` : **uniqueness**. Value and slope at one
  point fix the wave.
* `abs_wave_sub_wave_le` : the wave depends continuously on `W`, with an explicit bound.
* `le_wave`, `one_le_waveSlope` : if `W ≥ 0` the wave is at least `r - c` and its slope
  at least `1`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

/-! ## A. The equation -/

/-- `W` is measurable and `|W| ≤ M`. -/
structure BoundedBy (W : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable W
  abs_le : ∀ r, |W r| ≤ M

variable {W W₁ W₂ : ℝ → ℝ} {M M₁ M₂ : ℝ}

lemma BoundedBy.nonneg (hW : BoundedBy W M) : 0 ≤ M := (abs_nonneg _).trans (hW.abs_le 0)

lemma BoundedBy.intervalIntegrable_mul (hW : BoundedBy W M) {f : ℝ → ℝ} (hf : Continuous f)
    (a b : ℝ) : IntervalIntegrable (fun s => W s * f s) volume a b := by
  have h : IntervalIntegrable (fun s => f s * W s) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.mul_bdd (c := M) ?_ hW.meas.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa using hW.abs_le r)
    exact intervalIntegrable_iff.1 (hf.intervalIntegrable a b)
  simpa only [mul_comm] using h

lemma boundedBy_const (κ : ℝ) : BoundedBy (fun _ => κ) |κ| := ⟨measurable_const, fun _ => le_rfl⟩

/-- `u` has slope `p`, and the slope changes by `∫ W u`: the equation `u'' = W u` in integrated
form. -/
structure IsRadialWave (W u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, HasDerivAt u (p r) r
  slope_sub : ∀ a b, p b - p a = ∫ s in a..b, W s * u s

namespace IsRadialWave

variable {u p v q : ℝ → ℝ}

lemma continuous (h : IsRadialWave W u p) : Continuous u :=
  continuous_iff_continuousAt.2 fun r => (h.hasDerivAt r).continuousAt

lemma slope_eq (h : IsRadialWave W u p) (a r : ℝ) : p r = p a + ∫ s in a..r, W s * u s := by
  rw [← h.slope_sub]; ring

lemma continuous_slope (h : IsRadialWave W u p) (hW : BoundedBy W M) : Continuous p := by
  have e : p = fun r => p 0 + ∫ s in (0 : ℝ)..r, W s * u s := funext (h.slope_eq 0)
  rw [e]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (hW.intervalIntegrable_mul h.continuous) 0)

lemma eq_add_integral (h : IsRadialWave W u p) (hW : BoundedBy W M) (a r : ℝ) :
    u r = u a + ∫ s in a..r, p s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDerivAt x)
    ((h.continuous_slope hW).intervalIntegrable a r)]
  ring

/-- Where `W` is continuous, `u'' = W u` in the usual sense. -/
theorem hasDerivAt_slope (h : IsRadialWave W u p) (hW : BoundedBy W M) {r : ℝ}
    (hr : ContinuousAt W r) : HasDerivAt p (W r * u r) r := by
  have e : p = fun r => p 0 + ∫ s in (0 : ℝ)..r, W s * u s := funext (h.slope_eq 0)
  rw [e]
  refine (intervalIntegral.integral_hasDerivAt_right
    (hW.intervalIntegrable_mul h.continuous 0 r) ?_ (hr.mul h.continuous.continuousAt)).const_add _
  exact (hW.meas.mul h.continuous.measurable).stronglyMeasurable.stronglyMeasurableAtFilter

/-- Sums of waves are waves. -/
theorem linear (h : IsRadialWave W u p) (h' : IsRadialWave W v q) (hW : BoundedBy W M) (a b : ℝ) :
    IsRadialWave W (fun r => a * u r + b * v r) (fun r => a * p r + b * q r) where
  hasDerivAt r := ((h.hasDerivAt r).const_mul a).add ((h'.hasDerivAt r).const_mul b)
  slope_sub x y := by
    have e : ∀ s, W s * (a * u s + b * v s) = a * (W s * u s) + b * (W s * v s) := fun s => by ring
    simp only [e]
    rw [intervalIntegral.integral_add ((hW.intervalIntegrable_mul h.continuous _ _).const_mul a)
      ((hW.intervalIntegrable_mul h'.continuous _ _).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← h.slope_sub,
      ← h'.slope_sub]
    ring

/-- The mirror image of a wave. -/
theorem reflect (h : IsRadialWave W u p) :
    IsRadialWave (fun r => W (-r)) (fun r => u (-r)) (fun r => -p (-r)) where
  hasDerivAt r := by
    have := (h.hasDerivAt (-r)).scomp r (hasDerivAt_neg r)
    simpa [Function.comp_def] using this
  slope_sub a b := by
    rw [intervalIntegral.integral_comp_neg (fun s => W s * u s), ← h.slope_sub]
    ring

end IsRadialWave

/-! ## B. Growth and uniqueness -/

/-- Grönwall's inequality in integral form. -/
lemma le_mul_exp_of_le_integral {f : ℝ → ℝ} (hf : Continuous f) {A K a b : ℝ} (hK : 0 ≤ K)
    (h : ∀ r ∈ Icc a b, f r ≤ A + K * ∫ s in a..r, f s) {r : ℝ} (hr : r ∈ Icc a b) :
    f r ≤ A * Real.exp (K * (r - a)) := by
  set J : ℝ → ℝ := fun r => ∫ s in a..r, f s
  have dJ : ∀ r, HasDerivAt J (f r) r := fun r => hf.integral_hasStrictDerivAt a r |>.hasDerivAt
  set G : ℝ → ℝ := fun r => (A + K * J r) * Real.exp (-(K * (r - a)))
  have dG : ∀ r, HasDerivAt G ((K * f r) * Real.exp (-(K * (r - a))) +
      (A + K * J r) * (Real.exp (-(K * (r - a))) * -(K * 1))) r := fun r =>
    (((dJ r).const_mul K).const_add A).mul
      ((((hasDerivAt_id r).sub_const a).const_mul K).neg.exp)
  have hanti : AntitoneOn G (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x _ => (dG x).continuousAt.continuousWithinAt)
      (fun x _ => (dG x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(dG x).deriv]
    have h1 := h x (Ioo_subset_Icc_self hx)
    have h2 : K * (f x - (A + K * J x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.2 h1)
    calc _ = K * (f x - (A + K * J x)) * Real.exp (-(K * (x - a))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos _).le
  have hGa : G a = A := by simp [G, J]
  have h3 : G r ≤ A := hGa ▸ hanti (left_mem_Icc.2 (hr.1.trans hr.2)) hr hr.1
  calc f r ≤ A + K * J r := h r hr
    _ = G r * Real.exp (K * (r - a)) := by
      simp only [G]; rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- The estimate behind uniqueness and continuity: if `d' = e` and `e` changes at most by
`∫ (M |d| + ε)`, then `|d| + |e|` stays small. -/
lemma abs_add_abs_le {d e : ℝ → ℝ} (hd : ∀ r, HasDerivAt d (e r) r) (he : Continuous e)
    {M ε a b : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h : ∀ r ∈ Icc a b, |e r - e a| ≤ ∫ s in a..r, (M * |d s| + ε)) {r : ℝ} (hr : r ∈ Icc a b) :
    |d r| + |e r| ≤ (|d a| + |e a| + ε * (b - a)) * Real.exp ((1 + M) * (r - a)) := by
  have cd : Continuous d := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  refine le_mul_exp_of_le_integral (f := fun r => |d r| + |e r|) (cd.abs.add he.abs)
    (by positivity) (fun x hx => ?_) hr
  have h1 : d x = d a + ∫ s in a..x, e s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (he.intervalIntegrable a x)]
    ring
  have h2 : |d x| ≤ |d a| + ∫ s in a..x, |e s| := by
    rw [h1]
    exact (abs_add_le _ _).trans
      (by gcongr; exact intervalIntegral.abs_integral_le_integral_abs hx.1)
  have h3 : |e x| ≤ |e a| + ∫ s in a..x, (M * |d s| + ε) := by
    have := h x hx
    have h4 := abs_add_le (e a) (e x - e a)
    rw [add_sub_cancel] at h4
    linarith
  have h5 : ∫ s in a..x, (M * |d s| + ε) = M * (∫ s in a..x, |d s|) + ε * (x - a) := by
    rw [intervalIntegral.integral_add ((cd.abs.intervalIntegrable a x).const_mul M)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h6 : ∫ s in a..x, (|d s| + |e s|) = (∫ s in a..x, |d s|) + ∫ s in a..x, |e s| :=
    intervalIntegral.integral_add (cd.abs.intervalIntegrable a x) (he.abs.intervalIntegrable a x)
  have h7 : 0 ≤ ∫ s in a..x, |d s| := intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _
  have h8 : 0 ≤ ∫ s in a..x, |e s| := intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _
  have h9 : ε * (x - a) ≤ ε * (b - a) := by gcongr; exact hx.2
  rw [h5] at h3
  rw [h6]
  nlinarith [mul_nonneg hM h8]

/-- A bound on the change of the slope of the difference of two waves. -/
lemma abs_slope_sub_le {u p v q : ℝ → ℝ} (h₁ : IsRadialWave W₁ u p) (h₂ : IsRadialWave W₂ v q)
    (hW₁ : BoundedBy W₁ M₁) (hW₂ : BoundedBy W₂ M₂) {a b ε : ℝ}
    (hε : ∀ s ∈ Ioc a b, |W₁ s - W₂ s| * |v s| ≤ ε) {r : ℝ} (hr : r ∈ Icc a b) :
    |(p r - q r) - (p a - q a)| ≤ ∫ s in a..r, (M₁ * |u s - v s| + ε) := by
  have e1 : (p r - q r) - (p a - q a) = ∫ s in a..r, (W₁ s * u s - W₂ s * v s) := by
    rw [intervalIntegral.integral_sub (hW₁.intervalIntegrable_mul h₁.continuous _ _)
      (hW₂.intervalIntegrable_mul h₂.continuous _ _), ← h₁.slope_sub, ← h₂.slope_sub]
    ring
  rw [e1, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (ae_of_all _ fun s hs => ?_)
    ((((h₁.continuous.sub h₂.continuous).abs.const_mul M₁).add
      continuous_const).intervalIntegrable a r)
  have hs' : s ∈ Ioc a b := ⟨hs.1, hs.2.trans hr.2⟩
  calc ‖W₁ s * u s - W₂ s * v s‖ = |W₁ s * (u s - v s) + (W₁ s - W₂ s) * v s| := by
        rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ |W₁ s| * |u s - v s| + |W₁ s - W₂ s| * |v s| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hW₁.abs_le s) (abs_nonneg _)) (hε s hs')

/-- **Uniqueness, forwards.** Two waves with the same value and slope at `a`, for equations that
agree between `a` and `b`, are the same between `a` and `b`. -/
theorem IsRadialWave.eqOn_of_initial {u p v q : ℝ → ℝ} (h₁ : IsRadialWave W₁ u p)
    (h₂ : IsRadialWave W₂ v q) (hW₁ : BoundedBy W₁ M₁) (hW₂ : BoundedBy W₂ M₂) {a b : ℝ}
    (hW : ∀ s ∈ Ioc a b, W₁ s = W₂ s) (hu : u a = v a) (hp : p a = q a) {r : ℝ}
    (hr : r ∈ Icc a b) : u r = v r ∧ p r = q r := by
  have h := abs_add_abs_le (d := fun r => u r - v r) (e := fun r => p r - q r) (ε := 0) (a := a)
    (b := b) (fun r => (h₁.hasDerivAt r).sub (h₂.hasDerivAt r))
    ((h₁.continuous_slope hW₁).sub (h₂.continuous_slope hW₂)) hW₁.nonneg le_rfl
    (fun x hx => abs_slope_sub_le h₁ h₂ hW₁ hW₂ (fun s hs => by simp [hW s hs]) hx) hr
  simp only [hu, hp, sub_self, abs_zero, add_zero, zero_mul] at h
  have h1 := abs_nonneg (u r - v r)
  have h2 := abs_nonneg (p r - q r)
  exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)), sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩

/-- **Uniqueness.** Value and slope at one point fix a wave everywhere. -/
theorem IsRadialWave.unique {u p v q : ℝ → ℝ} (h₁ : IsRadialWave W u p) (h₂ : IsRadialWave W v q)
    (hW : BoundedBy W M) {a : ℝ} (hu : u a = v a) (hp : p a = q a) (r : ℝ) :
    u r = v r ∧ p r = q r := by
  rcases le_total a r with h | h
  · exact h₁.eqOn_of_initial h₂ hW hW (fun _ _ => rfl) hu hp (right_mem_Icc.2 h)
  · have hW' : BoundedBy (fun r => W (-r)) M := ⟨hW.meas.comp measurable_neg, fun r => hW.abs_le _⟩
    have := h₁.reflect.eqOn_of_initial h₂.reflect hW' hW' (a := -a) (b := -r) (fun _ _ => rfl)
      (by simpa using hu) (by simpa using hp) (right_mem_Icc.2 (neg_le_neg h))
    simpa using this

/-- A wave that is not zero everywhere never has value and slope zero at the same point. -/
theorem IsRadialWave.ne_zero_of_ne_zero {u p : ℝ → ℝ} (h : IsRadialWave W u p) (hW : BoundedBy W M)
    {a : ℝ} (ha : u a ≠ 0 ∨ p a ≠ 0) (r : ℝ) : u r ≠ 0 ∨ p r ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : IsRadialWave W (fun _ => 0) (fun _ => 0) :=
    ⟨fun r => hasDerivAt_const r 0, fun a b => by simp⟩
  have := h.unique h0 hW hc.1 hc.2 a
  exact ha.elim (fun h => h this.1) fun h => h this.2

/-! ## C. Existence -/

/-- Terms of the slope: `1`, then `∫ W uₙ`, where `uₙ` is the primitive of the term before. -/
noncomputable def slopeTerm (W : ℝ → ℝ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun r => ∫ s in c..r, W s * ∫ t in c..s, slopeTerm W c n t

/-- Terms of the wave: `r - c`, then repeated integrals of `W uₙ`. -/
noncomputable def waveTerm (W : ℝ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in c..r, slopeTerm W c n t

/-- The wave that vanishes at `c` with slope `1`. -/
noncomputable def wave (W : ℝ → ℝ) (c r : ℝ) : ℝ := ∑' n, waveTerm W c n r

/-- The slope of `wave`. -/
noncomputable def waveSlope (W : ℝ → ℝ) (c r : ℝ) : ℝ := ∑' n, slopeTerm W c n r

lemma slopeTerm_succ (W : ℝ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) :
    slopeTerm W c (n + 1) r = ∫ s in c..r, W s * waveTerm W c n s := rfl

lemma continuous_slopeTerm (hW : BoundedBy W M) (c : ℝ) (n : ℕ) :
    Continuous (slopeTerm W c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (hW.intervalIntegrable_mul
      (intervalIntegral.continuous_primitive (fun a b => ih.intervalIntegrable a b) c)) c

lemma continuous_waveTerm (hW : BoundedBy W M) (c : ℝ) (n : ℕ) : Continuous (waveTerm W c n) :=
  intervalIntegral.continuous_primitive
    (fun a b => (continuous_slopeTerm hW c n).intervalIntegrable a b) c

/-- `|∫_c^r f| ≤ C |r - c|^{k+1}/(k+1)` when `|f| ≤ C |s - c|^k`. -/
lemma abs_integral_le_pow {f : ℝ → ℝ} {C c : ℝ} {k : ℕ} (h : ∀ s, |f s| ≤ C * |s - c| ^ k) (r : ℝ) :
    |∫ s in c..r, f s| ≤ C * (|r - c| ^ (k + 1) / (k + 1)) := by
  rw [intervalIntegral.abs_intervalIntegral_eq, ← integral_pow_abs_sub_uIoc,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ h)
  exact intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) c r)

lemma abs_slopeTerm_le_and (hW : BoundedBy W M) (c : ℝ) (n : ℕ) :
    (∀ r, |slopeTerm W c n r| ≤ M ^ n / n ! * |r - c| ^ (2 * n)) ∧
      ∀ r, |waveTerm W c n r| ≤ M ^ n / n ! * |r - c| ^ (2 * n + 1) := by
  have hM := hW.nonneg
  have key : ∀ n, (∀ r, |slopeTerm W c n r| ≤ M ^ n / n ! * |r - c| ^ (2 * n)) →
      ∀ r, |waveTerm W c n r| ≤ M ^ n / n ! * |r - c| ^ (2 * n + 1) := fun n h r => by
    refine (abs_integral_le_pow h r).trans ?_
    gcongr
    refine div_le_self (by positivity) ?_
    have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  induction n with
  | zero =>
    have h0 : ∀ r, |slopeTerm W c 0 r| ≤ M ^ 0 / 0 ! * |r - c| ^ (2 * 0) := fun r => by
      simp [slopeTerm]
    exact ⟨h0, key 0 h0⟩
  | succ n ih =>
    have h1 : ∀ r, |slopeTerm W c (n + 1) r| ≤
        M ^ (n + 1) / (n + 1)! * |r - c| ^ (2 * (n + 1)) := by
      intro r
      rw [slopeTerm_succ]
      have h2 : ∀ s, |W s * waveTerm W c n s| ≤ M * (M ^ n / n !) * |s - c| ^ (2 * n + 1) :=
        fun s => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hW.abs_le s) (ih.2 s) (abs_nonneg _) hM
      refine (abs_integral_le_pow h2 r).trans ?_
      have h3 : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ]
      push_cast
      calc M * (M ^ n / n !) * (|r - c| ^ (2 * n + 1 + 1) / (2 * n + 1 + 1))
          = M ^ (n + 1) / ((2 * n + 1 + 1) * n !) * |r - c| ^ (2 * n + 1 + 1) := by
            field_simp
            ring
        _ ≤ _ := by
            gcongr
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            linarith
    exact ⟨h1, key _ h1⟩

/-- Bounds of the terms that hold on `|s - c| ≤ L`, and their sum. -/
lemma summable_bound (M L C : ℝ) : Summable fun n : ℕ => C * ((M * L ^ 2) ^ n / n !) :=
  (Real.summable_pow_div_factorial _).mul_left C

lemma abs_slopeTerm_le (hW : BoundedBy W M) {c L s : ℝ} (hs : |s - c| ≤ L) (n : ℕ) :
    |slopeTerm W c n s| ≤ 1 * ((M * L ^ 2) ^ n / n !) := by
  have hM := hW.nonneg
  refine ((abs_slopeTerm_le_and hW c n).1 s).trans ?_
  calc M ^ n / n ! * |s - c| ^ (2 * n) ≤ M ^ n / n ! * L ^ (2 * n) := by gcongr
    _ = _ := by rw [mul_pow, pow_mul]; ring

lemma abs_waveTerm_le (hW : BoundedBy W M) {c L s : ℝ} (hs : |s - c| ≤ L) (n : ℕ) :
    |waveTerm W c n s| ≤ L * ((M * L ^ 2) ^ n / n !) := by
  have hM := hW.nonneg
  refine ((abs_slopeTerm_le_and hW c n).2 s).trans ?_
  calc M ^ n / n ! * |s - c| ^ (2 * n + 1) ≤ M ^ n / n ! * L ^ (2 * n + 1) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ, pow_mul]; ring

lemma hasSum_slopeTerm (hW : BoundedBy W M) (c r : ℝ) :
    HasSum (fun n => slopeTerm W c n r) (waveSlope W c r) :=
  (Summable.of_norm_bounded (summable_bound M |r - c| 1)
    fun n => abs_slopeTerm_le hW le_rfl n).hasSum

lemma hasSum_waveTerm (hW : BoundedBy W M) (c r : ℝ) :
    HasSum (fun n => waveTerm W c n r) (wave W c r) :=
  (Summable.of_norm_bounded (summable_bound M |r - c| |r - c|)
    fun n => abs_waveTerm_le hW le_rfl n).hasSum

lemma abs_sub_le_of_mem_uIoc {c r s : ℝ} (h : s ∈ Ι c r) : |s - c| ≤ |r - c| := by
  have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc h)
  simpa [abs_sub_comm] using this

lemma continuous_waveSlope (hW : BoundedBy W M) (c : ℝ) : Continuous (waveSlope W c) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  have h : ContinuousOn (waveSlope W c) (Metric.closedBall c (|r - c| + 1)) :=
    continuousOn_tsum (fun n => (continuous_slopeTerm hW c n).continuousOn)
      (summable_bound M (|r - c| + 1) 1) fun n x hx => abs_slopeTerm_le hW (by
        simpa [Real.dist_eq] using hx) n
  refine h.continuousAt (mem_of_superset (Metric.ball_mem_nhds r one_pos) fun x hx => ?_)
  have h1 := abs_sub_le x r c
  simp only [Metric.mem_ball, Real.dist_eq, Metric.mem_closedBall] at hx ⊢
  linarith

lemma wave_eq_integral (hW : BoundedBy W M) (c r : ℝ) :
    wave W c r = ∫ s in c..r, waveSlope W c s := by
  refine (hasSum_waveTerm hW c r).unique ?_
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => 1 * ((M * |r - c| ^ 2) ^ n / n !))
    (fun n => (continuous_slopeTerm hW c n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun s hs => abs_slopeTerm_le hW (abs_sub_le_of_mem_uIoc hs) n)
    (ae_of_all _ fun s _ => summable_bound M _ 1) intervalIntegrable_const
    (ae_of_all _ fun s _ => hasSum_slopeTerm hW c s)

lemma hasDerivAt_wave (hW : BoundedBy W M) (c r : ℝ) :
    HasDerivAt (wave W c) (waveSlope W c r) r := by
  rw [show wave W c = fun r => ∫ s in c..r, waveSlope W c s from funext (wave_eq_integral hW c)]
  exact ((continuous_waveSlope hW c).integral_hasStrictDerivAt c r).hasDerivAt

lemma continuous_wave (hW : BoundedBy W M) (c : ℝ) : Continuous (wave W c) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_wave hW c r).continuousAt

lemma waveSlope_eq_integral (hW : BoundedBy W M) (c r : ℝ) :
    waveSlope W c r = 1 + ∫ s in c..r, W s * wave W c s := by
  have h1 : HasSum (fun n => slopeTerm W c (n + 1) r) (∫ s in c..r, W s * wave W c s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => (M * |r - c|) * ((M * |r - c| ^ 2) ^ n / n !))
      (fun n => (hW.meas.mul (continuous_waveTerm hW c n).measurable).aestronglyMeasurable)
      (fun n => ae_of_all _ fun s hs => ?_)
      (ae_of_all _ fun s _ => summable_bound M _ _) intervalIntegrable_const
      (ae_of_all _ fun s _ => (hasSum_waveTerm hW c s).mul_left _)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hW.abs_le s) (abs_waveTerm_le hW (abs_sub_le_of_mem_uIoc hs) n)
      (norm_nonneg _) hW.nonneg
  have h2 := (hasSum_nat_add_iff' (f := fun n => slopeTerm W c n r) 1).2 (hasSum_slopeTerm hW c r)
  have h3 := h1.unique h2
  simp only [Finset.range_one, Finset.sum_singleton, slopeTerm] at h3
  linarith

/-- **Existence.** For every bounded measurable `W`, `wave W c` solves `u'' = W u`. -/
theorem isRadialWave_wave (hW : BoundedBy W M) (c : ℝ) :
    IsRadialWave W (wave W c) (waveSlope W c) where
  hasDerivAt := hasDerivAt_wave hW c
  slope_sub a b := by
    have hi := hW.intervalIntegrable_mul (continuous_wave hW c)
    rw [waveSlope_eq_integral hW, waveSlope_eq_integral hW c a, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hi c b) (hi c a)]

@[simp] lemma wave_self (W : ℝ → ℝ) (c : ℝ) : wave W c c = 0 := by simp [wave, waveTerm]

lemma waveSlope_self (hW : BoundedBy W M) (c : ℝ) : waveSlope W c c = 1 := by
  simp [waveSlope_eq_integral hW]

/-- Every wave that vanishes at `c` is a multiple of `wave W c`. -/
theorem IsRadialWave.eq_mul_wave {u p : ℝ → ℝ} (h : IsRadialWave W u p) (hW : BoundedBy W M) {c : ℝ}
    (hc : u c = 0) (r : ℝ) : u r = p c * wave W c r ∧ p r = p c * waveSlope W c r := by
  have hw := isRadialWave_wave hW c
  have := h.unique (hw.linear hw hW (p c) 0) hW (a := c) (by simp [hc])
    (by simp [waveSlope_self hW]) r
  simpa using this

/-- Growth: `|u| + |u'| ≤ e^{(1+M)(r-c)}`. -/
lemma abs_wave_add_le (hW : BoundedBy W M) {c r : ℝ} (hr : c ≤ r) :
    |wave W c r| + |waveSlope W c r| ≤ Real.exp ((1 + M) * (r - c)) := by
  have hw := isRadialWave_wave hW c
  have h := abs_add_abs_le (ε := 0) (a := c) (b := r) hw.hasDerivAt (hw.continuous_slope hW)
    hW.nonneg le_rfl (fun x hx => ?_) (right_mem_Icc.2 hr)
  · simpa [waveSlope_self hW] using h
  · rw [hw.slope_sub, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ fun s _ => ?_)
      (((hw.continuous.abs.const_mul M).add continuous_const).intervalIntegrable c x)
    rw [norm_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hW.abs_le s) (norm_nonneg _)

/-- **The wave depends continuously on the potential.** If `|W₁ - W₂| ≤ η`, the waves and their
slopes differ by at most `η (r - c) e^{2(1+M)(r-c)}`. -/
theorem abs_wave_sub_wave_le (hW₁ : BoundedBy W₁ M) (hW₂ : BoundedBy W₂ M) {η : ℝ}
    (hη : ∀ s, |W₁ s - W₂ s| ≤ η) {c r : ℝ} (hr : c ≤ r) :
    |wave W₁ c r - wave W₂ c r| + |waveSlope W₁ c r - waveSlope W₂ c r| ≤
      η * (r - c) * Real.exp (2 * ((1 + M) * (r - c))) := by
  have h₁ := isRadialWave_wave hW₁ c
  have h₂ := isRadialWave_wave hW₂ c
  have hM := hW₁.nonneg
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have h := abs_add_abs_le (d := fun r => wave W₁ c r - wave W₂ c r)
    (e := fun r => waveSlope W₁ c r - waveSlope W₂ c r) (a := c) (b := r)
    (ε := η * Real.exp ((1 + M) * (r - c)))
    (fun r => (h₁.hasDerivAt r).sub (h₂.hasDerivAt r))
    ((h₁.continuous_slope hW₁).sub (h₂.continuous_slope hW₂)) hM (by positivity)
    (fun x hx => abs_slope_sub_le h₁ h₂ hW₁ hW₂ (fun s hs => ?_) hx) (right_mem_Icc.2 hr)
  · refine h.trans (le_of_eq ?_)
    rw [waveSlope_self hW₁, waveSlope_self hW₂, two_mul, Real.exp_add]
    simp; ring
  · refine mul_le_mul (hη s) ?_ (abs_nonneg _) hη0
    have h3 := abs_wave_add_le hW₂ hs.1.le
    have h4 := abs_nonneg (waveSlope W₂ c s)
    have h5 : Real.exp ((1 + M) * (s - c)) ≤ Real.exp ((1 + M) * (r - c)) := by
      gcongr; exact hs.2
    linarith

/-! ## D. Repulsion -/

lemma slopeTerm_nonneg {c : ℝ} (h : ∀ s, c ≤ s → 0 ≤ W s) (n : ℕ) {r : ℝ} (hr : c ≤ r) :
    0 ≤ slopeTerm W c n r := by
  induction n generalizing r with
  | zero => exact zero_le_one
  | succ n ih =>
    exact intervalIntegral.integral_nonneg hr fun s hs => mul_nonneg (h s hs.1)
      (intervalIntegral.integral_nonneg hs.1 fun t ht => ih ht.1)

/-- For `W ≥ 0` the slope never drops below its first value. -/
theorem one_le_waveSlope (hW : BoundedBy W M) {c : ℝ} (h : ∀ s, c ≤ s → 0 ≤ W s) {r : ℝ}
    (hr : c ≤ r) : 1 ≤ waveSlope W c r :=
  le_hasSum (hasSum_slopeTerm hW c r) 0 fun n _ => slopeTerm_nonneg h n hr

/-- For `W ≥ 0` the wave lies above the straight line `r - c`. -/
theorem le_wave (hW : BoundedBy W M) {c : ℝ} (h : ∀ s, c ≤ s → 0 ≤ W s) {r : ℝ} (hr : c ≤ r) :
    r - c ≤ wave W c r := by
  have h1 := le_hasSum (hasSum_waveTerm hW c r) 0 fun n _ =>
    intervalIntegral.integral_nonneg hr fun t ht => slopeTerm_nonneg h n ht.1
  simpa [waveTerm, slopeTerm] using h1

/-- For `W ≥ 0` the slope only grows. -/
theorem waveSlope_mono (hW : BoundedBy W M) {c : ℝ} (h : ∀ s, c ≤ s → 0 ≤ W s) {r r' : ℝ}
    (hr : c ≤ r) (hrr : r ≤ r') : waveSlope W c r ≤ waveSlope W c r' := by
  have h1 := (isRadialWave_wave hW c).slope_sub r r'
  have h2 : 0 ≤ ∫ s in r..r', W s * wave W c s := intervalIntegral.integral_nonneg hrr fun s hs =>
    mul_nonneg (h s (hr.trans hs.1)) ((sub_nonneg.2 (hr.trans hs.1)).trans
      (le_wave hW h (hr.trans hs.1)))
  linarith

/-! ## E. Constant `W` -/

/-- Free motion: `W = -k²` gives sines and cosines. -/
theorem isRadialWave_free (k R A B : ℝ) :
    IsRadialWave (fun _ => -k ^ 2)
      (fun r => A * Real.cos (k * (r - R)) + B * Real.sin (k * (r - R)))
      (fun r => k * (B * Real.cos (k * (r - R)) - A * Real.sin (k * (r - R)))) := by
  have d1 : ∀ r, HasDerivAt (fun r => k * (r - R)) (k * 1) r := fun r =>
    ((hasDerivAt_id r).sub_const R).const_mul k
  refine ⟨fun r => ?_, fun a b => ?_⟩
  · refine (((d1 r).cos.const_mul A).add ((d1 r).sin.const_mul B)).congr_deriv ?_
    ring
  · symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => k * (B * Real.cos (k * (r - R)) - A * Real.sin (k * (r - R)))) (fun r _ => ?_)
      ((by fun_prop : Continuous fun r => -k ^ 2 * (A * Real.cos (k * (r - R)) +
        B * Real.sin (k * (r - R)))).intervalIntegrable _ _)
    refine ((((d1 r).cos.const_mul B).sub ((d1 r).sin.const_mul A)).const_mul k).congr_deriv ?_
    ring

/-- `W = 0` gives straight lines. -/
theorem isRadialWave_line (R A B : ℝ) :
    IsRadialWave (fun _ => 0) (fun r => A + B * (r - R)) (fun _ => B) := by
  refine ⟨fun r => ?_, fun a b => by simp⟩
  exact ((((hasDerivAt_id r).sub_const R).const_mul B).const_add A).congr_deriv (by simp)

/-- A flat barrier: `W = κ²` gives hyperbolic sines. -/
theorem isRadialWave_barrier (κ B : ℝ) :
    IsRadialWave (fun _ => κ ^ 2) (fun r => B * Real.sinh (κ * r))
      (fun r => κ * (B * Real.cosh (κ * r))) := by
  have d1 : ∀ r, HasDerivAt (fun r => κ * r) (κ * 1) r := fun r => (hasDerivAt_id r).const_mul κ
  refine ⟨fun r => ?_, fun a b => ?_⟩
  · refine ((d1 r).sinh.const_mul B).congr_deriv ?_
    ring
  · symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => κ * (B * Real.cosh (κ * r))) (fun r _ => ?_)
      ((by fun_prop : Continuous fun r =>
        κ ^ 2 * (B * Real.sinh (κ * r))).intervalIntegrable _ _)
    refine (((d1 r).cosh.const_mul B).const_mul κ).congr_deriv ?_
    ring

end PhyslibColdAtoms.Scattering
