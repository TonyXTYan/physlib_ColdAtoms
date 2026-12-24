/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A released matter wave: free flight and free fall

## Overview

An atom is released at `t = 0` with the wave `ψ₀` and then feels nothing but a uniform acceleration
`g`, which may be zero. The space is any finite-dimensional inner product space. The spectrum is
Mathlib's Fourier transform `φ = 𝓕 ψ₀`, a function of `w = p/h` with `h = 2πħ`, and the wave at time
`t` is the sum of plane waves with the phases that free fall gives them.

## Key results

* `wave_solves` : this wave solves `iħ ∂ₜΨ = -(ħ²/2m) ΔΨ - m⟨g,x⟩ Ψ`; `wave_fourier_zero` : it
  starts from `ψ₀`.
* `norm_wave_gravity` : **free fall**, the density at `x` with gravity is the density without at
  `x - ½ t² g`, so gravity moves the cloud and does not change its shape.
* `wave_eq_fresnel` : for `t > 0` the same wave is the integral
  `(m/2πiħt)^{d/2} ∫ e^{im|x-y|²/2ħt} ψ₀(y) dy`.

## Hypotheses

One atom at a time: no interactions. For `wave_solves` the spectrum `φ` and `|w|² φ` are integrable,
for `wave_fourier_zero` and `wave_eq_fresnel` it is enough that `ψ₀` and `φ` are.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Complex FourierTransform
open scoped Real RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The phase at `x`, `t` of the plane wave that starts as `e^{2πi⟨w,x⟩}`, under an acceleration `g`. -/
noncomputable def phase (ħ m : ℝ) (g x : V) (t : ℝ) (w : V) : ℝ :=
  m / ħ * (⟪g, x⟫ * t - ‖g‖ ^ 2 * t ^ 3 / 6) + 2 * π * ⟪w, x⟫ - π * ⟪w, g⟫ * t ^ 2 -
    2 * π ^ 2 * ħ / m * ‖w‖ ^ 2 * t

/-- The wave at time `t` whose spectrum at release was `φ`. -/
noncomputable def wave (ħ m : ℝ) (g : V) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ :=
  ∫ w, cexp (I * phase ħ m g x t w) * φ w

/-! ## A. The wave equation -/

private theorem deriv_integral {F F' : ℝ → V → ℝ} {c : V → ℂ} {B : V → ℝ} {s₀ : ℝ}
    (hF : ∀ s, Continuous (F s)) (hF' : Continuous (F' s₀))
    (hd : ∀ w, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun s => F s w) (F' s w) s)
    (hB : ∀ s ∈ Metric.ball s₀ 1, ∀ w, |F' s w| * ‖c w‖ ≤ B w) (hBi : Integrable B)
    (hc : Integrable c) :
    HasDerivAt (fun s => ∫ w, cexp (I * F s w) * c w) (∫ w, cexp (I * F' s₀ w * 0 + I * F s₀ w) *
      (I * F' s₀ w * c w)) s₀ := by
  have hm : ∀ s, AEStronglyMeasurable (fun w => cexp (I * F s w)) volume := fun s => by
    have := hF s
    exact (by fun_prop : Continuous fun w => cexp (I * F s w)).aestronglyMeasurable
  have hn : ∀ s w, ‖cexp (I * F s w)‖ = 1 := fun s w => by rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  simp only [mul_zero, zero_add]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s w => cexp (I * F s w) * c w)
    (F' := fun s w => cexp (I * F s w) * (I * F' s w * c w)) (bound := B)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hm s).mul hc.aestronglyMeasurable)
    (hc.bdd_mul (hm s₀) (Eventually.of_forall fun w => (hn s₀ w).le)) ?_ ?_ hBi ?_).2
  · exact (hm s₀).mul ((by fun_prop : Continuous fun w => I * (F' s₀ w : ℂ)).aestronglyMeasurable.mul
      hc.aestronglyMeasurable)
  · refine Eventually.of_forall fun w s hs => ?_
    rw [norm_mul, hn, one_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact hB s hs w
  · refine Eventually.of_forall fun w s hs => ?_
    have h1 := (((hd w s hs).ofReal_comp).const_mul I).cexp.mul_const (c w)
    exact h1.congr_deriv (by ring)

/-- Factors that grow no faster than `|w|²` may be put in front of the spectrum. -/
private theorem integrable_factor {φ : V → ℂ} (h0 : Integrable φ)
    (h2 : Integrable fun w => (‖w‖ ^ 2 : ℝ) * ‖φ w‖) {q : V → ℂ} (hq : Continuous q) {C : ℝ}
    (hC : ∀ w, ‖q w‖ ≤ C * (1 + ‖w‖ ^ 2)) : Integrable fun w => q w * φ w := by
  refine ((h0.norm.add h2).const_mul C).mono' (hq.aestronglyMeasurable.mul h0.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul]
  calc ‖q w‖ * ‖φ w‖ ≤ C * (1 + ‖w‖ ^ 2) * ‖φ w‖ := mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _)
    _ = C * (‖φ w‖ + ‖w‖ ^ 2 * ‖φ w‖) := by ring

private theorem le_one_add_sq (a : ℝ) : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]

/-- The rate of change of the phase along the direction `e`. -/
private noncomputable def slope (ħ m : ℝ) (g e : V) (t : ℝ) (w : V) : ℝ :=
  m / ħ * ⟪g, e⟫ * t + 2 * π * ⟪w, e⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem slope_bound (ħ m : ℝ) (g e : V) (t : ℝ) (w : V) :
    |slope ħ m g e t w| ≤ |m / ħ * ⟪g, e⟫ * t| + 2 * π * ‖e‖ * ‖w‖ := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  calc 2 * π * |⟪w, e⟫| ≤ 2 * π * (‖w‖ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w e) Real.two_pi_pos.le
    _ = _ := by ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_phase (ħ m : ℝ) (g x : V) (t : ℝ) : Continuous (phase ħ m g x t) := by
  unfold phase; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_slope (ħ m : ℝ) (g e : V) (t : ℝ) : Continuous (slope ħ m g e t) := by
  unfold slope; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem phase_line (ħ m : ℝ) (g x e : V) (t : ℝ) (w : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => phase ħ m g (x + s • e) t w) (slope ħ m g e t w) s := by
  have e1 : ∀ s : ℝ, phase ħ m g (x + s • e) t w = phase ħ m g x t w + s * slope ħ m g e t w := by
    intro s
    simp only [phase, slope, inner_add_right, inner_smul_right]; ring
  simp_rw [e1]
  simpa using ((hasDerivAt_id s).mul_const (slope ħ m g e t w)).const_add (phase ħ m g x t w)

private theorem line_deriv {ħ m : ℝ} {g x e : V} {t : ℝ} {c : V → ℂ} (hc : Integrable c)
    (hc' : Integrable fun w => |slope ħ m g e t w| * ‖c w‖) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ w, cexp (I * phase ħ m g (x + s • e) t w) * c w)
      (∫ w, cexp (I * phase ħ m g (x + s • e) t w) * (I * slope ħ m g e t w * c w)) s := by
  have := deriv_integral (F := fun s w => phase ħ m g (x + s • e) t w)
    (F' := fun _ w => slope ħ m g e t w) (c := c) (s₀ := s)
    (fun s => continuous_phase ħ m g _ t) (continuous_slope ħ m g e t)
    (fun w s _ => phase_line ħ m g x e t w s) (fun _ _ _ => le_rfl) hc' hc
  simpa only [mul_zero, zero_add] using this

/-- **The wave equation in free fall**: `iħ ∂ₜΨ = -(ħ²/2m) ΔΨ - m⟨g,x⟩ Ψ`, written as
`∂ₜΨ = (iħ/2m) ΔΨ + (im/ħ) ⟨g,x⟩ Ψ`. The Laplacian is the sum of the second derivatives `D₂ i` along
the axes of any orthonormal basis `o`. With `g = 0` this is free flight. -/
theorem wave_solves {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (g : V) {φ : V → ℂ} (h0 : Integrable φ)
    (h2 : Integrable fun w => ‖w‖ ^ 2 * ‖φ w‖) {ι : Type*} [Fintype ι] (o : OrthonormalBasis ι ℝ V)
    (x : V) (t : ℝ) :
    ∃ D₁ D₂ : ι → ℝ → ℂ,
      (∀ i s, HasDerivAt (fun s : ℝ => wave ħ m g φ (x + s • o i) t) (D₁ i s) s) ∧
      (∀ i s, HasDerivAt (D₁ i) (D₂ i s) s) ∧
      HasDerivAt (fun t => wave ħ m g φ x t)
        (I * ħ / (2 * m) * ∑ i, D₂ i 0 + I * m / ħ * ⟪g, x⟫ * wave ħ m g φ x t) t := by
  -- integrability of the spectrum with the factors that the derivatives bring down
  have hb1 : ∀ i w, ‖(slope ħ m g (o i) t w : ℂ)‖ ≤
      (|m / ħ * ⟪g, o i⟫ * t| + 2 * π * ‖o i‖) * (1 + ‖w‖ ^ 2) := fun i w => by
    rw [norm_real, Real.norm_eq_abs]
    refine (slope_bound ħ m g (o i) t w).trans ?_
    have h1 := le_one_add_sq ‖w‖
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π * ‖o i‖)
    have h4 : |m / ħ * ⟪g, o i⟫ * t| ≤ |m / ħ * ⟪g, o i⟫ * t| * (1 + ‖w‖ ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖w‖])
    linarith
  have hb2 : ∀ i w, ‖(slope ħ m g (o i) t w : ℂ) ^ 2‖ ≤
      (2 * (|m / ħ * ⟪g, o i⟫ * t| ^ 2 + (2 * π * ‖o i‖) ^ 2)) * (1 + ‖w‖ ^ 2) := fun i w => by
    rw [norm_pow, norm_real, Real.norm_eq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (slope_bound ħ m g (o i) t w) 2
    refine h1.trans ?_
    generalize |m / ħ * ⟪g, o i⟫ * t| = p
    generalize 2 * π * ‖o i‖ = q
    nlinarith [sq_nonneg (p - q * ‖w‖), sq_nonneg (p * ‖w‖), sq_nonneg q]
  have cs : ∀ i, Continuous fun w => (slope ħ m g (o i) t w : ℂ) := fun i =>
    continuous_ofReal.comp (continuous_slope ħ m g (o i) t)
  have i1 : ∀ i, Integrable fun w => (slope ħ m g (o i) t w : ℂ) * φ w := fun i =>
    integrable_factor h0 h2 (cs i) (hb1 i)
  have i2 : ∀ i, Integrable fun w => (slope ħ m g (o i) t w : ℂ) ^ 2 * φ w := fun i =>
    integrable_factor h0 h2 ((cs i).pow 2) (hb2 i)
  refine ⟨fun i s => ∫ w, cexp (I * phase ħ m g (x + s • o i) t w) *
      (I * slope ħ m g (o i) t w * φ w), fun i s => ∫ w, cexp (I * phase ħ m g (x + s • o i) t w) *
      (I * slope ħ m g (o i) t w * (I * slope ħ m g (o i) t w * φ w)), fun i s => ?_, fun i s => ?_, ?_⟩
  · refine line_deriv h0 ((i1 i).norm.congr (Eventually.of_forall fun w => ?_)) s
    simp only [norm_mul, norm_real, Real.norm_eq_abs]
  · refine line_deriv (((i1 i).const_mul I).congr (Eventually.of_forall fun w => ?_))
      ((i2 i).norm.congr (Eventually.of_forall fun w => ?_)) s
    · simp only; ring
    · simp only [norm_mul, norm_pow, norm_I, norm_real, Real.norm_eq_abs]; ring
  -- the derivative in time
  · let F' : ℝ → V → ℝ := fun t w => m / ħ * (⟪g, x⟫ - ‖g‖ ^ 2 * t ^ 2 / 2) - 2 * π * ⟪w, g⟫ * t -
      2 * π ^ 2 * ħ / m * ‖w‖ ^ 2
    have hF' : ∀ w s, HasDerivAt (fun t => phase ħ m g x t w) (F' s w) s := fun w s => by
      have p2 := hasDerivAt_pow 2 s
      have p3 := hasDerivAt_pow 3 s
      have a1 := ((((hasDerivAt_id s).const_mul ⟪g, x⟫).sub
        ((p3.const_mul (‖g‖ ^ 2)).div_const 6)).const_mul (m / ħ)).add_const (2 * π * ⟪w, x⟫)
      have a2 := (a1.sub (p2.const_mul (π * ⟪w, g⟫))).sub
        ((hasDerivAt_id s).const_mul (2 * π ^ 2 * ħ / m * ‖w‖ ^ 2))
      refine (a2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
      · simp only [phase, id_eq, Pi.sub_apply]
      · simp only [F']; push_cast; ring
    let T := |t| + 1
    let C₀ := |m / ħ| * (|⟪g, x⟫| + ‖g‖ ^ 2 * T ^ 2 / 2)
    let C₂ := 2 * π * ‖g‖ * T
    let C₃ := |2 * π ^ 2 * ħ / m|
    have hT : 0 ≤ T := by positivity
    have hbd : ∀ s ∈ Metric.ball t 1, ∀ w, |F' s w| ≤ (C₀ + C₂ + C₃) * (1 + ‖w‖ ^ 2) := by
      intro s hs w
      have hs' : |s| ≤ T := by
        have h1 : |s - t| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hs
        have h3 := abs_add_le (s - t) t
        rw [sub_add_cancel] at h3
        simp only [T]; linarith
      have hs2 : s ^ 2 ≤ T ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs' 2
      have t0 : |m / ħ * (⟪g, x⟫ - ‖g‖ ^ 2 * s ^ 2 / 2)| ≤ C₀ := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖g‖ ^ 2 * s ^ 2 / 2)]
        gcongr
      have t1 : |2 * π * ⟪w, g⟫ * s| ≤ C₂ * ‖w‖ := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
        calc 2 * π * |⟪w, g⟫| * |s| ≤ 2 * π * (‖w‖ * ‖g‖) * T := by
              gcongr; exact abs_real_inner_le_norm w g
          _ = _ := by simp only [C₂]; ring
      have t2 : |2 * π ^ 2 * ħ / m * ‖w‖ ^ 2| = C₃ * ‖w‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      have h1 : |F' s w| ≤ C₀ + C₂ * ‖w‖ + C₃ * ‖w‖ ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [t2]
        exact add_le_add ((abs_sub _ _).trans (add_le_add t0 t1)) le_rfl
      have c0 : 0 ≤ C₀ := by positivity
      have c2 : 0 ≤ C₂ := by positivity
      have c3 : 0 ≤ C₃ := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (le_one_add_sq ‖w‖) c2, mul_nonneg c0 (sq_nonneg ‖w‖)]
    have hB : Integrable fun w => (C₀ + C₂ + C₃) * (1 + ‖w‖ ^ 2) * ‖φ w‖ :=
      ((h0.norm.add h2).const_mul (C₀ + C₂ + C₃)).congr (Eventually.of_forall fun w => by
        simp only [Pi.add_apply]; ring)
    have key := deriv_integral (F := fun s w => phase ħ m g x s w) (F' := F') (c := φ) (s₀ := t)
      (fun s => continuous_phase ħ m g x s) (by fun_prop) (fun w s _ => hF' w s)
      (fun s hs w => mul_le_mul_of_nonneg_right (hbd s hs w) (norm_nonneg _)) hB h0
    simp only [mul_zero, zero_add] at key
    refine key.congr_deriv ?_
    -- compare the integrands
    have hu : ∀ w, ‖cexp (I * phase ħ m g x t w)‖ ≤ 1 := fun w => by
      rw [mul_comm]; exact (norm_exp_ofReal_mul_I _).le
    have hum : AEStronglyMeasurable (fun w => cexp (I * phase ħ m g x t w)) volume := by
      have := continuous_phase ħ m g x t
      exact (by fun_prop : Continuous fun w => cexp (I * phase ħ m g x t w)).aestronglyMeasurable
    have j2 : ∀ i, Integrable fun w => cexp (I * phase ħ m g x t w) *
        (I * slope ħ m g (o i) t w * (I * slope ħ m g (o i) t w * φ w)) := fun i =>
      (((i2 i).neg).congr (Eventually.of_forall fun w => by
        simp only [Pi.neg_apply]; linear_combination (-(slope ħ m g (o i) t w : ℂ) ^ 2 * φ w) * I_sq)).bdd_mul
          hum (Eventually.of_forall hu)
    have j0 : Integrable fun w => cexp (I * phase ħ m g x t w) * φ w :=
      h0.bdd_mul hum (Eventually.of_forall hu)
    simp only [zero_smul, add_zero]
    rw [← integral_finsetSum _ fun i _ => j2 i, wave, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun i _ => j2 i).const_mul _) (j0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    -- the squares of the slopes add up
    have hsum : ∑ i, slope ħ m g (o i) t w ^ 2 =
        (m / ħ * t) ^ 2 * ‖g‖ ^ 2 + 4 * π * (m / ħ * t) * ⟪w, g⟫ + 4 * π ^ 2 * ‖w‖ ^ 2 := by
      have s1 : ∑ i, ⟪g, o i⟫ ^ 2 = ‖g‖ ^ 2 := by
        have := o.sum_inner_mul_inner g g
        rw [real_inner_self_eq_norm_sq] at this
        rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (o i) g]
      have s2 : ∑ i, ⟪w, o i⟫ ^ 2 = ‖w‖ ^ 2 := by
        have := o.sum_inner_mul_inner w w
        rw [real_inner_self_eq_norm_sq] at this
        rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (o i) w]
      have s3 : ∑ i, ⟪w, o i⟫ * ⟪g, o i⟫ = ⟪w, g⟫ := by
        rw [← o.sum_inner_mul_inner w g]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (o i) g]
      rw [← s1, ← s2, ← s3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [slope]; ring
    have hsumC : ∑ i, cexp (I * phase ħ m g x t w) *
        (I * slope ħ m g (o i) t w * (I * slope ħ m g (o i) t w * φ w)) =
        -(cexp (I * phase ħ m g x t w) * φ w) * ((∑ i, slope ħ m g (o i) t w ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (cexp (I * phase ħ m g x t w) * φ w * (slope ħ m g (o i) t w : ℂ) ^ 2) * I_sq
    simp only
    rw [hsumC, hsum]
    generalize cexp (I * phase ħ m g x t w) = u
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [F']
    push_cast
    field_simp
    ring

/-! ## B. Start and free fall -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_zero (ħ m : ℝ) (g x w : V) : phase ħ m g x 0 w = 2 * π * ⟪w, x⟫ := by
  simp [phase]

/-- At release the wave is the inverse Fourier transform of its spectrum. -/
theorem wave_zero (ħ m : ℝ) (g : V) (φ : V → ℂ) (x : V) : wave ħ m g φ x 0 = 𝓕⁻ φ x := by
  rw [wave, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [phase_zero, smul_eq_mul, mul_comm I]

/-- **The wave starts from `ψ₀`** when its spectrum is `𝓕 ψ₀`. -/
theorem wave_fourier_zero (ħ m : ℝ) (g : V) {ψ₀ : V → ℂ} (hc : Continuous ψ₀) (h0 : Integrable ψ₀)
    (h1 : Integrable (𝓕 ψ₀)) (x : V) : wave ħ m g (𝓕 ψ₀) x 0 = ψ₀ x := by
  rw [wave_zero, hc.fourierInv_fourier_eq h0 h1]

/-- With gravity the wave is the free wave seen from the falling frame, times a phase. -/
theorem wave_gravity (ħ m : ℝ) (g : V) (φ : V → ℂ) (x : V) (t : ℝ) :
    wave ħ m g φ x t = cexp (I * (m / ħ * (⟪g, x⟫ * t - ‖g‖ ^ 2 * t ^ 3 / 6) : ℝ)) *
      wave ħ m 0 φ (x - (t ^ 2 / 2) • g) t := by
  rw [wave, wave, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add, ← mul_add, ← ofReal_add]
  congr 4
  simp only [phase, inner_zero_left, inner_zero_right, norm_zero, inner_sub_right, inner_smul_right]
  ring

/-- **Free fall.** Gravity moves the whole density by `½ t² g` and changes nothing else. -/
theorem norm_wave_gravity (ħ m : ℝ) (g : V) (φ : V → ℂ) (x : V) (t : ℝ) :
    ‖wave ħ m g φ x t‖ = ‖wave ħ m 0 φ (x - (t ^ 2 / 2) • g) t‖ := by
  rw [wave_gravity, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

/-! ## C. The Fresnel integral -/

/-- The free wave as a limit of a damped one. -/
private theorem damped_eq {ψ₀ : V → ℂ} (h0 : Integrable ψ₀) {b : ℂ} (hb : 0 < b.re) (x : V) :
    ∫ w, cexp (-b * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * 𝓕 ψ₀ w =
      (π / b) ^ (Module.finrank ℝ V / 2 : ℂ) * ∫ y, cexp (-π ^ 2 * ‖x - y‖ ^ 2 / b) * ψ₀ y := by
  have hG : Integrable fun w : V => cexp (-b * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (2 * π * I) x
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure V))
    (ν := (volume : Measure V)) (L := innerₗ V) Real.continuous_fourierChar
    (by exact continuous_inner) hG h0
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext a b; exact real_inner_comm a b
  rw [hflip] at key
  change ∫ ξ, 𝓕 (fun w : V => cexp (-b * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫)) ξ • ψ₀ ξ =
    ∫ w, cexp (-b * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) • 𝓕 ψ₀ w at key
  simp only [smul_eq_mul] at key
  rw [← key, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [fourier_gaussian_innerProductSpace' hb, mul_assoc]

/-- The damping `ε` together with the free phase. -/
private noncomputable def damp (γ ε : ℝ) : ℂ := ε + γ * I

private theorem damp_re (γ ε : ℝ) : (damp γ ε).re = ε := by simp [damp]

private theorem damp_ne_zero {γ : ℝ} (hγ : 0 < γ) (ε : ℝ) : damp γ ε ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp [damp] at this; exact hγ.ne' this

private theorem continuous_damp (γ : ℝ) : Continuous (damp γ) := by unfold damp; fun_prop

private theorem damp_zero (γ : ℝ) : damp γ 0 = γ * I := by simp [damp]

private theorem tendsto_id_right : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The damping goes: the sum over plane waves. -/
private theorem tendsto_damped_sum (γ : ℝ) {φ : V → ℂ} (h1 : Integrable φ) (x : V) :
    Tendsto (fun ε : ℝ => ∫ w, cexp (-damp γ ε * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * φ w) (𝓝[>] 0)
      (𝓝 (∫ w, cexp (-damp γ 0 * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * φ w)) := by
  have hc := continuous_damp γ
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖φ w‖) ?_ ?_ h1.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    exact (by fun_prop : Continuous fun w : V =>
      cexp (-damp γ ε * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫)).aestronglyMeasurable.mul h1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun w => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-damp γ ε * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫ : ℂ).re = -(ε * ‖w‖ ^ 2) := by
      rw [add_re, show (2 * π * I * ⟪x, w⟫ : ℂ) = ((2 * π * ⟪x, w⟫ : ℝ) : ℂ) * I by push_cast; ring,
        re_ofReal_mul, I_re, mul_zero, add_zero,
        show (‖w‖ ^ 2 : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_mul_ofReal, neg_re, damp_re]
      ring
    rw [this]
    exact neg_nonpos.2 (mul_nonneg (le_of_lt hε) (sq_nonneg _))
  · refine Eventually.of_forall fun w => ?_
    have : Continuous fun ε : ℝ => cexp (-damp γ ε * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * φ w :=
      (continuous_exp.comp ((hc.neg.mul continuous_const).add continuous_const)).mul continuous_const
    exact (this.tendsto 0).comp tendsto_id_right

/-- The damping goes: the prefactor. -/
private theorem tendsto_damped_prefactor {γ : ℝ} (hγ : 0 < γ) (c : ℂ) :
    Tendsto (fun ε : ℝ => (π / damp γ ε) ^ c) (𝓝[>] 0) (𝓝 ((π / damp γ 0) ^ c)) := by
  have hd : Tendsto (damp γ) (𝓝[>] 0) (𝓝 (damp γ 0)) :=
    ((continuous_damp γ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun ε : ℝ => (π / damp γ ε : ℂ)) (𝓝[>] 0) (𝓝 (π / damp γ 0)) :=
    Filter.Tendsto.div (f := fun _ => (π : ℂ)) tendsto_const_nhds hd (damp_ne_zero hγ 0)
  have e : (π / damp γ 0 : ℂ) = ((-(π / γ) : ℝ) : ℂ) * I := by
    have : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    rw [damp_zero, div_mul_eq_div_div, Complex.div_I]; push_cast; ring
  have hs : (π / damp γ 0 : ℂ) ∈ slitPlane := by
    right
    rw [e, mul_I_im, ofReal_re]
    exact neg_ne_zero.2 (div_pos Real.pi_pos hγ).ne'
  exact (continuousAt_cpow_const hs).tendsto.comp hdiv

/-- The damping goes: the integral over the start. -/
private theorem tendsto_damped_start {γ : ℝ} (hγ : 0 < γ) {ψ₀ : V → ℂ} (h0 : Integrable ψ₀) (x : V) :
    Tendsto (fun ε : ℝ => ∫ y, cexp (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε) * ψ₀ y) (𝓝[>] 0)
      (𝓝 (∫ y, cexp (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ 0) * ψ₀ y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖ψ₀ y‖) ?_ ?_ h0.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    exact (by fun_prop : Continuous fun y : V =>
      cexp (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε)).aestronglyMeasurable.mul h0.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε : ℂ).re =
        -(π ^ 2 * ‖x - y‖ ^ 2) * (ε / Complex.normSq (damp γ ε)) := by
      rw [show (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε : ℂ) =
        ((-(π ^ 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ) * (damp γ ε)⁻¹ by
          push_cast; rw [div_eq_mul_inv]; ring, re_ofReal_mul, inv_re, damp_re]
    rw [this, neg_mul]
    exact neg_nonpos.2 (mul_nonneg (by positivity) (div_nonneg (le_of_lt hε) (normSq_nonneg _)))
  · refine Eventually.of_forall fun y => ?_
    have h2 : Tendsto (fun ε : ℝ => (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε : ℂ)) (𝓝[>] 0)
        (𝓝 (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ 0)) :=
      Filter.Tendsto.div (f := fun _ => (-π ^ 2 * ‖x - y‖ ^ 2 : ℂ)) tendsto_const_nhds
        (((continuous_damp γ).tendsto 0).mono_left nhdsWithin_le_nhds) (damp_ne_zero hγ 0)
    exact h2.cexp.mul_const _

/-- **The Fresnel integral.** For `t > 0` the free wave that starts from `ψ₀` is
`(m/2πiħt)^{d/2} ∫ e^{im|x-y|²/2ħt} ψ₀(y) dy`. -/
theorem wave_eq_fresnel {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) {ψ₀ : V → ℂ}
    (h0 : Integrable ψ₀) (h1 : Integrable (𝓕 ψ₀)) (x : V) :
    wave ħ m 0 (𝓕 ψ₀) x t = (m / (2 * π * I * ħ * t)) ^ (Module.finrank ℝ V / 2 : ℂ) *
      ∫ y, cexp (I * (m * ‖x - y‖ ^ 2 / (2 * ħ * t) : ℝ)) * ψ₀ y := by
  set γ : ℝ := 2 * π ^ 2 * ħ * t / m with hγ
  have hγ0 : 0 < γ := by have := Real.pi_pos; positivity
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : wave ħ m 0 (𝓕 ψ₀) x t =
      ∫ w, cexp (-damp γ 0 * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * 𝓕 ψ₀ w := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    congr 2
    rw [damp_zero, phase, hγ, real_inner_comm x w]
    simp only [inner_zero_left, inner_zero_right, norm_zero]
    push_cast; field_simp; ring
  have e2 : (π / damp γ 0 : ℂ) = m / (2 * π * I * ħ * t) := by
    rw [damp_zero, hγ]; push_cast; field_simp
  have e3 : ∀ y, cexp (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ 0) * ψ₀ y =
      cexp (I * (m * ‖x - y‖ ^ 2 / (2 * ħ * t) : ℝ)) * ψ₀ y := fun y => by
    congr 2
    rw [damp_zero, hγ, div_mul_eq_div_div, Complex.div_I]; push_cast; field_simp
  have R := (tendsto_damped_prefactor hγ0 (Module.finrank ℝ V / 2 : ℂ)).mul
    (tendsto_damped_start hγ0 h0 x)
  have hEq : (fun ε : ℝ => ∫ w, cexp (-damp γ ε * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) * 𝓕 ψ₀ w) =ᶠ[𝓝[>] 0]
      fun ε => (π / damp γ ε) ^ (Module.finrank ℝ V / 2 : ℂ) *
        ∫ y, cexp (-π ^ 2 * ‖x - y‖ ^ 2 / damp γ ε) * ψ₀ y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact damped_eq h0 (by rw [damp_re]; exact hε) x
  rw [e1, tendsto_nhds_unique (tendsto_damped_sum γ h1 x) (R.congr' hEq.symm), e2]
  simp_rw [e3]

end PhyslibColdAtoms.TimeOfFlight
