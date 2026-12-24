/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import PhyslibColdAtoms.ClassicalField.Averages
import PhyslibColdAtoms.ClassicalField.ThermalField

/-!
# The classical field without interactions, solved

## Overview

Without interactions each amplitude obeys `dc = -(G + i/ħ)Δ c dt + dη`, with `Δ = ε - μ` and
`⟨|dη|²⟩ = 2G kT dt`. This is an Ornstein-Uhlenbeck process, and its distribution is known in closed form.

## Key results

* `gaussian_fokkerPlanck` : **the explicit solution**. A Gaussian with the centre
  `mᵢ(t) = e^{-(Gᵢ + i/ħ)Δᵢt} mᵢ(0)` and the mean square width `sᵢ(t) = nᵢ + (sᵢ(0) - nᵢ)e^{-2GᵢΔᵢt}`,
  `nᵢ = kT/Δᵢ`, solves the Fokker-Planck equation. The start `sᵢ(0) = 0` is a field known exactly.
* `integral_gaussian`, `tendsto_gaussian` : it has total probability one, and at each point it tends to
  the thermal state `∏ᵢ e^{-|cᵢ|²/nᵢ}/(πnᵢ)`.
* `ideal_approach` : for *every* solution the average of `|cᵢ|²` approaches `kT/(εᵢ - μ)` exactly like
  `e^{-2Gᵢ(εᵢ - μ)t}`. So the levels closest to `μ` are the slowest.
* `isSolution_of_eigen`, `ideal_solution` : a solution in the sense of `IsSolution` that starts away from
  the thermal state, so the theorems about such solutions are not empty.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter Topology
open Complex (I)
open scoped ContDiff ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. The energy without interactions -/

/-- The energy `∑ᵢ Δᵢ|cᵢ|²`. -/
noncomputable def idealEnergy (Δ : ι → ℝ) (c : ι → ℂ) : ℝ := ∑ i, Δ i * ‖c i‖ ^ 2

/-- The real part (`b = false`) or the imaginary part (`b = true`) of `cᵢ`. -/
noncomputable def coord (k : ι × Bool) : (ι → ℂ) →L[ℝ] ℝ :=
  (if k.2 then Complex.imCLM else Complex.reCLM).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) k.1)

omit [Fintype ι] [DecidableEq ι] in
theorem coord_false (i : ι) (c : ι → ℂ) : coord (i, false) c = (c i).re := by simp [coord]

omit [Fintype ι] [DecidableEq ι] in
theorem coord_true (i : ι) (c : ι → ℂ) : coord (i, true) c = (c i).im := by simp [coord]

omit [Fintype ι] in
theorem coord_unitDir (k : ι × Bool) : coord k (unitDir k) = 1 := by
  rcases k with ⟨i, _ | _⟩ <;> simp [coord, unitDir]

omit [DecidableEq ι] in
theorem temperate_idealEnergy (Δ : ι → ℝ) : (idealEnergy Δ).HasTemperateGrowth := temperate_weighted Δ

variable {Δ w : ι → ℝ} {c m : ι → ℂ}

theorem along_idealEnergy (w : ι → ℝ) (k : ι × Bool) (c : ι → ℂ) :
    along (fun _ => unitDir k) (idealEnergy w) c = 2 * w k.1 * coord k c := by
  have h : fderiv ℝ (idealEnergy w) c (unitDir k) = _ := fderiv_weighted w c (unitDir k)
  rw [along, h, sum_eq_single k.1]
  · rcases k with ⟨i, _ | _⟩ <;> simp [coord, unitDir] <;> ring
  · intro j _ hj
    simp [unitDir, Pi.single_eq_of_ne hj]
  · simp

omit [DecidableEq ι] in
theorem along_idealEnergy_sub (X : (ι → ℂ) → ι → ℂ) (w : ι → ℝ) (c m : ι → ℂ) :
    along X (fun c => idealEnergy w (c - m)) c = 2 * ∑ i, w i * (conj (c i - m i) * X c i).re := by
  have h : fderiv ℝ (idealEnergy w) (c - m) (X c) = _ := fderiv_weighted w (c - m) (X c)
  rw [along, fderiv_comp_sub, h]
  rfl

theorem along_unitDir_sub (w : ι → ℝ) (k : ι × Bool) (c m : ι → ℂ) :
    along (fun _ => unitDir k) (fun c => idealEnergy w (c - m)) c = 2 * w k.1 * coord k (c - m) := by
  rw [← along_idealEnergy w k (c - m), along, fderiv_comp_sub, along]

theorem hamiltonField_ideal (hbar : ℝ) (Δ : ι → ℝ) (c : ι → ℂ) (i : ι) :
    hamiltonField hbar (idealEnergy Δ) c i = -(I / hbar) * (Δ i * c i) := by
  rw [hamiltonField, conjGrad_unique (F := fun i => Δ i * c i) fun v => ?_]
  have h : fderiv ℝ (idealEnergy Δ) c v = _ := fderiv_weighted Δ c v
  rw [h]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-! ## B. The explicit solution -/

/-- A Gaussian in the space of amplitudes, `∏ᵢ e^{-|cᵢ - mᵢ|²/sᵢ}/(πsᵢ)`. -/
noncomputable def gaussian (m : ι → ℂ) (s : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∏ i, exp (-(‖c i - m i‖ ^ 2 / s i)) / (π * s i)

omit [DecidableEq ι] in
theorem gaussian_eq (m : ι → ℂ) (s : ι → ℝ) (c : ι → ℂ) :
    gaussian m s c = (∏ i, π * s i)⁻¹ * exp (-idealEnergy (fun i => (s i)⁻¹) (c - m)) := by
  rw [gaussian, prod_div_distrib, ← exp_sum, idealEnergy, sum_neg_distrib, div_eq_inv_mul]
  congr 4
  exact funext fun i => by rw [Pi.sub_apply, div_eq_inv_mul]

omit [DecidableEq ι] in
/-- The Gaussian has total probability one. -/
theorem integral_gaussian (m : ι → ℂ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) : ∫ c, gaussian m s c = 1 := by
  have h1 : ∀ i, ∫ z : ℂ, exp (-(‖z - m i‖ ^ 2 / s i)) / (π * s i) = 1 := fun i => by
    have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (inv_pos.2 (hs i))
    rw [integral_div, integral_sub_right_eq_self (fun z : ℂ => exp (-(‖z‖ ^ 2 / s i))) (m i)]
    have e : ∀ z : ℂ, exp (-(‖z‖ ^ 2 / s i)) = exp (-(s i)⁻¹ * ‖z‖ ^ 2) := fun z => by
      congr 1; ring
    simp only [e]
    rw [h2, Complex.finrank_real_complex, show ((2 : ℕ) / 2 : ℝ) = 1 by norm_num, rpow_one, div_inv_eq_mul]
    exact div_self (mul_pos pi_pos (hs i)).ne'
  have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    fun (i : ι) (z : ℂ) => exp (-(‖z - m i‖ ^ 2 / s i)) / (π * s i)
  rw [show (fun c => gaussian m s c) = fun c : ι → ℂ => ∏ i, exp (-(‖c i - m i‖ ^ 2 / s i)) / (π * s i)
    from rfl, this]
  exact prod_eq_one fun i _ => h1 i

/-- The Fokker-Planck operator applied to a Gaussian. -/
theorem fokkerPlanck_gaussian (hbar kT : ℝ) (G Δ : ι → ℝ) (m : ι → ℂ) (s : ι → ℝ) (c : ι → ℂ) :
    (growth hbar kT G (idealEnergy Δ)).fokkerPlanck (idealEnergy Δ) (gaussian m s) c =
      gaussian m s c * ∑ i, (2 * (s i)⁻¹ * (conj (c i - m i) * (-(I / hbar) * (Δ i * c i))).re +
        (2 * G i * Δ i - 2 * G i * kT * (s i)⁻¹ - 2 * G i * Δ i * (s i)⁻¹ * (conj (c i - m i) * c i).re +
          2 * G i * kT * (s i)⁻¹ ^ 2 * ‖c i - m i‖ ^ 2)) := by
  set w : ι → ℝ := fun i => (s i)⁻¹ with hw
  set a : ℝ := (∏ i, π * s i)⁻¹
  have hp : gaussian m s = fun c => a * exp (-idealEnergy w (c - m)) := funext (gaussian_eq m s)
  have dE : Differentiable ℝ fun c => idealEnergy w (c - m) :=
    (differentiable_of_temperate (temperate_idealEnergy w)).comp (differentiable_id.sub_const m)
  have dp : Differentiable ℝ (gaussian m s) := by
    rw [hp]; exact dE.neg.exp.const_mul a
  have ap : ∀ (X : (ι → ℂ) → ι → ℂ) c, along X (gaussian m s) c =
      -along X (fun c => idealEnergy w (c - m)) c * gaussian m s c := fun X c => by
    have h1 : DifferentiableAt ℝ (fun c => exp (-idealEnergy w (c - m))) c := (dE c).neg.exp
    rw [hp, along_const_mul _ h1, along_exp_neg (dE c)]; ring
  -- the current is the density times a linear function
  let J : ι × Bool → (ι → ℂ) → ℝ := fun k c =>
    G k.1 * Δ k.1 * coord k c - G k.1 * kT * w k.1 * coord k (c - m)
  have hJ : ∀ k, (growth hbar kT G (idealEnergy Δ)).current (idealEnergy Δ) (gaussian m s) k =
      fun c => gaussian m s c * J k c := fun k => funext fun c => by
    rw [Dynamics.current, ap]
    simp only [growth, along_idealEnergy, along_unitDir_sub, J]
    ring
  have hJd : ∀ k c, HasFDerivAt (J k)
      ((G k.1 * Δ k.1) • coord k - (G k.1 * kT * w k.1) • coord k) c := fun k c => by
    have h1 : HasFDerivAt (fun c => coord k (c - m)) (coord k) c :=
      (coord k).hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const m)
    exact ((coord k).hasFDerivAt.const_mul _).fun_sub (h1.const_mul _)
  have hJa : ∀ k c, along (fun _ => unitDir k) (J k) c = G k.1 * Δ k.1 - G k.1 * kT * w k.1 :=
    fun k c => by
      rw [along, (hJd k c).fderiv]
      simp [coord_unitDir]
  rw [Dynamics.fokkerPlanck, ap, mul_sum]
  simp only [hJ]
  have hk : ∀ k, along ((growth hbar kT G (idealEnergy Δ)).dir k) (fun c => gaussian m s c * J k c) c =
      gaussian m s c * (G k.1 * Δ k.1 - G k.1 * kT * w k.1 -
        2 * w k.1 * coord k (c - m) * J k c) := fun k => by
    rw [along_mul (dp c) (hJd k c).differentiableAt, ap]
    simp only [growth, hJa, along_unitDir_sub]
    ring
  simp only [hk, Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 : -(-along (growth hbar kT G (idealEnergy Δ)).stream (fun c => idealEnergy w (c - m)) c *
      gaussian m s c) = ∑ i, gaussian m s c *
        (2 * w i * (conj (c i - m i) * (-(I / hbar) * (Δ i * c i))).re) := by
    rw [show (growth hbar kT G (idealEnergy Δ)).stream = hamiltonField hbar (idealEnergy Δ) from rfl,
      along_idealEnergy_sub, neg_mul, neg_neg, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [hamiltonField_ideal]; ring
  rw [h0, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [J, coord_false, coord_true, Pi.sub_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The centre of the distribution, `e^{-(Gᵢ + i/ħ)Δᵢt} mᵢ`. -/
noncomputable def centre (hbar : ℝ) (G Δ : ι → ℝ) (m : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  Complex.exp (-((G i + I / hbar) * Δ i) * t) * m i

/-- The mean square width of the distribution, `nᵢ + (sᵢ - nᵢ)e^{-2GᵢΔᵢt}` with `nᵢ = kT/Δᵢ`. -/
noncomputable def width (kT : ℝ) (G Δ s : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  kT / Δ i + (s i - kT / Δ i) * exp (-(2 * G i * Δ i * t))

omit [Fintype ι] [DecidableEq ι] in
theorem width_pos {kT : ℝ} (hT : 0 < kT) {G Δ s : ι → ℝ} (hG : ∀ i, 0 < G i) (hΔ : ∀ i, 0 < Δ i)
    (hs : ∀ i, 0 ≤ s i) {t : ℝ} (ht : 0 < t) (i : ι) : 0 < width kT G Δ s t i := by
  have h1 : exp (-(2 * G i * Δ i * t)) < 1 := by
    rw [exp_lt_one_iff]
    have := mul_pos (mul_pos (mul_pos two_pos (hG i)) (hΔ i)) ht
    linarith
  have h2 : 0 < kT / Δ i := div_pos hT (hΔ i)
  have h3 := mul_nonneg (hs i) (exp_pos (-(2 * G i * Δ i * t))).le
  rw [width]
  nlinarith

/-- **The explicit solution of the Fokker-Planck equation** without interactions, from any centre `m` and
any widths `s ≥ 0`. For `s = 0` the field is known exactly at the start. -/
theorem gaussian_fokkerPlanck (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G Δ s : ι → ℝ} (hG : ∀ i, 0 < G i)
    (hΔ : ∀ i, 0 < Δ i) (hs : ∀ i, 0 ≤ s i) (m : ι → ℂ) {t : ℝ} (ht : 0 < t) (c : ι → ℂ) :
    HasDerivAt (fun t => gaussian (centre hbar G Δ m t) (width kT G Δ s t) c)
      ((growth hbar kT G (idealEnergy Δ)).fokkerPlanck (idealEnergy Δ)
        (gaussian (centre hbar G Δ m t) (width kT G Δ s t)) c) t := by
  have hw := width_pos hT hG hΔ hs ht
  -- one factor
  have key : ∀ i, HasDerivAt (fun t => exp (-(‖c i - centre hbar G Δ m t i‖ ^ 2 / width kT G Δ s t i)) /
      (π * width kT G Δ s t i))
      (exp (-(‖c i - centre hbar G Δ m t i‖ ^ 2 / width kT G Δ s t i)) / (π * width kT G Δ s t i) *
        (2 * (width kT G Δ s t i)⁻¹ *
          (conj (c i - centre hbar G Δ m t i) * (-(I / hbar) * (Δ i * c i))).re +
        (2 * G i * Δ i - 2 * G i * kT * (width kT G Δ s t i)⁻¹ - 2 * G i * Δ i * (width kT G Δ s t i)⁻¹ *
          (conj (c i - centre hbar G Δ m t i) * c i).re +
          2 * G i * kT * (width kT G Δ s t i)⁻¹ ^ 2 * ‖c i - centre hbar G Δ m t i‖ ^ 2))) t := fun i => by
    have h1 : HasDerivAt (fun t => centre hbar G Δ m t i)
        (-((G i + I / hbar) * Δ i) * centre hbar G Δ m t i) t := by
      have h : HasDerivAt (fun t : ℝ => -((G i + I / hbar) * Δ i) * (t : ℂ))
          (-((G i + I / hbar) * Δ i)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-((G i + I / hbar) * Δ i : ℂ))
      refine (h.cexp.mul_const (m i)).congr_deriv ?_
      rw [centre]; ring
    have h2 : HasDerivAt (fun t => width kT G Δ s t i)
        (2 * G i * kT - 2 * G i * Δ i * width kT G Δ s t i) t := by
      have h : HasDerivAt (fun t : ℝ => -(2 * G i * Δ i * t)) (-(2 * G i * Δ i)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * G i * Δ i)).fun_neg
      refine ((h.exp.const_mul (s i - kT / Δ i)).const_add (kT / Δ i)).congr_deriv ?_
      have := (hΔ i).ne'
      rw [width]; field_simp; ring
    have h3 : HasDerivAt (fun t => ‖c i - centre hbar G Δ m t i‖ ^ 2)
        (2 * (conj (c i - centre hbar G Δ m t i) *
          ((G i + I / hbar) * Δ i * centre hbar G Δ m t i)).re) t := by
      refine (h1.const_sub (c i)).norm_sq.congr_deriv ?_
      rw [Complex.inner]
      congr 2; ring
    have hne := (hw i).ne'
    refine ((h3.fun_div h2 hne).fun_neg.exp.fun_div (h2.const_mul π)
      (mul_ne_zero pi_ne_zero hne)).congr_deriv ?_
    generalize width kT G Δ s t i = σ at hne ⊢
    generalize centre hbar G Δ m t i = z
    generalize exp (-(‖c i - z‖ ^ 2 / σ)) = e
    have hI : I / (hbar : ℂ) = ((hbar⁻¹ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hI]
    generalize hbar⁻¹ = b
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      map_sub]
    field_simp
    ring
  rw [fokkerPlanck_gaussian]
  refine (HasDerivAt.fun_finsetProd fun i _ => key i).congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ (mem_univ i)]
  rfl

omit [DecidableEq ι] in
/-- **The thermal state is reached**: at each point the explicit solution tends to
`∏ᵢ e^{-|cᵢ|²/nᵢ}/(πnᵢ)` with `nᵢ = kT/Δᵢ`. -/
theorem tendsto_gaussian (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G Δ : ι → ℝ} (hG : ∀ i, 0 < G i)
    (hΔ : ∀ i, 0 < Δ i) (s : ι → ℝ) (m c : ι → ℂ) :
    Tendsto (fun t => gaussian (centre hbar G Δ m t) (width kT G Δ s t) c) atTop
      (𝓝 (gaussian 0 (fun i => kT / Δ i) c)) := by
  refine tendsto_finsetProd _ fun i _ => ?_
  have hr : 0 < 2 * G i * Δ i := by have := hG i; have := hΔ i; positivity
  have h0 : ∀ r : ℝ, 0 < r → Tendsto (fun t : ℝ => exp (-(r * t))) atTop (𝓝 0) := fun r hr =>
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h1 : Tendsto (fun t => width kT G Δ s t i) atTop (𝓝 (kT / Δ i)) := by
    simpa [width] using ((h0 _ hr).const_mul (s i - kT / Δ i)).const_add (kT / Δ i)
  have h2 : Tendsto (fun t => centre hbar G Δ m t i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (h0 (G i * Δ i) (mul_pos (hG i) (hΔ i))).mul_const ‖m i‖
    rw [zero_mul] at h3
    refine h3.congr fun t => ?_
    rw [centre, norm_mul, Complex.norm_exp]
    congr 2
    have hI : I / (hbar : ℂ) = ((hbar⁻¹ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hI]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hn : kT / Δ i ≠ 0 := (div_pos hT (hΔ i)).ne'
  have h4 : Tendsto (fun t => ‖c i - centre hbar G Δ m t i‖ ^ 2) atTop (𝓝 (‖c i - 0‖ ^ 2)) :=
    ((tendsto_const_nhds.sub h2).norm).pow 2
  exact ((h4.div h1 hn).neg.rexp).div (h1.const_mul π) (mul_ne_zero pi_ne_zero hn)

/-! ## C. Every solution -/

omit [DecidableEq ι] in
theorem normSq_eq_ideal [DecidableEq ι] (i : ι) :
    (fun c : ι → ℂ => ‖c i‖ ^ 2) = idealEnergy (Pi.single i 1) := funext fun c => by
  rw [idealEnergy, sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- Damping and noise act on `|cᵢ|²` as `-2GᵢΔᵢ(|cᵢ|² - kT/Δᵢ)`, and the motion does not change it. -/
theorem ideal_drift (hbar : ℝ) {kT : ℝ} (hT : kT ≠ 0) (G : ι → ℝ) {Δ : ι → ℝ} {i : ι} (hΔ : Δ i ≠ 0)
    (c : ι → ℂ) :
    along (growth hbar kT G (idealEnergy Δ)).stream (fun c => ‖c i‖ ^ 2) c = 0 ∧
    (growth hbar kT G (idealEnergy Δ)).drift (fun c => kT⁻¹ * idealEnergy Δ c) (fun c => ‖c i‖ ^ 2) c =
      -(2 * G i * Δ i) * (‖c i‖ ^ 2 - kT / Δ i) := by
  have hd := differentiable_of_temperate (temperate_idealEnergy Δ)
  constructor
  · rw [along, fderiv_normSq]
    change 2 * (conj (c i) * hamiltonField hbar (idealEnergy Δ) c i).re = 0
    rw [hamiltonField_ideal]
    have hI : I / (hbar : ℂ) = ((hbar⁻¹ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hI]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  · have h1 : ∀ k, along (fun _ => unitDir k) (fun c : ι → ℂ => ‖c i‖ ^ 2) = fun c =>
        2 * (Pi.single i 1 : ι → ℝ) k.1 * coord k c := fun k => funext fun c => by
      rw [normSq_eq_ideal, along_idealEnergy]
    have h2 : ∀ k, along (fun _ => unitDir k)
        (fun c => 2 * (Pi.single i 1 : ι → ℝ) k.1 * coord k c) c = 2 * (Pi.single i 1 : ι → ℝ) k.1 :=
      fun k => by
        rw [along_const_mul _ (coord k).differentiableAt, along, (coord k).hasFDerivAt.fderiv,
          coord_unitDir, mul_one]
    rw [Dynamics.drift]
    simp only [growth, h1, h2, along_const_mul _ (hd c), along_idealEnergy]
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · simp only [Fintype.sum_bool, Pi.single_eq_same, coord_false, coord_true,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp
      ring
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp

section Eigen

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] {M : Dynamics κ E}
  {U A : E → ℝ}

omit [NormedSpace ℝ E] in
/-- A bounded factor that depends on time only does no harm. -/
theorem PolyBound.loc_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContinuousAt φ t) {f : E → F} (hf : PolyBound f) : LocBound t fun s x => φ s • f x := by
  obtain ⟨k, C, hC, h⟩ := hf.exists_nonneg
  refine ⟨k, (|φ t| + 1) * C, by positivity, ?_⟩
  have h1 : ∀ᶠ s in 𝓝 t, |φ s| < |φ t| + 1 := hφ.abs.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1] with s hs x
  rw [norm_smul, mul_assoc, Real.norm_eq_abs]
  exact mul_le_mul hs.le (h x) (norm_nonneg _) (by positivity)

/-- **Explicit solutions from eigenfunctions**: if the motion keeps `A` and `ℒA = -r(A - a)`, then
`h = 1 + αe^{-rt}(A - a)` is a solution. -/
theorem isSolution_of_eigen (hA : A.HasTemperateGrowth) {r a : ℝ} (h0 : ∀ x, along M.stream A x = 0)
    (he : ∀ x, M.drift U A x = -r * (A x - a)) (α : ℝ) :
    IsSolution M U fun t x => 1 + α * exp (-(r * t)) * (A x - a) := by
  have hAd := differentiable_of_temperate hA
  have f1 : ∀ t, (fderiv ℝ fun x => 1 + α * exp (-(r * t)) * (A x - a)) =
      fun x => (α * exp (-(r * t))) • fderiv ℝ A x := fun t => funext fun x =>
    (((hAd x).hasFDerivAt.sub_const a).const_mul (α * exp (-(r * t)))).const_add 1 |>.fderiv
  have hA1 := differentiable_of_temperate (temperate_fderiv hA)
  have f2 : ∀ t, fderiv ℝ (fderiv ℝ fun x => 1 + α * exp (-(r * t)) * (A x - a)) =
      fun x => (α * exp (-(r * t))) • fderiv ℝ (fderiv ℝ A) x := fun t => by
    rw [f1]
    exact funext fun x => ((hA1 x).hasFDerivAt.const_smul (α * exp (-(r * t)))).fderiv
  have hφ : Continuous fun t => α * exp (-(r * t)) := by fun_prop
  have a1 : ∀ X t, along X (fun x => 1 + α * exp (-(r * t)) * (A x - a)) =
      fun x => α * exp (-(r * t)) * along X A x := fun X t => funext fun x => by
    rw [along, f1]; rfl
  exact
    { smooth := fun t _ => contDiff_const.add
        (contDiff_const.mul ((hA.1.of_le (by simp)).sub contDiff_const))
      eqn := fun t _ x => by
        have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-r) t := by
          simpa using ((hasDerivAt_id t).const_mul r).fun_neg
        refine (((h1.exp.const_mul α).mul_const (A x - a)).const_add 1).congr_deriv ?_
        have h2 : M.relax U (fun x => 1 + α * exp (-(r * t)) * (A x - a)) x =
            α * exp (-(r * t)) * M.drift U A x := by
          have h5 : along M.stream (fun x => 1 + α * exp (-(r * t)) * (A x - a)) x = 0 := by
            rw [a1]; simp only [h0, mul_zero]
          rw [Dynamics.relax, h5, neg_zero, zero_add, Dynamics.drift, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          have h3 : along (M.dir k) (fun x => α * exp (-(r * t)) * along (M.dir k) A x) x =
              α * exp (-(r * t)) * along (M.dir k) (along (M.dir k) A) x := by
            rw [along, along, show (fun x => α * exp (-(r * t)) * along (M.dir k) A x) =
              (α * exp (-(r * t))) • along (M.dir k) A from rfl, fderiv_const_smul_field]
            rfl
          simp only [a1, h3]
          ring
        rw [h2, he]; ring
      bound := fun t _ => (polyBound_const (1 : ℝ)).loc.add
        (((polyBound_of_temperate hA).sub (polyBound_const a)).loc_smul hφ.continuousAt)
      bound₁ := fun t _ => by
        simp only [f1]; exact (polyBound_fderiv hA).loc_smul hφ.continuousAt
      bound₂ := fun t _ => by
        simp only [f2]
        exact (polyBound_fderiv (temperate_fderiv hA)).loc_smul hφ.continuousAt }

end Eigen

namespace Modes

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (F : Modes ν ι)

theorem energy_ideal (hg : F.g = 0) : F.energy = idealEnergy fun i => F.ε i - F.μ := funext fun c => by
  rw [energy, hg, zero_div, zero_mul, add_zero, idealEnergy]

/-- **Each mode approaches its thermal occupation at the rate `2Gᵢ(εᵢ - μ)`**, whatever the start. -/
theorem ideal_approach (hg : F.g = 0) (hμ : ∀ i, F.μ < F.ε i) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT)
    (G : ι → ℝ) (i : ι) {h : ℝ → (ι → ℂ) → ℝ}
    (hh : IsSolution (growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h)
    (hm : ∀ t, 0 < t → thermalMean kT F.energy (h t) = 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    thermalMean kT F.energy (fun c => ‖c i‖ ^ 2 * h t c) - kT / (F.ε i - F.μ) =
      exp (-(2 * G i * (F.ε i - F.μ) * (t - s))) *
        (thermalMean kT F.energy (fun c => ‖c i‖ ^ 2 * h s c) - kT / (F.ε i - F.μ)) := by
  have hU := F.confined (.inr ⟨hg, hμ⟩) hT
  have hreg := growth_regular hbar kT G F.temperate_energy
  have hd := differentiable_of_temperate F.temperate_energy
  have hZ := hU.partition_pos (μ := (volume : Measure (ι → ℂ)))
  refine average_eq_of_eigen (μ := (volume : Measure (ι → ℂ))) hU
    { stream_growth := hreg.stream_growth
      stream_div := hreg.stream_div
      stream_energy := fun c => by rw [along_const_mul _ (hd c), hreg.stream_energy, mul_zero]
      dir_growth := hreg.dir_growth
      dir_div := hreg.dir_div } (temperate_normSq i) (fun c => ?_) hh (fun t ht => ?_) hs ht
  · have := ideal_drift hbar hT.ne' G (Δ := fun i => F.ε i - F.μ) (sub_pos.2 (hμ i)).ne' c
    rw [F.energy_ideal hg, this.1, this.2, zero_add]
  · have := hm t ht
    rwa [thermalMean, mean, div_eq_one_iff_eq hZ.ne'] at this

/-- **A solution away from the thermal state**: `h = 1 + αe^{-2Gᵢ(εᵢ - μ)t}(|cᵢ|²/nᵢ - 1)`. For
`0 ≤ α ≤ 1` it is a probability distribution, and mode `i` starts with `(1 + α)nᵢ` atoms. -/
theorem ideal_solution (hg : F.g = 0) (hμ : ∀ i, F.μ < F.ε i) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT)
    {G : ι → ℝ} (hG : ∀ i, 0 < G i) (i : ι) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    let n := kT / (F.ε i - F.μ)
    let h : ℝ → (ι → ℂ) → ℝ := fun t c =>
      1 + α / n * exp (-(2 * G i * (F.ε i - F.μ) * t)) * (‖c i‖ ^ 2 - n)
    IsSolution (growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h ∧
      (∀ t, 0 ≤ t → ∀ c, 0 ≤ h t c) ∧ ∀ t, thermalMean kT F.energy (h t) = 1 := by
  intro n h
  have hΔ : 0 < F.ε i - F.μ := sub_pos.2 (hμ i)
  have hn : 0 < n := div_pos hT hΔ
  have hdr := ideal_drift hbar hT.ne' G (Δ := fun i => F.ε i - F.μ) hΔ.ne'
  refine ⟨?_, fun t ht c => ?_, fun t => ?_⟩
  · rw [F.energy_ideal hg]
    exact isSolution_of_eigen (temperate_normSq i) (fun c => (hdr c).1) (fun c => (hdr c).2) (α / n)
  · have he : exp (-(2 * G i * (F.ε i - F.μ) * t)) ≤ 1 := by
      rw [exp_le_one_iff]
      have := mul_nonneg (mul_pos (mul_pos two_pos (hG i)) hΔ).le ht
      linarith
    have hp := exp_pos (-(2 * G i * (F.ε i - F.μ) * t))
    have e : h t c = 1 - α * exp (-(2 * G i * (F.ε i - F.μ) * t)) +
        α / n * exp (-(2 * G i * (F.ε i - F.μ) * t)) * ‖c i‖ ^ 2 := by
      simp only [h]; field_simp; ring
    rw [e]
    have := (mul_le_mul h1 he hp.le zero_le_one).trans_eq (one_mul 1)
    have : 0 ≤ α / n * exp (-(2 * G i * (F.ε i - F.μ) * t)) * ‖c i‖ ^ 2 := by positivity
    linarith
  · have hU := F.confined (.inr ⟨hg, hμ⟩) hT
    have hZ := hU.partition_pos (μ := (volume : Measure (ι → ℂ)))
    have hN := F.mean_normSq_ideal hg hμ hT i
    set b := α / n * exp (-(2 * G i * (F.ε i - F.μ) * t))
    have i1 : Integrable (fun c : ι → ℂ => ‖c i‖ ^ 2 * exp (-(kT⁻¹ * F.energy c))) :=
      hU.integrable_mul (differentiable_of_temperate (temperate_normSq i)).continuous
        (polyBound_of_temperate (temperate_normSq i))
    have i2 : Integrable (fun c : ι → ℂ => exp (-(kT⁻¹ * F.energy c))) := hU.integrable_exp
    rw [thermalMean, mean, div_eq_iff hZ.ne'] at hN ⊢
    have e : ∀ c, h t c * exp (-(kT⁻¹ * F.energy c)) = (1 - b * n) * exp (-(kT⁻¹ * F.energy c)) +
        b * (‖c i‖ ^ 2 * exp (-(kT⁻¹ * F.energy c))) := fun c => by simp only [h]; ring
    simp only [e]
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, hN]
    change (1 - b * n) * partition volume _ + b * (n * partition volume _) = 1 * partition volume _
    ring

/-- **The interacting field reaches its thermal averages exponentially fast.** With damping and noise in
every mode there is one rate `λ > 0` for all initial states and all quantities `A`:
`|⟨A⟩ₜ - ⟨A⟩| ≤ e^{-λ(t - s)} √(⟨A²⟩ ⟨(hₛ - 1)²⟩)`. -/
theorem average_approaches (hF : F.Stable) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G : ι → ℝ}
    (hG : ∀ i, 0 < G i) : ∃ lam > 0, ∀ (h : ℝ → (ι → ℂ) → ℝ),
      IsSolution (growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h →
      (∀ t, 0 < t → thermalMean kT F.energy (h t) = 1) →
      ∀ A : (ι → ℂ) → ℝ, Continuous A → PolyBound A → ∀ s t, 0 < s → s ≤ t →
        |thermalMean kT F.energy (fun c => A c * h t c) - thermalMean kT F.energy A| ≤
          exp (-(lam * (t - s))) * √(thermalMean kT F.energy (fun c => A c ^ 2) *
            thermalMean kT F.energy fun c => (h s c - 1) ^ 2) := by
  obtain ⟨lam, hlam, hgap⟩ := F.thermal_gap hF hbar hT hG
  have hU := F.confined hF hT
  have hreg := growth_regular hbar kT G F.temperate_energy
  have hd := differentiable_of_temperate F.temperate_energy
  have hZ := hU.partition_pos (μ := (volume : Measure (ι → ℂ)))
  refine ⟨lam, hlam, fun h hh hm A hA bA s t hs hst => ?_⟩
  exact average_decay (μ := (volume : Measure (ι → ℂ))) hU
    { stream_growth := hreg.stream_growth
      stream_div := hreg.stream_div
      stream_energy := fun c => by rw [along_const_mul _ (hd c), hreg.stream_energy, mul_zero]
      dir_growth := hreg.dir_growth
      dir_div := hreg.dir_div } hlam hgap hh
    (fun t ht => by
      have := hm t ht
      rwa [thermalMean, mean, div_eq_one_iff_eq hZ.ne'] at this) hA bA hs hst

end Modes

end PhyslibColdAtoms.ClassicalField
