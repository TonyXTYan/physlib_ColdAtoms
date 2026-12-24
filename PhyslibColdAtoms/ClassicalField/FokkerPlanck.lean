/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.ClassicalField.PhaseSpace

/-!
# Noise, damping and the thermal state

## Overview

A classical field `c` with energy `K` moves along a field `X₀` that keeps `K` (the projected
Gross-Pitaevskii equation), is damped along directions `Xₖ` with friction `Γₖ`, and is kicked along the
same directions by independent white noises of strength `Dₖ`:

  `dc = X₀ dt - ∑ₖ Γₖ (XₖK) Xₖ dt + ∑ₖ √(2Dₖ) Xₖ ∘ dWₖ`.

The density `p` of many such fields obeys the Fokker-Planck equation

  `∂ₜp = -X₀p + ∑ₖ Xₖ(Γₖ p XₖK + Dₖ Xₖp)`,

for fields `X₀, Xₖ` without divergence. Constant `Xₖ` (real and imaginary part of each mode) give the
simple growth form of the stochastic projected Gross-Pitaevskii equation, exchange of atoms with a
reservoir. `Xₖ` that depend on `c` and keep the number of atoms, `Xₖ = i P(uₖψ)` with real `uₖ`, give
its energy-damping (scattering) form.

## Key results

* `fokkerPlanck_gibbs` : at `Γₖ = Dₖ/kT` the Gibbs density does not change.
* `fokkerPlanck_gibbs_iff` : conversely, a Gibbs density that does not change needs `Γₖ = Dₖ/kT` in every
  direction in which the energy changes, provided no direction is overdamped while another is
  underdamped.
* `temperature_unique` : with one ratio `Γₖ/Dₖ = β'` for all `k`, the Gibbs density at `β` is stationary
  if and only if `β = β'`. **The ratio of friction to noise is the temperature.**
* `current_gibbs_iff` : with any ratios, no current flows along `Xₖ` if and only if `Γₖ = Dₖ/kT`.
* `fokkerPlanck_mul_gibbs` : in terms of `h = p/p_Gibbs` the equation is `∂ₜh = relax h`.
* `mean_along` : for any smooth field `Y`, `⟨YK⟩ = kT⟨div Y⟩` in the thermal state.

## What is assumed

The Fokker-Planck equation is the starting point. Mathlib has no stochastic integral yet, so its
derivation from the stochastic equation above is not proved here.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter
open scoped ContDiff

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

/-- Motion, damping and noise of a classical field. -/
structure Dynamics (κ E : Type*) where
  /-- The motion without damping and noise. -/
  stream : E → E
  /-- The directions of damping and noise. -/
  dir : κ → E → E
  /-- Friction `Γₖ`. -/
  friction : κ → ℝ
  /-- Noise strength `Dₖ`. -/
  noise : κ → ℝ

/-- The fields are smooth, grow at most like a power, have no divergence, and the motion without
damping keeps the energy `K`. -/
structure Dynamics.Regular (M : Dynamics κ E) (K : E → ℝ) : Prop where
  stream_growth : M.stream.HasTemperateGrowth
  stream_div : ∀ x, divergence M.stream x = 0
  stream_energy : ∀ x, along M.stream K x = 0
  dir_growth : ∀ k, (M.dir k).HasTemperateGrowth
  dir_div : ∀ k x, divergence (M.dir k) x = 0

/-- The part of the probability current along `Xₖ` due to damping and noise, up to its sign. -/
noncomputable def Dynamics.current (M : Dynamics κ E) (K p : E → ℝ) (k : κ) (x : E) : ℝ :=
  M.friction k * p x * along (M.dir k) K x + M.noise k * along (M.dir k) p x

/-- Right-hand side of the Fokker-Planck equation, `-X₀p + ∑ₖ Xₖ(Γₖ p XₖK + Dₖ Xₖp)`. -/
noncomputable def Dynamics.fokkerPlanck (M : Dynamics κ E) (K p : E → ℝ) (x : E) : ℝ :=
  -along M.stream p x + ∑ k, along (M.dir k) (M.current K p k) x

/-- The unnormalised Gibbs density `e^{-βK}`, `β = 1/kT`. -/
noncomputable def weight (β : ℝ) (K : E → ℝ) (x : E) : ℝ := exp (-(β * K x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weight_pos (β : ℝ) (K : E → ℝ) (x : E) : 0 < weight β K x := exp_pos _

variable {M : Dynamics κ E} {K : E → ℝ} {β : ℝ} {x : E}

theorem differentiable_weight (hK : Differentiable ℝ K) : Differentiable ℝ (weight β K) := fun x =>
  ((hK x).const_mul β).neg.exp

theorem along_weight (X : E → E) (hK : DifferentiableAt ℝ K x) :
    along X (weight β K) x = -(β * along X K x) * weight β K x := by
  unfold weight
  rw [along_exp_neg (hK.const_mul β), along_const_mul β hK]

omit [Fintype κ] in
/-- In the Gibbs density the current along `Xₖ` is `(Γₖ - βDₖ) p XₖK`. -/
theorem current_gibbs (k : κ) (hK : DifferentiableAt ℝ K x) :
    M.current K (weight β K) k x =
      (M.friction k - β * M.noise k) * (weight β K x * along (M.dir k) K x) := by
  rw [Dynamics.current, along_weight _ hK]; ring

omit [Fintype κ] in
/-- **No current along `Xₖ` in the thermal state if and only if `Γₖ = Dₖ/kT`**, for a direction in
which the energy changes somewhere. -/
theorem current_gibbs_iff (k : κ) (hK : Differentiable ℝ K) (hk : ∃ x, along (M.dir k) K x ≠ 0) :
    (∀ x, M.current K (weight β K) k x = 0) ↔ M.friction k = β * M.noise k := by
  simp only [current_gibbs k (hK _)]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hk
    have := (mul_eq_zero.1 (h x)).resolve_right (mul_ne_zero (weight_pos β K x).ne' hx)
    linarith
  · intro h x
    rw [h, sub_self, zero_mul]

theorem fokkerPlanck_weight (hM : M.Regular K) (hK : Differentiable ℝ K)
    (hK2 : ∀ k, Differentiable ℝ fun x => weight β K x * along (M.dir k) K x) (x : E) :
    M.fokkerPlanck K (weight β K) x = ∑ k, (M.friction k - β * M.noise k) *
      along (M.dir k) (fun x => weight β K x * along (M.dir k) K x) x := by
  rw [Dynamics.fokkerPlanck, along_weight _ (hK x), hM.stream_energy, mul_zero, neg_zero, zero_mul,
    neg_zero, zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [← along_const_mul _ (hK2 k x)]
  exact congrArg (fun f => along (M.dir k) f x) (funext fun y => current_gibbs k (hK y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weight_eq (β : ℝ) (K : E → ℝ) : weight β K = fun x => exp (-(fun y => β * K y) x) := rfl

theorem temperate_of_confined (hβ : β ≠ 0) (hK : Confined fun x => β * K x) :
    K.HasTemperateGrowth := by
  have h : K = fun x => β⁻¹ * (β * K x) := funext fun x => by field_simp
  rw [h]
  exact (Function.HasTemperateGrowth.const _).fun_mul hK.growth

omit [Fintype κ] in
theorem differentiable_weight_along (hM : M.Regular K) (hK : K.HasTemperateGrowth) (k : κ) :
    Differentiable ℝ fun x => weight β K x * along (M.dir k) K x := fun x =>
  ((differentiable_of_temperate hK x).const_mul β).neg.exp.mul
    (differentiable_of_temperate (temperate_along (hM.dir_growth k) hK) x)

/-- **The thermal state is stationary**: if `Γₖ = Dₖ/kT` for every direction, the Gibbs density solves
the Fokker-Planck equation without changing in time. -/
theorem fokkerPlanck_gibbs (hM : M.Regular K) (hK : K.HasTemperateGrowth)
    (h : ∀ k, M.friction k = β * M.noise k) (x : E) : M.fokkerPlanck K (weight β K) x = 0 := by
  rw [fokkerPlanck_weight hM (differentiable_of_temperate hK) (differentiable_weight_along hM hK)]
  exact sum_eq_zero fun k _ => by rw [h k, sub_self, zero_mul]

section Converse

variable [FiniteDimensional ℝ E]

omit [Fintype κ] in
/-- `∫ K Xₖ(p XₖK) = -∫ p (XₖK)²`. -/
theorem integral_dissipation [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hM : M.Regular K) (hβ : β ≠ 0) (hK : Confined fun x => β * K x) (k : κ) :
    Integrable (fun x => K x * along (M.dir k) (fun x => weight β K x * along (M.dir k) K x) x) μ ∧
      ∫ x, K x * along (M.dir k) (fun x => weight β K x * along (M.dir k) K x) x ∂μ =
        -∫ x, along (M.dir k) K x ^ 2 * weight β K x ∂μ := by
  have hKt := temperate_of_confined hβ hK
  have hKd := differentiable_of_temperate hKt
  have hX := hM.dir_growth k
  have hA := temperate_along hX hKt
  have hAd := differentiable_of_temperate hA
  have hAA := temperate_along hX hA
  have e : ∀ x, along (M.dir k) (fun x => weight β K x * along (M.dir k) K x) x =
      (along (M.dir k) (along (M.dir k) K) x - β * along (M.dir k) K x ^ 2) * weight β K x := by
    intro x
    rw [along_mul (differentiable_weight hKd x) (hAd x), along_weight _ (hKd x)]; ring
  have hc := fun {f : E → ℝ} (hf : f.HasTemperateGrowth) =>
    (differentiable_of_temperate hf).continuous
  have i1 : Integrable (fun x => K x * along (M.dir k)
      (fun x => weight β K x * along (M.dir k) K x) x) μ := by
    simp only [e, ← mul_assoc]
    exact hK.integrable_mul (by have := hc hKt; have := hc hA; have := hc hAA; fun_prop)
      ((polyBound_of_temperate hKt).mul ((polyBound_of_temperate hAA).sub
        ((polyBound_const β).mul ((polyBound_of_temperate hA).pow 2))))
  have i2 : Integrable (fun x => along (M.dir k) K x ^ 2 * weight β K x) μ :=
    hK.integrable_mul (by have := hc hA; fun_prop) ((polyBound_of_temperate hA).pow 2)
  refine ⟨i1, ?_⟩
  have hf : (fun x => K x * along (M.dir k) K x).HasTemperateGrowth := hKt.fun_mul hA
  have h := integral_along (μ := μ) hK hX (hf.1.of_le (by simp)) (polyBound_of_temperate hf)
    (polyBound_fderiv hf)
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [e]
  simp only [hM.dir_div, along_mul (hKd x) (hAd x), along_const_mul β (hKd x), weight]
  ring

/-- **Noise and damping must match.** If no direction has more noise than `Γₖ = Dₖ/kT` allows, the Gibbs
density is stationary only if `Γₖ = Dₖ/kT` in every direction in which the energy changes. -/
theorem fokkerPlanck_gibbs_iff (hM : M.Regular K) (hβ : β ≠ 0) (hK : Confined fun x => β * K x)
    (hs : (∀ k, β * M.noise k ≤ M.friction k) ∨ ∀ k, M.friction k ≤ β * M.noise k) :
    (∀ x, M.fokkerPlanck K (weight β K) x = 0) ↔
      ∀ k, (∃ x, along (M.dir k) K x ≠ 0) → M.friction k = β * M.noise k := by
  have hKt := temperate_of_confined hβ hK
  have hKd := differentiable_of_temperate hKt
  have e := fokkerPlanck_weight (β := β) hM hKd (differentiable_weight_along hM hKt)
  constructor
  · intro h
    borelize E
    let μ : Measure E := Measure.addHaar
    have hd := integral_dissipation (μ := μ) hM hβ hK
    set J : κ → ℝ := fun k => ∫ x, along (M.dir k) K x ^ 2 * weight β K x ∂μ with hJ
    have hJ0 : ∀ k, 0 ≤ J k := fun k =>
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (weight_pos β K x).le
    have hsum : ∑ k, (M.friction k - β * M.noise k) * J k = 0 := by
      have h1 : ∫ x, K x * M.fokkerPlanck K (weight β K) x ∂μ = 0 := by simp [h]
      simp only [e, mul_sum, mul_left_comm (K _)] at h1
      rw [integral_finsetSum _ fun k _ => (hd k).1.const_mul _] at h1
      simp only [integral_const_mul, (hd _).2, mul_neg, sum_neg_distrib, neg_eq_zero] at h1
      exact h1
    have hall : ∀ k, (M.friction k - β * M.noise k) * J k = 0 := by
      rcases hs with hs | hs
      · exact fun k => (sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (sub_nonneg.2 (hs k)) (hJ0 k)).1 hsum k (mem_univ k)
      · exact fun k => (sum_eq_zero_iff_of_nonpos fun k _ =>
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hs k)) (hJ0 k)).1 hsum k (mem_univ k)
    rintro k ⟨x₀, hx₀⟩
    refine sub_eq_zero.1 ((mul_eq_zero.1 (hall k)).resolve_right fun h0 => hx₀ ?_)
    have hA := temperate_along (hM.dir_growth k) hKt
    exact pow_eq_zero_iff two_ne_zero |>.1 (hK.eq_zero_of_integral (μ := μ)
      ((differentiable_of_temperate hA).continuous.pow 2) ((polyBound_of_temperate hA).pow 2)
      (fun x => sq_nonneg _) h0 x₀)
  · intro h x
    rw [e]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : ∃ x, along (M.dir k) K x ≠ 0
    · rw [h k hk, sub_self, zero_mul]
    · push Not at hk
      simp only [hk, mul_zero, along_const]

/-- **The ratio of friction to noise is the temperature.** If `Γₖ = β'Dₖ` with the same `β'` for all
`k`, and there is noise in some direction in which the energy changes, then the Gibbs density at `β` is
stationary if and only if `β = β'`. -/
theorem temperature_unique (hM : M.Regular K) (hβ : β ≠ 0) (hK : Confined fun x => β * K x)
    {β' : ℝ} (hΓ : ∀ k, M.friction k = β' * M.noise k) (hD : ∀ k, 0 ≤ M.noise k)
    (hne : ∃ k, 0 < M.noise k ∧ ∃ x, along (M.dir k) K x ≠ 0) :
    (∀ x, M.fokkerPlanck K (weight β K) x = 0) ↔ β = β' := by
  rw [fokkerPlanck_gibbs_iff hM hβ hK]
  · constructor
    · intro h
      obtain ⟨k, hk, hx⟩ := hne
      have h1 := h k hx
      rw [hΓ k] at h1
      exact (mul_right_cancel₀ hk.ne' h1).symm
    · rintro rfl k -
      exact hΓ k
  · rcases le_total β β' with h | h
    · exact .inl fun k => by rw [hΓ k]; exact mul_le_mul_of_nonneg_right h (hD k)
    · exact .inr fun k => by rw [hΓ k]; exact mul_le_mul_of_nonneg_right h (hD k)

end Converse

/-! ## The ratio to the thermal state -/

/-- The equation for `h = p/p_Gibbs`: `-X₀h + ∑ₖ Dₖ (Xₖ²h - (XₖU)(Xₖh))`, with `U = K/kT`. -/
noncomputable def Dynamics.relax (M : Dynamics κ E) (U h : E → ℝ) (x : E) : ℝ :=
  -along M.stream h x +
    ∑ k, M.noise k * (along (M.dir k) (along (M.dir k) h) x - along (M.dir k) U x * along (M.dir k) h x)

/-- With `Γₖ = Dₖ/kT` the Fokker-Planck equation for `p = h e^{-βK}` is `∂ₜh = relax h`. -/
theorem fokkerPlanck_mul_gibbs (hM : M.Regular K) (hK : K.HasTemperateGrowth)
    (hΓ : ∀ k, M.friction k = β * M.noise k) {h : E → ℝ} (hh : ContDiff ℝ 2 h) (x : E) :
    M.fokkerPlanck K (fun y => h y * weight β K y) x =
      M.relax (fun y => β * K y) h x * weight β K x := by
  have hKd := differentiable_of_temperate hK
  have hhd := hh.differentiable two_ne_zero
  have hwd : Differentiable ℝ (weight β K) := differentiable_weight hKd
  have h2 : ∀ k, Differentiable ℝ (along (M.dir k) h) := fun k y =>
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).clm_apply
      (differentiable_of_temperate (hM.dir_growth k) y)
  have hc : ∀ k y, M.current K (fun y => h y * weight β K y) k y =
      M.noise k * (along (M.dir k) h y * weight β K y) := fun k y => by
    rw [Dynamics.current, along_mul (hhd y) (hwd y), along_weight _ (hKd y), hΓ k]; ring
  rw [Dynamics.fokkerPlanck, along_mul (hhd x) (hwd x), along_weight _ (hKd x), hM.stream_energy,
    Dynamics.relax, add_mul, sum_mul]
  congr 1
  · ring
  · refine sum_congr rfl fun k _ => ?_
    rw [show M.current K (fun y => h y * weight β K y) k = _ from funext (hc k),
      along_const_mul (f := fun y => along (M.dir k) h y * weight β K y) _ ((h2 k x).mul (hwd x)),
      along_mul (h2 k x) (hwd x), along_weight _ (hKd x),
      along_const_mul β (hKd x)]
    ring

/-! ## Averages in the thermal state -/

section Averages

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The average of `f` in the state `e^{-U}/Z`. -/
noncomputable def mean (μ : Measure E) (U f : E → ℝ) : ℝ :=
  (∫ x, f x * exp (-U x) ∂μ) / partition μ U

variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem mean_const {U : E → ℝ} (hU : Confined U) (c : ℝ) : mean μ U (fun _ => c) = c := by
  rw [mean, integral_const_mul]
  exact mul_div_cancel_right₀ c (hU.partition_pos (μ := μ)).ne'

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mean_const_mul (U : E → ℝ) (a : ℝ) (f : E → ℝ) :
    mean μ U (fun x => a * f x) = a * mean μ U f := by
  simp only [mean, mul_assoc, integral_const_mul, mul_div_assoc]

/-- **An exact thermometer**: for every smooth field `Y` on the space of states,
`⟨YU⟩ = ⟨div Y⟩`, that is `⟨YK⟩ = kT⟨div Y⟩`. -/
theorem mean_along {U : E → ℝ} (hU : Confined U) {Y : E → E} (hY : Y.HasTemperateGrowth) :
    mean μ U (along Y U) = mean μ U (divergence Y) := by
  have h := integral_along (μ := μ) hU hY (f := fun _ => 1) contDiff_const (polyBound_const _)
    (by simpa using polyBound_zero (E := E) (F := E →L[ℝ] ℝ))
  have i1 : Integrable (fun x => along Y U x * exp (-U x)) μ :=
    hU.integrable_mul (differentiable_of_temperate (temperate_along hY hU.growth)).continuous
      (polyBound_of_temperate (temperate_along hY hU.growth))
  have hdc : Continuous (divergence Y) := by
    have b := Module.finBasis ℝ E
    have hc := (differentiable_of_temperate (temperate_fderiv hY)).continuous
    rw [show divergence Y = fun x => ∑ i, LinearMap.toContinuousLinearMap (b.coord i)
      (fderiv ℝ Y x (b i)) from funext (divergence_eq_sum b Y)]
    fun_prop
  have i2 : Integrable (fun x => divergence Y x * exp (-U x)) μ :=
    hU.integrable_mul hdc (polyBound_divergence hY)
  simp only [along_const, zero_add, one_mul, sub_mul] at h
  rw [integral_sub i2 i1, sub_eq_zero] at h
  rw [mean, mean, h]

end Averages

end PhyslibColdAtoms.ClassicalField
