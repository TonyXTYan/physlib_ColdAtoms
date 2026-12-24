/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Trace

/-!
# Integration by parts against a Gibbs weight

## Overview

The states of a classical field with finitely many modes form a finite-dimensional real vector space
`E` (two real numbers per mode). This file has the one tool that all the equilibrium statements rest
on: for a vector field `X` on `E` and the weight `e^{-U}`, with `U` the energy in units of `kT`,

  `∫ (Xf + f div X - f XU) e^{-U} = 0`.

Here `Xf` is the derivative of `f` along `X`.

## Key results

* `along`, `divergence` : `Xf` and `div X`.
* `Confined` : `U` is smooth, grows at most like a power, and is at least `a‖x‖² - b` with `a > 0`.
* `Confined.integrable` : then every function of at most polynomial growth can be integrated against
  `e^{-U}`; in particular the partition function is finite.
* `integral_along` : the identity above.
* `integral_along_mul` : for `div X = 0`, `∫ (Xf) g e^{-U} = -∫ f (Xg - g XU) e^{-U}`.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset
open scoped ContDiff

section Growth

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-! ## A. Polynomial growth -/

/-- `f` grows at most like a power of `‖x‖`. -/
def PolyBound (f : E → F) : Prop := ∃ (k : ℕ) (C : ℝ), ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k

theorem one_le_growth (x : E) (k : ℕ) : 1 ≤ (1 + ‖x‖) ^ k :=
  one_le_pow₀ (by linarith [norm_nonneg x])

/-- The constant can be taken nonnegative. -/
theorem PolyBound.exists_nonneg {f : E → F} (h : PolyBound f) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨k, C, h⟩ := h
  exact ⟨k, |C|, abs_nonneg C, fun x => (h x).trans (by gcongr; exact le_abs_self C)⟩

theorem PolyBound.of_le {f : E → F} {g : E → G} (hg : PolyBound g) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    PolyBound f := by
  obtain ⟨k, C, hg⟩ := hg
  exact ⟨k, C, fun x => (h x).trans (hg x)⟩

theorem polyBound_const (c : F) : PolyBound fun _ : E => c := ⟨0, ‖c‖, fun x => by simp⟩

theorem polyBound_zero : PolyBound (0 : E → F) := ⟨0, 0, fun x => by simp⟩

theorem PolyBound.add {f g : E → F} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x + g x := by
  obtain ⟨k, C, hC, hf⟩ := hf.exists_nonneg
  obtain ⟨l, D, hD, hg⟩ := hg.exists_nonneg
  refine ⟨k + l, C + D, fun x => (norm_add_le _ _).trans ?_⟩
  have h1 := one_le_growth x k
  have h2 := one_le_growth x l
  rw [pow_add, add_mul]
  refine add_le_add ((hf x).trans ?_) ((hg x).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h2) hC
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) hD

theorem PolyBound.neg {f : E → F} (hf : PolyBound f) : PolyBound fun x => -f x :=
  hf.of_le fun x => by rw [norm_neg]

theorem PolyBound.sub {f g : E → F} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem PolyBound.norm {f : E → F} (hf : PolyBound f) : PolyBound fun x => ‖f x‖ :=
  hf.of_le fun x => by rw [norm_norm]

/-- Products of any kind: it is enough that the norm is at most the product of the norms. -/
theorem PolyBound.of_mul_le {H : Type*} [NormedAddCommGroup H] {f : E → F} {g : E → G} {p : E → H}
    (hf : PolyBound f) (hg : PolyBound g) (h : ∀ x, ‖p x‖ ≤ ‖f x‖ * ‖g x‖) : PolyBound p := by
  obtain ⟨k, C, hC, hf⟩ := hf.exists_nonneg
  obtain ⟨l, D, hD, hg⟩ := hg.exists_nonneg
  refine ⟨k + l, C * D, fun x => (h x).trans ?_⟩
  calc ‖f x‖ * ‖g x‖ ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
        mul_le_mul (hf x) (hg x) (norm_nonneg _) (by positivity)
    _ = C * D * (1 + ‖x‖) ^ (k + l) := by rw [pow_add]; ring

theorem PolyBound.mul {f g : E → ℝ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x * g x := hf.of_mul_le hg fun _ => (norm_mul _ _).le

theorem PolyBound.sum {ι : Type*} {f : ι → E → F} (s : Finset ι) (hf : ∀ i ∈ s, PolyBound (f i)) :
    PolyBound fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyBound_const (E := E) (0 : F)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem PolyBound.pow {f : E → ℝ} (hf : PolyBound f) (n : ℕ) : PolyBound fun x => f x ^ n := by
  induction n with
  | zero => simpa using polyBound_const (E := E) (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
theorem PolyBound.smul {f : E → ℝ} {g : E → F} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x • g x := hf.of_mul_le hg fun _ => (norm_smul _ _).le

omit [NormedSpace ℝ E] in
theorem PolyBound.clm_apply {f : E → F →L[ℝ] G} {g : E → F} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun x => f x (g x) := hf.of_mul_le hg fun x => (f x).le_opNorm _

theorem polyBound_of_temperate {f : E → F} (hf : f.HasTemperateGrowth) : PolyBound f := by
  obtain ⟨k, C, h⟩ := hf.2 0
  exact ⟨k, C, fun x => by simpa using h x⟩

theorem temperate_fderiv {f : E → F} (hf : f.HasTemperateGrowth) :
    (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨hf.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩

theorem polyBound_fderiv {f : E → F} (hf : f.HasTemperateGrowth) : PolyBound (fderiv ℝ f) :=
  polyBound_of_temperate (temperate_fderiv hf)

theorem differentiable_of_temperate {f : E → F} (hf : f.HasTemperateGrowth) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

end Growth

/-! ## B. Derivatives along a vector field -/

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Xf`, the derivative of `f` along the vector field `X`. -/
noncomputable def along (X : E → E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (X x)

/-- `div X`, the trace of the derivative of `X`. -/
noncomputable def divergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)

variable {X : E → E} {f g : E → ℝ} {x : E}

theorem along_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along X (fun y => f y * g y) x = along X f x * g x + f x * along X g x := by
  rw [along, fderiv_fun_mul hf hg]
  simp only [along, add_apply, smul_apply, smul_eq_mul]
  ring

theorem along_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along X (fun y => f y + g y) x = along X f x + along X g x := by
  rw [along, fderiv_fun_add hf hg]; rfl

theorem along_sub_const (c : ℝ) : along X (fun y => f y - c) x = along X f x := by
  rw [along, fderiv_sub_const]; rfl

theorem along_const (c : ℝ) : along X (fun _ => c) x = 0 := by simp [along]

theorem along_exp_neg {U : E → ℝ} (hU : DifferentiableAt ℝ U x) :
    along X (fun y => exp (-U y)) x = -along X U x * exp (-U x) := by
  have h : HasFDerivAt (fun y => exp (-U y)) (exp (-U x) • -fderiv ℝ U x) x := hU.hasFDerivAt.neg.exp
  rw [along, h.fderiv]
  simp only [along, smul_apply, neg_apply, smul_eq_mul]
  ring

theorem along_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    along X (fun y => c * f y) x = c * along X f x := by
  rw [along, fderiv_const_mul hf]; rfl

theorem divergence_const (v : E) : divergence (fun _ => v) x = 0 := by simp [divergence]

/-- A linear field has the trace of its matrix as divergence. -/
theorem divergence_clm (L : E →L[ℝ] E) : divergence (fun y => L y) x =
    LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) := by
  rw [divergence, L.hasFDerivAt.fderiv]

theorem polyBound_along (hX : PolyBound X) (hf : PolyBound (fderiv ℝ f)) : PolyBound (along X f) :=
  hf.clm_apply hX

theorem temperate_along (hX : X.HasTemperateGrowth) (hf : f.HasTemperateGrowth) :
    (along X f).HasTemperateGrowth := by
  have h := (ContinuousLinearMap.bilinear_hasTemperateGrowth (𝕜 := ℝ)
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) (temperate_fderiv hf) hX)
  exact h

/-- The trace in coordinates. -/
theorem divergence_eq_sum {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ E) (X : E → E) (x : E) :
    divergence X x = ∑ i, b.coord i (fderiv ℝ X x (b i)) := by
  classical
  rw [divergence, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

theorem divergence_add {Y : E → E} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => X y + Y y) x = divergence X x + divergence Y x := by
  rw [divergence, fderiv_fun_add hX hY]; simp [divergence]

variable [FiniteDimensional ℝ E]

/-- `div(fX) = f div X + Xf`. -/
theorem divergence_smul (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
    divergence (fun y => f y • X y) x = f x * divergence X x + along X f x := by
  have b := Module.finBasis ℝ E
  have h : HasFDerivAt (fun y => f y • X y) (f x • fderiv ℝ X x + (fderiv ℝ f x).smulRight (X x)) x :=
    hf.hasFDerivAt.smul hX.hasFDerivAt
  rw [divergence_eq_sum b, divergence_eq_sum b, h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul, sum_add_distrib, mul_sum]
  congr 1
  conv_rhs => rw [along, ← b.sum_repr (X x), map_sum]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem polyBound_divergence (hX : X.HasTemperateGrowth) : PolyBound (divergence X) := by
  have b := Module.finBasis ℝ E
  rw [show divergence X = fun x => ∑ i, b.coord i (fderiv ℝ X x (b i)) from
    funext (divergence_eq_sum b X)]
  refine PolyBound.sum _ fun i _ => ?_
  exact (polyBound_const (LinearMap.toContinuousLinearMap (b.coord i))).clm_apply
    ((polyBound_fderiv hX).clm_apply (polyBound_const (b i)))

end Fields

/-! ## C. Energies that confine -/

section Confined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The energy in units of `kT` is smooth, grows at most like a power together with its derivatives,
and is at least `a‖x‖² - b` with `a > 0`. -/
structure Confined (U : E → ℝ) : Prop where
  growth : U.HasTemperateGrowth
  coercive : ∃ a > 0, ∃ b, ∀ x, a * ‖x‖ ^ 2 - b ≤ U x

variable {U : E → ℝ}

theorem Confined.differentiable (hU : Confined U) : Differentiable ℝ U :=
  differentiable_of_temperate hU.growth

/-- `e^{-U}` falls off faster than any power. -/
theorem Confined.exp_le (hU : Confined U) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, exp (-U x) ≤ C * ((1 + ‖x‖) ^ n)⁻¹ := by
  obtain ⟨a, ha, b, h⟩ := hU.coercive
  refine ⟨exp (a + b) * (2 ^ n * (n.factorial / a ^ n)), by positivity, fun x => ?_⟩
  have hr := norm_nonneg x
  have h1 : (1 + ‖x‖) ^ n ≤ 2 ^ n * (n.factorial / a ^ n) * exp (a * (1 + ‖x‖ ^ 2)) := by
    have h2 : (1 + ‖x‖) ^ n ≤ (2 * (1 + ‖x‖ ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]) n
    have h3 := pow_div_factorial_le_exp (a * (1 + ‖x‖ ^ 2)) (by positivity) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h3
    calc (1 + ‖x‖) ^ n ≤ 2 ^ n * (1 + ‖x‖ ^ 2) ^ n := by rwa [mul_pow] at h2
      _ = 2 ^ n * ((a ^ n * (1 + ‖x‖ ^ 2) ^ n) / a ^ n) := by field_simp
      _ ≤ 2 ^ n * ((exp (a * (1 + ‖x‖ ^ 2)) * n.factorial) / a ^ n) := by gcongr
      _ = _ := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc exp (-U x) * (1 + ‖x‖) ^ n
      ≤ exp (b - a * ‖x‖ ^ 2) * (2 ^ n * (n.factorial / a ^ n) * exp (a * (1 + ‖x‖ ^ 2))) :=
        mul_le_mul (exp_le_exp.2 (by linarith [h x])) h1 (by positivity) (exp_pos _).le
    _ = (exp (b - a * ‖x‖ ^ 2) * exp (a * (1 + ‖x‖ ^ 2))) * (2 ^ n * (n.factorial / a ^ n)) := by ring
    _ = _ := by rw [← exp_add]; ring_nf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Every average exists**: functions of at most polynomial growth can be integrated against the
Gibbs weight. -/
theorem Confined.integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : Confined U) {f : E → F} (hc : Continuous f) (hf : PolyBound f) :
    Integrable (fun x => exp (-U x) • f x) μ := by
  obtain ⟨k, C, hC, hf⟩ := hf.exists_nonneg
  obtain ⟨D, hD, h⟩ := hU.exp_le (k + (Module.finrank ℝ E + 1))
  have hi : Integrable (fun x : E => D * C * (1 + ‖x‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))) μ :=
    (integrable_one_add_norm (by push_cast; linarith)).const_mul _
  have hUc := hU.differentiable.continuous
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hr := norm_nonneg x
  rw [norm_smul, norm_of_nonneg (exp_pos _).le, rpow_neg (by positivity), rpow_natCast]
  calc exp (-U x) * ‖f x‖
      ≤ D * ((1 + ‖x‖) ^ (k + (Module.finrank ℝ E + 1)))⁻¹ * (C * (1 + ‖x‖) ^ k) :=
        mul_le_mul (h x) (hf x) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem Confined.integrable_mul (hU : Confined U) {f : E → ℝ} (hc : Continuous f)
    (hf : PolyBound f) : Integrable (fun x => f x * exp (-U x)) μ := by
  simpa only [smul_eq_mul, mul_comm] using hU.integrable (μ := μ) hc hf

theorem Confined.integrable_exp (hU : Confined U) : Integrable (fun x => exp (-U x)) μ := by
  simpa using hU.integrable_mul (μ := μ) continuous_const (polyBound_const (1 : ℝ))

variable (μ) in
/-- The partition function `Z = ∫ e^{-U}`. -/
noncomputable def partition (U : E → ℝ) : ℝ := ∫ x, exp (-U x) ∂μ

theorem Confined.partition_pos (hU : Confined U) : 0 < partition μ U :=
  integral_exp_pos hU.integrable_exp

/-- A continuous function that is nowhere negative and has average zero is zero. -/
theorem Confined.eq_zero_of_integral (hU : Confined U) {f : E → ℝ} (hc : Continuous f)
    (hf : PolyBound f) (h0 : ∀ x, 0 ≤ f x) (h : ∫ x, f x * exp (-U x) ∂μ = 0) (x : E) : f x = 0 := by
  have hUc := hU.differentiable.continuous
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (h0 x) (exp_pos _).le)
    (hU.integrable_mul (μ := μ) hc hf)).1 h
  have h2 := congrFun ((Continuous.ae_eq_iff_eq μ (hc.mul hUc.neg.rexp) continuous_const).1 h1) x
  exact (mul_eq_zero.1 h2).resolve_right (exp_pos _).ne'

/-! ## D. Integration by parts -/

/-- A field that is integrable together with its derivative has no net divergence. -/
theorem integral_divergence {V : E → E} (hV : Differentiable ℝ V) (h1 : Integrable V μ)
    (h2 : Integrable (fderiv ℝ V) μ) : ∫ x, divergence V x ∂μ = 0 := by
  have b := Module.finBasis ℝ E
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hd : ∀ i x, fderiv ℝ (fun y => c i (V y)) x (b i) = b.coord i (fderiv ℝ V x (b i)) :=
    fun i x => by
      have h : HasFDerivAt (fun y => c i (V y)) ((c i).comp (fderiv ℝ V x)) x :=
        (c i).hasFDerivAt.comp x (hV x).hasFDerivAt
      rw [h.fderiv]; rfl
  have i1 : ∀ i, Integrable (fun x => fderiv ℝ (fun y => c i (V y)) x (b i)) μ := fun i => by
    simp only [hd]
    exact (c i).integrable_comp (h2.apply_continuousLinearMap (b i))
  have i2 : ∀ i, Integrable (fun x => c i (V x)) μ := fun i => (c i).integrable_comp h1
  have key : ∀ i, ∫ x, fderiv ℝ (fun y => c i (V y)) x (b i) ∂μ = 0 := fun i => by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℝ))
      (g := fun y => c i (V y)) (v := b i) (by simp) (by simpa using i1 i) (by simpa using i2 i)
      (fun x _ => differentiableAt_const _)
      (fun x _ => (c i).differentiableAt.comp x (hV x))
    simpa using h
  simp only [divergence_eq_sum b, ← hd]
  rw [integral_finsetSum _ fun i _ => i1 i]
  exact sum_eq_zero fun i _ => key i

variable {X : E → E} {f g : E → ℝ}

/-- **Integration by parts against the Gibbs weight**: `∫ (Xf + f div X - f XU) e^{-U} = 0`. -/
theorem integral_along (hU : Confined U) (hX : X.HasTemperateGrowth) (hf : ContDiff ℝ 1 f)
    (hf0 : PolyBound f) (hf1 : PolyBound (fderiv ℝ f)) :
    ∫ x, (along X f x + f x * divergence X x - f x * along X U x) * exp (-U x) ∂μ = 0 := by
  have hfd := hf.differentiable one_ne_zero
  have hXd := differentiable_of_temperate hX
  have hUd := hU.differentiable
  have hfc := hf.continuous
  have hXc := hXd.continuous
  have hdf := hf.continuous_fderiv one_ne_zero
  have hdX : Continuous (fderiv ℝ X) := (differentiable_of_temperate (temperate_fderiv hX)).continuous
  have hdU : Continuous (fderiv ℝ U) :=
    (differentiable_of_temperate (temperate_fderiv hU.growth)).continuous
  let V : E → E := fun x => exp (-U x) • (f x • X x)
  have hV : Differentiable ℝ V := fun x =>
    ((hUd x).neg.exp).smul ((hfd x).smul (hXd x))
  have hV' : ∀ x, fderiv ℝ V x = exp (-U x) •
      (f x • fderiv ℝ X x + (fderiv ℝ f x).smulRight (X x) -
        (fderiv ℝ U x).smulRight (f x • X x)) := fun x => by
    have h : HasFDerivAt V (exp (-U x) • (f x • fderiv ℝ X x + (fderiv ℝ f x).smulRight (X x)) +
        (exp (-U x) • -fderiv ℝ U x).smulRight (f x • X x)) x :=
      ((hUd x).hasFDerivAt.neg.exp).smul ((hfd x).hasFDerivAt.smul (hXd x).hasFDerivAt)
    rw [h.fderiv]
    ext v
    simp only [add_apply, smul_apply,
      sub_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, smul_sub, smul_add, smul_eq_mul]
    module
  have b0 : PolyBound fun x => f x • X x := hf0.smul (polyBound_of_temperate hX)
  have i1 : Integrable V μ := hU.integrable (by fun_prop) b0
  have i2 : Integrable (fderiv ℝ V) μ := by
    rw [show fderiv ℝ V = _ from funext hV']
    refine hU.integrable ?_ ?_
    · refine ((hfc.smul hdX).add ?_).sub ?_
      · exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp (hdf.prodMk hXc))
      · exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp (hdU.prodMk (hfc.smul hXc)))
    · refine ((hf0.smul (polyBound_fderiv hX)).add ?_).sub ?_
      · exact hf1.of_mul_le (polyBound_of_temperate hX) fun x =>
          (ContinuousLinearMap.norm_smulRight_apply _ _).le
      · exact (polyBound_fderiv hU.growth).of_mul_le b0 fun x =>
          (ContinuousLinearMap.norm_smulRight_apply _ _).le
  rw [← integral_divergence hV i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : V = fun y => (exp (-U y) * f y) • X y := funext fun y => smul_smul _ _ _
  have d1 : DifferentiableAt ℝ (fun y => exp (-U y)) x := (hUd x).neg.exp
  simp only [e]
  rw [divergence_smul (f := fun y => exp (-U y) * f y) (d1.mul (hfd x)) (hXd x),
    along_mul d1 (hfd x), along_exp_neg (hUd x)]
  ring

/-- `∫ (Xf) g e^{-U} = -∫ f (Xg - g XU) e^{-U}` for a field without divergence. -/
theorem integral_along_mul (hU : Confined U) (hX : X.HasTemperateGrowth)
    (hdiv : ∀ x, divergence X x = 0) (hf : ContDiff ℝ 1 f) (hf0 : PolyBound f)
    (hf1 : PolyBound (fderiv ℝ f)) (hg : ContDiff ℝ 1 g) (hg0 : PolyBound g)
    (hg1 : PolyBound (fderiv ℝ g)) :
    ∫ x, along X f x * g x * exp (-U x) ∂μ =
      -∫ x, f x * (along X g x - g x * along X U x) * exp (-U x) ∂μ := by
  have hfd := hf.differentiable one_ne_zero
  have hgd := hg.differentiable one_ne_zero
  have hXc := (differentiable_of_temperate hX).continuous
  have hdf := hf.continuous_fderiv one_ne_zero
  have hdg := hg.continuous_fderiv one_ne_zero
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdU : Continuous (fderiv ℝ U) :=
    (differentiable_of_temperate (temperate_fderiv hU.growth)).continuous
  have bX := polyBound_of_temperate hX
  have hfg1 : PolyBound (fderiv ℝ fun x => f x * g x) := by
    rw [show (fderiv ℝ fun x => f x * g x) = fun x => f x • fderiv ℝ g x + g x • fderiv ℝ f x from
      funext fun x => fderiv_fun_mul (hfd x) (hgd x)]
    exact (hf0.smul hg1).add (hg0.smul hf1)
  have h := integral_along (μ := μ) hU hX (hf.mul hg) (hf0.mul hg0) hfg1
  have i1 : Integrable (fun x => along X f x * g x * exp (-U x)) μ :=
    hU.integrable_mul ((hdf.clm_apply hXc).mul hgc) ((hf1.clm_apply bX).mul hg0)
  have i2 : Integrable (fun x => f x * (along X g x - g x * along X U x) * exp (-U x)) μ :=
    hU.integrable_mul (hfc.mul ((hdg.clm_apply hXc).sub (hgc.mul (hdU.clm_apply hXc))))
      (hf0.mul ((hg1.clm_apply bX).sub (hg0.mul ((polyBound_fderiv hU.growth).clm_apply bX))))
  rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hdiv, along_mul (hfd x) (hgd x)]
  ring

end Confined

end PhyslibColdAtoms.ClassicalField
