/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PhyslibColdAtoms.ClassicalField.Gap
import PhyslibColdAtoms.ClassicalField.ModeSpace

/-!
# The projected Gross-Pitaevskii field and its thermal state

## Overview

A Bose gas at finite temperature is often described by a classical field `ψ = ∑ᵢ cᵢφᵢ` with finitely many
modes `φᵢ`, those with many atoms each. Its energy, counted from the chemical potential `μ`, is

  `K(c) = ∑ᵢ (εᵢ - μ)|cᵢ|² + (g/2) ∫ |ψ|⁴`.

Without damping `iħ dcᵢ/dt = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`, the projected Gross-Pitaevskii equation. With
damping and noise it is the simple growth form of the stochastic projected equation.

## Key results

* `integral_norm_sq_field` : `∫ |ψ|² = ∑ᵢ |cᵢ|²`.
* `conjGrad_energy` : `∂K/∂cᵢ*` is the right-hand side of the projected equation.
* `energy_conserved`, `number_conserved` : `K` and the number of atoms do not change.
* `confined` : `K/kT ≥ a|c|² - b` for `g > 0` and **any** `μ`, or for `g = 0` and `μ` below every level. So
  the partition function is finite and all averages exist, condensate or not.
* `virial` : `⟨∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴⟩ = M kT` for `M` modes. The thermal energy depends on the
  number of modes that are kept.
* `mean_normSq_ideal` : without interactions `⟨|cᵢ|²⟩ = kT/(εᵢ - μ)`.
* `mean_normSq_sq_ideal` : and `⟨|cᵢ|⁴⟩ = 2⟨|cᵢ|²⟩²`, the fluctuations of thermal light.
* `thermal_gap` : with damping and noise in every mode there is a rate `λ > 0` at which every solution
  approaches the thermal state, `average_approaches`.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter
open Complex (I)
open scoped ContDiff ComplexConjugate ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [Fintype ι]

/-- Finitely many orthonormal modes with finite `∫ |φᵢ|⁴`, their levels `εᵢ`, the chemical potential and
the coupling `g`. -/
structure Modes (ν : Measure Ω) (ι : Type*) [DecidableEq ι] where
  /-- The mode functions. -/
  φ : ι → Ω → ℂ
  memLp_two : ∀ i, MemLp (φ i) 2 ν
  memLp_four : ∀ i, MemLp (φ i) 4 ν
  orthonormal : ∀ i j, ∫ x, conj (φ i x) * φ j x ∂ν = if i = j then 1 else 0
  /-- The levels. -/
  ε : ι → ℝ
  /-- The chemical potential. -/
  μ : ℝ
  /-- The coupling. -/
  g : ℝ

variable [DecidableEq ι] (F : Modes ν ι) {c v : ι → ℂ}

namespace Modes

/-! ## A. The field -/

/-- `ψ = ∑ᵢ cᵢφᵢ`. -/
noncomputable def field (c : ι → ℂ) (x : Ω) : ℂ := ∑ i, c i * F.φ i x

theorem memLp_field {p : ℝ≥0∞} (h : ∀ i, MemLp (F.φ i) p ν) (c : ι → ℂ) : MemLp (F.field c) p ν := by
  unfold field
  exact memLp_finsetSum _ fun i _ => (h i).const_mul (c i)

theorem field_add_smul (c v : ι → ℂ) (s : ℝ) (x : Ω) :
    F.field (c + s • v) x = F.field c x + s • F.field v x := by
  simp only [field, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

theorem field_smul (z : ℂ) (c : ι → ℂ) (x : Ω) : F.field (fun i => z * c i) x = z * F.field c x := by
  simp only [field, mul_sum, mul_assoc]

/-- **The number of atoms is the sum of the occupations**: `∫ |ψ|² = ∑ᵢ |cᵢ|²`. -/
theorem integral_norm_sq_field (c : ι → ℂ) : ∫ x, ‖F.field c x‖ ^ 2 ∂ν = number c := by
  have i1 : ∀ i j, Integrable (fun x => conj (F.φ i x) * F.φ j x) ν := fun i j =>
    ((F.memLp_two i).star).integrable_mul (F.memLp_two j)
  have e : ∀ x, ((‖F.field c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (c i) * c j * (conj (F.φ i x) * F.φ j x) := fun x => by
    push_cast
    rw [← Complex.conj_mul', field, map_sum, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [map_mul]; ring
  have h : ((∫ x, ‖F.field c x‖ ^ 2 ∂ν : ℝ) : ℂ) = (number c : ℝ) := by
    rw [← integral_complex_ofReal]
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i1 i j).const_mul _]
    rw [number, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i1 i j).const_mul _, sum_eq_single i]
    · rw [integral_const_mul, F.orthonormal, ite_eq_left rfl, mul_one, Complex.conj_mul']
      push_cast; rfl
    · intro j _ hj
      rw [integral_const_mul, F.orthonormal, ite_eq_right hj.symm, mul_zero]
    · simp
  exact_mod_cast h

/-! ## B. The interaction -/

/-- `∫ |ψ|⁴`. -/
noncomputable def quartic (c : ι → ℂ) : ℝ := ∫ x, ‖F.field c x‖ ^ 4 ∂ν

theorem quartic_nonneg (c : ι → ℂ) : 0 ≤ F.quartic c := integral_nonneg fun x => by positivity

theorem integrable_pow_four {f : Ω → ℂ} (hf : MemLp f 4 ν) : Integrable (fun x => ‖f x‖ ^ 4) ν := by
  simpa using hf.integrable_norm_pow (p := 4) (by norm_num)

/-- Products of four functions with finite `∫ |f|⁴` can be integrated. -/
theorem integrable_four {f₁ f₂ f₃ f₄ : Ω → ℂ} (h₁ : MemLp f₁ 4 ν) (h₂ : MemLp f₂ 4 ν)
    (h₃ : MemLp f₃ 4 ν) (h₄ : MemLp f₄ 4 ν) : Integrable (fun x => f₁ x * f₂ x * f₃ x * f₄ x) ν := by
  have hi := (((integrable_pow_four h₁).add (integrable_pow_four h₂)).add
    (integrable_pow_four h₃)).add (integrable_pow_four h₄)
  refine hi.mono' (((h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable).mul
    h₃.aestronglyMeasurable).mul h₄.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Pi.add_apply]
  have k1 := two_mul_le_add_sq (‖f₁ x‖ * ‖f₂ x‖) (‖f₃ x‖ * ‖f₄ x‖)
  have k2 := two_mul_le_add_sq (‖f₁ x‖ ^ 2) (‖f₂ x‖ ^ 2)
  have k3 := two_mul_le_add_sq (‖f₃ x‖ ^ 2) (‖f₄ x‖ ^ 2)
  nlinarith [sq_nonneg (‖f₁ x‖ ^ 2), sq_nonneg (‖f₂ x‖ ^ 2), sq_nonneg (‖f₃ x‖ ^ 2),
    sq_nonneg (‖f₄ x‖ ^ 2)]

omit [DecidableEq ι] in
theorem four_sums (a b c d : ι → ℂ) :
    (∑ i, a i) * ((∑ i, b i) * ((∑ i, c i) * ∑ i, d i)) =
      ∑ i, ∑ j, ∑ k, ∑ l, a i * (b j * (c k * d l)) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum, mul_sum]

/-- `∫ |ψ|⁴` is a polynomial in the amplitudes. -/
theorem quartic_eq_sum (c : ι → ℂ) : F.quartic c = (∑ i, ∑ j, ∑ k, ∑ l,
    conj (c i) * conj (c j) * c k * c l *
      ∫ x, conj (F.φ i x) * conj (F.φ j x) * F.φ k x * F.φ l x ∂ν).re := by
  have i1 : ∀ i j k l, Integrable
      (fun x => conj (F.φ i x) * conj (F.φ j x) * F.φ k x * F.φ l x) ν := fun i j k l =>
    integrable_four (F.memLp_four i).star (F.memLp_four j).star (F.memLp_four k) (F.memLp_four l)
  have e : ∀ x, ((‖F.field c x‖ ^ 4 : ℝ) : ℂ) = ∑ i, ∑ j, ∑ k, ∑ l,
      conj (c i) * conj (c j) * c k * c l *
        (conj (F.φ i x) * conj (F.φ j x) * F.φ k x * F.φ l x) := fun x => by
    have h1 : ((‖F.field c x‖ ^ 4 : ℝ) : ℂ) =
        conj (F.field c x) * (conj (F.field c x) * (F.field c x * F.field c x)) := by
      have h2 := Complex.conj_mul' (F.field c x)
      push_cast
      linear_combination (-(conj (F.field c x) * F.field c x) - (‖F.field c x‖ : ℂ) ^ 2) * h2
    rw [h1]
    simp only [field, map_sum, map_mul]
    rw [four_sums]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  have h : ((F.quartic c : ℝ) : ℂ) = ∑ i, ∑ j, ∑ k, ∑ l, conj (c i) * conj (c j) * c k * c l *
      ∫ x, conj (F.φ i x) * conj (F.φ j x) * F.φ k x * F.φ l x ∂ν := by
    rw [quartic, ← integral_complex_ofReal]
    simp only [e]
    have a4 := fun i j k l => (i1 i j k l).const_mul (conj (c i) * conj (c j) * c k * c l)
    have a3 := fun i j k => integrable_finsetSum univ fun l _ => a4 i j k l
    have a2 := fun i j => integrable_finsetSum univ fun k _ => a3 i j k
    have a1 := fun i => integrable_finsetSum univ fun j _ => a2 i j
    rw [integral_finsetSum _ fun i _ => a1 i]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => a2 i j]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => a3 i j k]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => a4 i j k l]
    exact sum_congr rfl fun l _ => integral_const_mul _ _
  rw [← h, Complex.ofReal_re]

omit [DecidableEq ι] in
theorem temperate_conj_coord (i : ι) : (fun c : ι → ℂ => conj (c i)).HasTemperateGrowth :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasTemperateGrowth.comp (temperate_coord i)

theorem temperate_quartic : F.quartic.HasTemperateGrowth := by
  rw [show F.quartic = _ from funext F.quartic_eq_sum]
  refine Complex.hasTemperateGrowth_re.comp ?_
  exact .sum fun i _ => .sum fun j _ => .sum fun k _ => .sum fun l _ =>
    (((((temperate_conj_coord i).fun_mul (temperate_conj_coord j)).fun_mul (temperate_coord k)).fun_mul
      (temperate_coord l)).fun_mul (.const _))

/-- `(φᵢ, |ψ|²ψ) = ∫ φᵢ* |ψ|²ψ`, the interaction term of the projected equation. -/
noncomputable def cubic (c : ι → ℂ) (i : ι) : ℂ :=
  ∫ x, conj (F.φ i x) * ((‖F.field c x‖ ^ 2 : ℝ) * F.field c x) ∂ν

theorem integrable_cubic (c : ι → ℂ) {f : Ω → ℂ} (hf : MemLp f 4 ν) :
    Integrable (fun x => conj (f x) * ((‖F.field c x‖ ^ 2 : ℝ) * F.field c x)) ν := by
  have h := F.memLp_field F.memLp_four c
  refine (integrable_four hf.star h.star h h).congr (Eventually.of_forall fun x => ?_)
  have h2 := Complex.conj_mul' (F.field c x)
  simp only [Pi.star_apply, RCLike.star_def]
  push_cast
  linear_combination (conj (f x) * F.field c x) * h2

theorem sum_conj_cubic (c v : ι → ℂ) : ∑ i, conj (v i) * F.cubic c i =
    ∫ x, conj (F.field v x) * ((‖F.field c x‖ ^ 2 : ℝ) * F.field c x) ∂ν := by
  simp only [cubic, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (F.integrable_cubic c (F.memLp_four i)).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [field, map_sum, map_mul, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- `d/dc ∫ |ψ|⁴` along `v` is `4 Re ∑ᵢ vᵢ* ∫ φᵢ* |ψ|²ψ`. -/
theorem fderiv_quartic (c v : ι → ℂ) :
    fderiv ℝ F.quartic c v = 4 * (∑ i, conj (v i) * F.cubic c i).re := by
  have hc := F.memLp_field F.memLp_four c
  have hv := F.memLp_field F.memLp_four v
  have hl : HasDerivAt (fun s : ℝ => c + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
  have h1 : HasDerivAt (fun s : ℝ => F.quartic (c + s • v)) (fderiv ℝ F.quartic c v) 0 := by
    have h2 : HasFDerivAt F.quartic (fderiv ℝ F.quartic c) (c + (0 : ℝ) • v) := by
      simpa using (differentiable_of_temperate F.temperate_quartic c).hasFDerivAt
    exact h2.comp_hasDerivAt 0 hl
  refine h1.unique ?_
  -- the coefficients of the polynomial in `s`
  set a := F.field c
  set b := F.field v
  let r : Ω → ℝ := fun x => (conj (b x) * a x).re
  have e : ∀ s x, ‖F.field (c + s • v) x‖ ^ 4 = ‖a x‖ ^ 4 + s * (4 * (‖a x‖ ^ 2 * r x)) +
      s ^ 2 * (4 * r x ^ 2 + 2 * (‖a x‖ ^ 2 * ‖b x‖ ^ 2)) + s ^ 3 * (4 * (r x * ‖b x‖ ^ 2)) +
        s ^ 4 * ‖b x‖ ^ 4 := fun s x => by
    have h2 : ‖F.field (c + s • v) x‖ ^ 2 = ‖a x‖ ^ 2 + 2 * s * r x + s ^ 2 * ‖b x‖ ^ 2 := by
      rw [F.field_add_smul]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, r, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [show ‖F.field (c + s • v) x‖ ^ 4 = (‖F.field (c + s • v) x‖ ^ 2) ^ 2 by ring, h2]
    ring
  have mr : AEStronglyMeasurable r ν :=
    Complex.continuous_re.comp_aestronglyMeasurable 
      (hv.star.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  have hr : ∀ x, |r x| ≤ ‖a x‖ * ‖b x‖ := fun x => by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, RCLike.norm_conj, mul_comm]
  have ia := integrable_pow_four hc
  have ib := integrable_pow_four hv
  have dom : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f ν →
      (∀ x, |f x| ≤ 10 * (‖a x‖ ^ 4 + ‖b x‖ ^ 4)) → Integrable f ν := fun hm hb =>
    ((ia.add ib).const_mul 10).mono' hm (Eventually.of_forall hb)
  have p1 : ∀ x, ‖a x‖ ^ 3 * ‖b x‖ ≤ ‖a x‖ ^ 4 + ‖b x‖ ^ 4 := fun x => by
    nlinarith [sq_nonneg (‖a x‖ ^ 2 - ‖a x‖ * ‖b x‖), sq_nonneg (‖a x‖ ^ 2 - ‖b x‖ ^ 2),
      sq_nonneg (‖a x‖ ^ 2), sq_nonneg (‖b x‖ ^ 2)]
  have p2 : ∀ x, ‖a x‖ ^ 2 * ‖b x‖ ^ 2 ≤ ‖a x‖ ^ 4 + ‖b x‖ ^ 4 := fun x => by
    nlinarith [sq_nonneg (‖a x‖ ^ 2 - ‖b x‖ ^ 2), sq_nonneg (‖a x‖ ^ 2), sq_nonneg (‖b x‖ ^ 2)]
  have p3 : ∀ x, ‖a x‖ * ‖b x‖ ^ 3 ≤ ‖a x‖ ^ 4 + ‖b x‖ ^ 4 := fun x => by
    nlinarith [sq_nonneg (‖b x‖ ^ 2 - ‖a x‖ * ‖b x‖), sq_nonneg (‖a x‖ ^ 2 - ‖b x‖ ^ 2),
      sq_nonneg (‖a x‖ ^ 2), sq_nonneg (‖b x‖ ^ 2)]
  have na := hc.aestronglyMeasurable.norm
  have nb := hv.aestronglyMeasurable.norm
  have i1 : Integrable (fun x => 4 * (‖a x‖ ^ 2 * r x)) ν :=
    dom (((na.pow 2).mul mr).const_mul 4) fun x => by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left (hr x) (sq_nonneg ‖a x‖), p1 x, sq_nonneg (‖a x‖ ^ 2),
        sq_nonneg (‖b x‖ ^ 2)]
  have i2 : Integrable (fun x => 4 * r x ^ 2 + 2 * (‖a x‖ ^ 2 * ‖b x‖ ^ 2)) ν :=
    dom (((mr.pow 2).const_mul 4).add (((na.pow 2).mul (nb.pow 2)).const_mul 2)) fun x => by
      have h3 : r x ^ 2 ≤ (‖a x‖ * ‖b x‖) ^ 2 := sq_le_sq' (abs_le.1 (hr x)).1 (abs_le.1 (hr x)).2
      rw [abs_of_nonneg (by positivity)]
      rw [mul_pow] at h3
      nlinarith [p2 x, sq_nonneg (‖a x‖ ^ 2), sq_nonneg (‖b x‖ ^ 2)]
  have i3 : Integrable (fun x => 4 * (r x * ‖b x‖ ^ 2)) ν :=
    dom ((mr.mul (nb.pow 2)).const_mul 4) fun x => by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖b x‖)]
      nlinarith [mul_le_mul_of_nonneg_right (hr x) (sq_nonneg ‖b x‖), p3 x, sq_nonneg (‖a x‖ ^ 2),
        sq_nonneg (‖b x‖ ^ 2)]
  have hq : ∀ s : ℝ, F.quartic (c + s • v) = (∫ x, ‖a x‖ ^ 4 ∂ν) +
      s * (∫ x, 4 * (‖a x‖ ^ 2 * r x) ∂ν) +
      s ^ 2 * (∫ x, 4 * r x ^ 2 + 2 * (‖a x‖ ^ 2 * ‖b x‖ ^ 2) ∂ν) +
      s ^ 3 * (∫ x, 4 * (r x * ‖b x‖ ^ 2) ∂ν) + s ^ 4 * ∫ x, ‖b x‖ ^ 4 ∂ν := fun s => by
    have j1 : Integrable (fun x => ‖a x‖ ^ 4 + s * (4 * (‖a x‖ ^ 2 * r x))) ν :=
      ia.add (i1.const_mul s)
    have j2 : Integrable (fun x => ‖a x‖ ^ 4 + s * (4 * (‖a x‖ ^ 2 * r x)) +
        s ^ 2 * (4 * r x ^ 2 + 2 * (‖a x‖ ^ 2 * ‖b x‖ ^ 2))) ν := j1.add (i2.const_mul _)
    have j3 : Integrable (fun x => ‖a x‖ ^ 4 + s * (4 * (‖a x‖ ^ 2 * r x)) +
        s ^ 2 * (4 * r x ^ 2 + 2 * (‖a x‖ ^ 2 * ‖b x‖ ^ 2)) + s ^ 3 * (4 * (r x * ‖b x‖ ^ 2))) ν :=
      j2.add (i3.const_mul _)
    simp only [quartic, e]
    rw [integral_add j3 (ib.const_mul _), integral_add j2 (i3.const_mul _),
      integral_add j1 (i2.const_mul _), integral_add ia (i1.const_mul s)]
    simp only [integral_const_mul]
  have hs := hasDerivAt_id' (0 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ => F.quartic (c + s • v)) (∫ x, 4 * (‖a x‖ ^ 2 * r x) ∂ν) 0 := by
    simp only [hq]
    refine ((((hs.mul_const _).const_add _).add ((hs.fun_pow 2).mul_const _)).add
      ((hs.fun_pow 3).mul_const _)).add ((hs.fun_pow 4).mul_const _) |>.congr_deriv ?_
    simp
  refine h3.congr_deriv ?_
  rw [integral_const_mul, F.sum_conj_cubic]
  congr 1
  have h4 := integral_re (𝕜 := ℂ) (F.integrable_cubic c hv)
  simp only [RCLike.re_to_complex] at h4
  rw [← h4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [r, a, b]
  rw [mul_left_comm, Complex.re_ofReal_mul]

/-- Rescaling the field. -/
theorem quartic_smul (s : ℝ) (c : ι → ℂ) : F.quartic (s • c) = s ^ 4 * F.quartic c := by
  have e : ∀ x, F.field (s • c) x = s * F.field c x := fun x => by
    rw [← F.field_smul]; rfl
  simp only [quartic, e, norm_mul, mul_pow, Complex.norm_real, integral_const_mul, Real.norm_eq_abs]
  rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]
  ring

theorem quartic_phase (θ : ℝ) (c : ι → ℂ) :
    F.quartic (fun i => Complex.exp (θ * I) * c i) = F.quartic c := by
  simp only [quartic, F.field_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The interaction controls the amplitudes: `∫ |ψ|⁴ ≥ q ‖c‖⁴` with `q > 0`. -/
theorem exists_quartic_ge : ∃ q > 0, ∀ c : ι → ℂ, q * ‖c‖ ^ 4 ≤ F.quartic c := by
  have hcont : Continuous F.quartic := (differentiable_of_temperate F.temperate_quartic).continuous
  have hpos : ∀ c : ι → ℂ, c ≠ 0 → 0 < F.quartic c := fun c hc => by
    refine lt_of_le_of_ne (F.quartic_nonneg c) fun h0 => hc ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity)
      (integrable_pow_four (F.memLp_field F.memLp_four c))).1 h0.symm
    have h2 : ∫ x, ‖F.field c x‖ ^ 2 ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with x hx
      have : ‖F.field c x‖ = 0 := by simpa using hx
      simp [this]
    rw [F.integral_norm_sq_field, number, sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h2
    funext i
    simpa using h2 i (mem_univ i)
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun c => by
      rw [Subsingleton.elim c 0, norm_zero]; simpa using F.quartic_nonneg 0⟩
  · obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : ι → ℂ) 1).exists_isMinOn
      ⟨fun _ => 1, by simp⟩ hcont.continuousOn
    have hn : c₀ ≠ 0 := by rintro rfl; simp at hc₀
    refine ⟨F.quartic c₀, hpos c₀ hn, fun c => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using F.quartic_nonneg 0
    · have h0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      have h1 : F.quartic c₀ ≤ F.quartic (‖c‖⁻¹ • c) := hmin (by simp [norm_smul, h0])
      rw [quartic_smul] at h1
      calc F.quartic c₀ * ‖c‖ ^ 4 ≤ ‖c‖⁻¹ ^ 4 * F.quartic c * ‖c‖ ^ 4 := by gcongr
        _ = F.quartic c := by field_simp

/-! ## C. The energy -/

/-- `K(c) = ∑ᵢ (εᵢ - μ)|cᵢ|² + (g/2) ∫ |ψ|⁴`. -/
noncomputable def energy (c : ι → ℂ) : ℝ := ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g / 2 * F.quartic c

theorem temperate_energy : F.energy.HasTemperateGrowth :=
  (temperate_weighted _).fun_add ((Function.HasTemperateGrowth.const _).fun_mul F.temperate_quartic)

/-- **The projected Gross-Pitaevskii equation comes from this energy**:
`∂K/∂cᵢ* = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`. -/
theorem conjGrad_energy (c : ι → ℂ) :
    conjGrad F.energy c = fun i => (F.ε i - F.μ : ℝ) * c i + F.g * F.cubic c i := by
  refine conjGrad_unique fun v => ?_
  have h1 := differentiable_of_temperate (temperate_weighted fun i => F.ε i - F.μ) c
  have h2 := differentiable_of_temperate F.temperate_quartic c
  have h3 : fderiv ℝ F.energy c = fderiv ℝ (fun c : ι → ℂ => ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2) c +
      (F.g / 2) • fderiv ℝ F.quartic c := by
    unfold energy
    rw [fderiv_fun_add h1 (h2.const_mul _), fderiv_const_mul h2]
  rw [h3, add_apply, smul_apply, fderiv_weighted,
    fderiv_quartic, Complex.re_sum, smul_eq_mul]
  have e : ∀ i, (conj (v i) * ((F.ε i - F.μ : ℝ) * c i + F.g * F.cubic c i)).re =
      (F.ε i - F.μ) * (conj (c i) * v i).re + F.g * (conj (v i) * F.cubic c i).re := fun i => by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [e, sum_add_distrib, ← mul_sum]
  ring

/-- `K'(c)c = 2(∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴)`. -/
theorem fderiv_energy_self (c : ι → ℂ) : fderiv ℝ F.energy c c =
    2 * (∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) := by
  rw [fderiv_eq, F.conjGrad_energy]
  have h1 := congrArg Complex.re (F.sum_conj_cubic c c)
  have h2 : ∀ x, conj (F.field c x) * ((‖F.field c x‖ ^ 2 : ℝ) * F.field c x) =
      ((‖F.field c x‖ ^ 4 : ℝ) : ℂ) := fun x => by
    have h3 := Complex.conj_mul' (F.field c x)
    push_cast
    linear_combination (‖F.field c x‖ : ℂ) ^ 2 * h3
  simp only [h2] at h1
  rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at h1
  have h4 : ∀ i, (conj (c i) * ((F.ε i - F.μ : ℝ) * c i + F.g * F.cubic c i)).re =
      (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * (conj (c i) * F.cubic c i).re := fun i => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  simp only [h4, sum_add_distrib, ← mul_sum]
  rw [h1, quartic]

theorem energy_phase (θ : ℝ) (c : ι → ℂ) :
    F.energy (fun i => Complex.exp (θ * I) * c i) = F.energy c := by
  simp only [energy, F.quartic_phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A solution of the projected Gross-Pitaevskii equation
`iħ dcᵢ/dt = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`. -/
def Solves (hbar : ℝ) (c : ℝ → ι → ℂ) : Prop :=
  ∀ t i, HasDerivAt (fun t => c t i)
    (-(I / hbar) * ((F.ε i - F.μ : ℝ) * c t i + F.g * F.cubic (c t) i)) t

theorem Solves.hasDerivAt {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c) (t : ℝ) :
    HasDerivAt c (hamiltonField hbar F.energy (c t)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  rw [hamiltonField, F.conjGrad_energy]
  exact h t i

/-- A quantity without slope along the motion stays the same. -/
theorem Solves.const {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c) {A : (ι → ℂ) → ℝ}
    (hA : Differentiable ℝ A) (h0 : ∀ c, along (hamiltonField hbar F.energy) A c = 0) (s t : ℝ) :
    A (c s) = A (c t) := by
  have hd : ∀ t, HasDerivAt (fun t => A (c t)) 0 t := fun t => by
    have := (hA (c t)).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt F t)
    rwa [show fderiv ℝ A (c t) (hamiltonField hbar F.energy (c t)) = 0 from h0 (c t)] at this
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-- **The projected equation conserves the energy.** -/
theorem energy_conserved {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c) (s t : ℝ) :
    F.energy (c s) = F.energy (c t) :=
  h.const F (differentiable_of_temperate F.temperate_energy) (along_hamiltonField hbar F.energy) s t

/-- **The projected equation conserves the number of atoms.** -/
theorem number_conserved {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c) (s t : ℝ) :
    number (c s) = number (c t) :=
  h.const F (differentiable_of_temperate (by rw [number_eq_weighted]; exact temperate_weighted _))
    (fun c => along_hamiltonField_number hbar (differentiable_of_temperate F.temperate_energy c)
      fun θ => F.energy_phase θ c) s t

/-! ## D. The thermal state exists -/

/-- Either the atoms repel each other, or there is no interaction and `μ` is below every level. -/
def Stable : Prop := 0 < F.g ∨ F.g = 0 ∧ ∀ i, F.μ < F.ε i

/-- `r ∑ᵢ (εᵢ - μ)|cᵢ|² + s g ∫ |ψ|⁴` grows at least like `a‖c‖²`. -/
theorem exists_coercive (hF : F.Stable) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ a > 0, ∃ b, 0 ≤ b ∧ ∀ c : ι → ℂ, a * ‖c‖ ^ 2 - b ≤
      r * ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + s * (F.g * F.quartic c) := by
  rcases hF with hg | ⟨hg, hμ⟩
  · obtain ⟨q, hq, h⟩ := F.exists_quartic_ge
    set m := ∑ i, |F.ε i - F.μ| with hm
    have hm0 : 0 ≤ m := sum_nonneg fun i _ => abs_nonneg _
    set A := s * F.g * q with hA
    have hA0 : 0 < A := by positivity
    refine ⟨1, one_pos, (1 + r * m) ^ 2 / (4 * A), by positivity, fun c => ?_⟩
    have h1 : -(m * ‖c‖ ^ 2) ≤ ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 := by
      rw [hm, sum_mul, ← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      have h2 : ‖c i‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c i) 2
      have h3 := neg_abs_le (F.ε i - F.μ)
      nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (F.ε i - F.μ)), sq_nonneg ‖c i‖]
    have h4 : A * ‖c‖ ^ 4 ≤ s * (F.g * F.quartic c) := by
      calc A * ‖c‖ ^ 4 = s * F.g * (q * ‖c‖ ^ 4) := by rw [hA]; ring
        _ ≤ s * F.g * F.quartic c := mul_le_mul_of_nonneg_left (h c) (by positivity)
        _ = _ := by ring
    have h5 : (1 + r * m) * ‖c‖ ^ 2 ≤ A * ‖c‖ ^ 4 + (1 + r * m) ^ 2 / (4 * A) := by
      have h6 : 0 ≤ (2 * A * ‖c‖ ^ 2 - (1 + r * m)) ^ 2 / (4 * A) := by positivity
      have h7 : (2 * A * ‖c‖ ^ 2 - (1 + r * m)) ^ 2 / (4 * A) = A * ‖c‖ ^ 4 -
          (1 + r * m) * ‖c‖ ^ 2 + (1 + r * m) ^ 2 / (4 * A) := by field_simp; ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  · rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, 0, le_rfl, fun c => by
        rw [Subsingleton.elim c 0, hg]; simp⟩
    · obtain ⟨j, -, hj⟩ := exists_min_image univ F.ε univ_nonempty
      refine ⟨r * (F.ε j - F.μ), mul_pos hr (sub_pos.2 (hμ j)), 0, le_rfl, fun c => ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, ‖c‖ = ‖c i‖ := by
        obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖c i‖) univ_nonempty
        exact ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => hi k (mem_univ k))
          (norm_le_pi_norm c i)⟩
      have h1 : (F.ε j - F.μ) * ‖c‖ ^ 2 ≤ ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 := by
        rw [hi]
        refine le_trans ?_ (single_le_sum (f := fun i => (F.ε i - F.μ) * ‖c i‖ ^ 2)
          (fun k _ => mul_nonneg (sub_pos.2 (hμ k)).le (sq_nonneg _)) (mem_univ i))
        exact mul_le_mul_of_nonneg_right (by linarith [hj i (mem_univ i)]) (sq_nonneg _)
      rw [hg]
      nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]

/-- **The thermal state of the classical field exists** for repulsive atoms at any `μ`, below or above
the lowest level, and for an ideal gas with `μ` below every level. -/
theorem confined (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) : Confined fun c => kT⁻¹ * F.energy c where
  growth := (Function.HasTemperateGrowth.const _).fun_mul F.temperate_energy
  coercive := by
    obtain ⟨a, ha, b, -, h⟩ := F.exists_coercive hF (inv_pos.2 hT) (half_pos (inv_pos.2 hT))
    exact ⟨a, ha, b, fun c => (h c).trans_eq (by rw [energy]; ring)⟩

/-- **The virial of the thermal state**: `⟨∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴⟩ = M kT` for `M` modes, at any
strength of the interaction. A simulation can be checked against it, and it shows that the thermal
energy grows with the number of modes that are kept. -/
theorem virial (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) :
    thermalMean kT F.energy (fun c => ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) =
      Fintype.card ι * kT := by
  have hU := F.confined hF hT
  have hY : (fun c : ι → ℂ => ContinuousLinearMap.id ℝ (ι → ℂ) c).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ (ι → ℂ)).hasTemperateGrowth
  have h := mean_along (μ := (volume : Measure (ι → ℂ))) hU hY
  have hd := differentiable_of_temperate F.temperate_energy
  have e1 : along (fun c => ContinuousLinearMap.id ℝ (ι → ℂ) c) (fun c => kT⁻¹ * F.energy c) =
      fun c => 2 * kT⁻¹ * (∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) := funext fun c => by
    rw [along_const_mul _ (hd c), along, ContinuousLinearMap.id_apply, F.fderiv_energy_self]
    ring
  have e2 : divergence (fun c => ContinuousLinearMap.id ℝ (ι → ℂ) c) =
      fun _ => (2 * Fintype.card ι : ℝ) := funext fun c => by
    rw [divergence_clm]
    simp only [ContinuousLinearMap.coe_id, LinearMap.trace_id]
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  rw [e1, e2, mean_const hU, mean_const_mul] at h
  rw [thermalMean]
  linear_combination (kT / 2) * h - mean volume (fun c => kT⁻¹ * F.energy c)
    (fun c => ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) * inv_mul_cancel₀ hT.ne'

/-- **Occupation of a mode without interactions**: `⟨|cᵢ|²⟩ = kT/(εᵢ - μ)`. -/
theorem mean_normSq_ideal (hg : F.g = 0) (hμ : ∀ i, F.μ < F.ε i) {kT : ℝ} (hT : 0 < kT) (i : ι) :
    thermalMean kT F.energy (fun c => ‖c i‖ ^ 2) = kT / (F.ε i - F.μ) := by
  have h := equipartition hT (F.confined (.inr ⟨hg, hμ⟩) hT) i
  have e : ∀ c : ι → ℂ, (conj (c i) * conjGrad F.energy c i).re = (F.ε i - F.μ) * ‖c i‖ ^ 2 :=
    fun c => by
      rw [F.conjGrad_energy, hg]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
        zero_mul, add_zero]
      ring
  have h0 : F.ε i - F.μ ≠ 0 := (sub_pos.2 (hμ i)).ne'
  simp only [e] at h
  rw [thermalMean, mean_const_mul] at h
  rw [thermalMean, eq_div_iff h0, mul_comm]
  exact h

/-- **Fluctuations of a mode without interactions**: `⟨|cᵢ|⁴⟩ = 2⟨|cᵢ|²⟩²`, so the variance of the
occupation is `n²`. For bosons it is `n² + n`, see `variance_occupation`. -/
theorem mean_normSq_sq_ideal (hg : F.g = 0) (hμ : ∀ i, F.μ < F.ε i) {kT : ℝ} (hT : 0 < kT) (i : ι) :
    thermalMean kT F.energy (fun c => (‖c i‖ ^ 2) ^ 2) = 2 * (kT / (F.ε i - F.μ)) ^ 2 := by
  have hU := F.confined (.inr ⟨hg, hμ⟩) hT
  have t1 := temperate_normSq (ι := ι) i
  have hY : (fun c : ι → ℂ => ‖c i‖ ^ 2 • scaleMode i c).HasTemperateGrowth :=
    t1.fun_smul (scaleMode i).hasTemperateGrowth
  have h := mean_along (μ := (volume : Measure (ι → ℂ))) hU hY
  have hd := differentiable_of_temperate F.temperate_energy
  have e : ∀ c : ι → ℂ, (conj (c i) * conjGrad F.energy c i).re = (F.ε i - F.μ) * ‖c i‖ ^ 2 :=
    fun c => by
      rw [F.conjGrad_energy, hg]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
        zero_mul, add_zero]
      ring
  have e1 : along (fun c => ‖c i‖ ^ 2 • scaleMode i c) (fun c => kT⁻¹ * F.energy c) =
      fun c => 2 * kT⁻¹ * (F.ε i - F.μ) * (‖c i‖ ^ 2) ^ 2 := funext fun c => by
    rw [along_const_mul _ (hd c)]
    have h1 := along_scaleMode i F.energy c
    rw [along] at h1 ⊢
    rw [map_smul, h1, e, smul_eq_mul]
    ring
  have e2 : divergence (fun c => ‖c i‖ ^ 2 • scaleMode i c) = fun c => 4 * ‖c i‖ ^ 2 :=
    funext fun c => by
      rw [divergence_smul (f := fun c : ι → ℂ => ‖c i‖ ^ 2) (X := fun c => scaleMode i c)
        (hasFDerivAt_normSq i c).differentiableAt (scaleMode i).differentiableAt,
        divergence_scaleMode, along, fderiv_normSq, scaleMode_apply, Pi.single_eq_same]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
  have h2 := F.mean_normSq_ideal hg hμ hT i
  have h0 : F.ε i - F.μ ≠ 0 := (sub_pos.2 (hμ i)).ne'
  rw [thermalMean] at h2 ⊢
  rw [e1, e2, mean_const_mul, mean_const_mul, h2] at h
  generalize mean volume (fun c => kT⁻¹ * F.energy c) (fun c => (‖c i‖ ^ 2) ^ 2) = J at h ⊢
  field_simp at h ⊢
  linarith

/-! ## E. The thermal state is reached -/

/-- **Every solution approaches the thermal state exponentially fast.** With damping and noise in every
mode there is a rate `λ > 0`, the same for all initial states, with
`λ ∫ (f - ⟨f⟩)² e^{-K/kT} ≤ ∑ₖ Dₖ ∫ (∂ₖf)² e^{-K/kT}`. It holds for repulsive atoms at any `μ`, so with a
condensate as well. The proof gives a number for `λ`, but a very small one. -/
theorem thermal_gap (hF : F.Stable) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G : ι → ℝ} (hG : ∀ i, 0 < G i) :
    ∃ lam > 0, ∀ f : (ι → ℂ) → ℝ, ContDiff ℝ 1 f → PolyBound f → PolyBound (fderiv ℝ f) →
      ∃ z, lam * ∫ c, (f c - z) ^ 2 * exp (-(kT⁻¹ * F.energy c)) ≤
        ∑ k, (growth hbar kT G F.energy).noise k *
          ∫ c, along ((growth hbar kT G F.energy).dir k) f c ^ 2 * exp (-(kT⁻¹ * F.energy c)) := by
  have hU := F.confined hF hT
  have hE := F.temperate_energy
  have hEd := differentiable_of_temperate hE
  set M := growth hbar kT G F.energy with hM
  have hreg := growth_regular hbar kT G hE
  have hregU : M.Regular fun c => kT⁻¹ * F.energy c :=
    { stream_growth := hreg.stream_growth
      stream_div := hreg.stream_div
      stream_energy := fun c => by rw [along_const_mul _ (hEd c), hreg.stream_energy, mul_zero]
      dir_growth := hreg.dir_growth
      dir_div := hreg.dir_div }
  have hD : ∀ k, 0 < M.noise k := fun k => by
    have := hG k.1; simp only [hM, growth]; positivity
  -- the noise sees every slope
  obtain ⟨c₀, hc₀, hell⟩ := exists_elliptic (M := M) (fun k => (hD k).le) univ unitDir
    (fun k _ => ⟨hD k, fun _ => rfl⟩) (by
      rw [eq_top_iff]
      rintro v -
      rw [eq_sum_unitDir v]
      refine Submodule.sum_mem _ fun i _ => Submodule.add_mem _ ?_ ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp, rfl⟩))
  -- damping drives the weighted number of atoms down
  set w : ι → ℝ := fun i => (G i * kT / 2)⁻¹ with hw
  have hw0 : ∀ i, 0 < w i := fun i => by have := hG i; simp only [hw]; positivity
  let W : (ι → ℂ) → ℝ := fun c => 1 + ∑ i, w i * ‖c i‖ ^ 2
  have tW : W.HasTemperateGrowth := (Function.HasTemperateGrowth.const 1).fun_add (temperate_weighted w)
  have dW : ∀ c v, fderiv ℝ W c v = 2 * ∑ i, w i * (conj (c i) * v i).re := fun c v => by
    rw [← fderiv_weighted, show fderiv ℝ W c = _ from fderiv_const_add 1]
  have aW : ∀ i b c, along (M.dir (i, b)) W c = 2 * w i * (if b then (c i).im else (c i).re) := by
    intro i b c
    rw [along, dW, sum_eq_single i]
    · cases b <;> simp [hM, growth, unitDir] <;> ring
    · intro j _ hj
      simp [hM, growth, unitDir, Pi.single_eq_of_ne hj]
    · simp
  have aaW : ∀ i b c, along (M.dir (i, b)) (along (M.dir (i, b)) W) c = 2 * w i := by
    intro i b c
    rw [show along (M.dir (i, b)) W = _ from funext (aW i b)]
    have hp : HasFDerivAt (fun c : ι → ℂ => c i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i) c :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt
    cases b
    · have h1 : HasFDerivAt (fun c : ι → ℂ => 2 * w i * (c i).re) _ c :=
        (Complex.reCLM.hasFDerivAt.comp c hp).const_mul (2 * w i)
      simp only [Bool.false_eq_true, ite_false]
      rw [along, h1.fderiv]
      simp [hM, growth, unitDir]
    · have h1 : HasFDerivAt (fun c : ι → ℂ => 2 * w i * (c i).im) _ c :=
        (Complex.imCLM.hasFDerivAt.comp c hp).const_mul (2 * w i)
      simp only [ite_true]
      rw [along, h1.fderiv]
      simp [hM, growth, unitDir]
  have hdrift : ∀ c, M.drift (fun c => kT⁻¹ * F.energy c) W c = 4 * Fintype.card ι -
      4 * kT⁻¹ * (∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) := by
    intro c
    have hs := F.fderiv_energy_self c
    rw [fderiv_eq_sum] at hs
    have hk : ∀ i b, M.noise (i, b) * w i = 1 := fun i b => by
      have := hG i
      simp only [hM, growth, hw]
      field_simp
    have ht : ∀ i, (∑ b, M.noise (i, b) * (along (M.dir (i, b)) (along (M.dir (i, b)) W) c -
        along (M.dir (i, b)) (fun c => kT⁻¹ * F.energy c) c * along (M.dir (i, b)) W c)) =
        4 - 2 * kT⁻¹ * ((c i).re * pd (i, false) F.energy c + (c i).im * pd (i, true) F.energy c) := by
      intro i
      have hp : ∀ b, along (M.dir (i, b)) (fun c => kT⁻¹ * F.energy c) c =
          kT⁻¹ * pd (i, b) F.energy c := fun b => by rw [along_const_mul _ (hEd c)]; rfl
      simp only [Fintype.sum_bool, aaW, aW, hp, ite_true, Bool.false_eq_true, ite_false]
      linear_combination (2 - 2 * kT⁻¹ * pd (i, true) F.energy c * (c i).im) * hk i true +
        (2 - 2 * kT⁻¹ * pd (i, false) F.energy c * (c i).re) * hk i false
    rw [Dynamics.drift, Fintype.sum_prod_type]
    simp only [ht]
    rw [sum_sub_distrib, ← mul_sum, hs]
    simp
    ring
  obtain ⟨a, ha, b, hb, hco⟩ := F.exists_coercive hF (r := 4 * kT⁻¹) (s := 4 * kT⁻¹)
    (by positivity) (by positivity)
  set m := ∑ i, w i with hm
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => (hw0 i).le
  have hWle : ∀ c, W c ≤ 1 + m * ‖c‖ ^ 2 := fun c => by
    simp only [W, hm, sum_mul]
    gcongr with i
    · exact (hw0 i).le
    · exact norm_le_pi_norm c i
  set θ := a / (2 * (m + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  set b' := 4 * (Fintype.card ι : ℝ) + b + θ with hb'
  have hb0 : 0 < b' := by positivity
  have hθm : θ * m ≤ a / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨lam, hlam, h⟩ := exists_gap (μ := (volume : Measure (ι → ℂ))) hU hregU (fun k => (hD k).le)
    hc₀ hell (θ := θ) (b := b') (R := √(2 * b' / a)) (W := W) (by positivity)
    { growth := tW
      one_le := fun c => le_add_of_nonneg_right
        (sum_nonneg fun i _ => mul_nonneg (hw0 i).le (sq_nonneg _))
      rate_pos := hθ0
      b_nonneg := hb0.le
      drift_le := fun c => by
        rw [hdrift]
        have h1 := hco c
        have h2 : θ * W c ≤ θ + a / 2 * ‖c‖ ^ 2 := by
          have h3 := mul_le_mul_of_nonneg_left (hWle c) hθ0.le
          have h4 := mul_le_mul_of_nonneg_right hθm (sq_nonneg ‖c‖)
          linarith
        have h5 : 0 ≤ a / 2 * ‖c‖ ^ 2 := by positivity
        by_cases hx : c ∈ Metric.closedBall (0 : ι → ℂ) √(2 * b' / a)
        · rw [Set.indicator_of_mem hx]
          linarith
        · rw [Set.indicator_of_notMem hx]
          have h6 : 2 * b' / a < ‖c‖ ^ 2 := by
            rw [mem_closedBall_zero_iff, not_le] at hx
            rw [← sq_sqrt (by positivity : 0 ≤ 2 * b' / a)]
            exact pow_lt_pow_left₀ hx (sqrt_nonneg _) two_ne_zero
          rw [div_lt_iff₀ ha] at h6
          linarith }
  exact ⟨lam, hlam, h⟩

end Modes

end PhyslibColdAtoms.ClassicalField
