/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GasCells
import PhyslibColdAtoms.Condensate.GrossPitaevskii

/-!
# Atoms in a trap: taking the condensate out of the wave

## Overview

Let `Φ > 0` be a wave of one atom with `-ΔΦ + WΦ = qΦ`. Every wave of the gas is `Ψ = ∏ Φ(xᵢ) F`, and

  `∫ ∑ᵢ (|∇ᵢΨ|² + W(xᵢ)|Ψ|²) = ∫ ∏ Φ(xₖ)² ∑ᵢ |∇ᵢF|² + ∫ ∑ᵢ q(xᵢ)|Ψ|²`.

There is no cross term. The trap is gone: `F` is the wave of a gas without a trap, with the
slowly varying weight `∏ Φ²`.

## Key results

* `weighted_dir` : the identity at one point and along one direction, up to a total derivative.
* `integral_gradAt_eq` : the identity for all atoms.
* `integral_gradSq_eq` : the identity for one atom.
* `integral_trapped_eq` : **the energy of the trapped gas**, with the condensate taken out.
* `isWave_quot` : `F` vanishes where `Ψ` does, in the hard cores.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function
open ManyAtoms (Pos gradSq partialD)
open Scattering (ShortRange Space3)

/-! ## A. One direction -/

section Dir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `P²|∂(Ψ/P)|² = |∂Ψ|² - ∂(h|Ψ|²) + (∂h + h²)|Ψ|²` where `∂P = hP`. -/
lemma weighted_dir {Ψ : E → ℂ} {P h : E → ℝ} {X v : E} (hΨ : DifferentiableAt ℝ Ψ X)
    (hP : DifferentiableAt ℝ P X) (hh : DifferentiableAt ℝ h X) (h0 : P X ≠ 0)
    (hv : fderiv ℝ P X v = h X * P X) :
    P X ^ 2 * ‖fderiv ℝ (fun Y => (P Y)⁻¹ • Ψ Y) X v‖ ^ 2 =
      ‖fderiv ℝ Ψ X v‖ ^ 2 - fderiv ℝ (fun Y => h Y * ‖Ψ Y‖ ^ 2) X v +
        (fderiv ℝ h X v + h X ^ 2) * ‖Ψ X‖ ^ 2 := by
  have h1 : fderiv ℝ (fun Y => (P Y)⁻¹ • Ψ Y) X v = (P X)⁻¹ • (fderiv ℝ Ψ X v - h X • Ψ X) := by
    have h2 := ((hasDerivAt_inv h0).comp_hasFDerivAt X hP.hasFDerivAt).fun_smul hΨ.hasFDerivAt
    rw [show (fun Y => (P Y)⁻¹ • Ψ Y) = fun Y => (Inv.inv ∘ P) Y • Ψ Y from rfl, h2.fderiv]
    simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hv, smul_eq_mul]
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  have h3 : fderiv ℝ (fun Y => h Y * ‖Ψ Y‖ ^ 2) X v =
      h X * (2 * inner ℝ (Ψ X) (fderiv ℝ Ψ X v)) + fderiv ℝ h X v * ‖Ψ X‖ ^ 2 := by
    have h4 := hh.hasFDerivAt.fun_mul hΨ.hasFDerivAt.norm_sq
    rw [h4.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, two_smul]
    ring
  rw [h1, h3, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    mul_inv_cancel_left₀ (pow_ne_zero 2 h0), norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- A total derivative of a function with compact support has no integral. -/
lemma integral_fderiv_zero {G : E → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (v : E) :
    ∫ X, fderiv ℝ G X v ∂μ = 0 := by
  have h1 : Continuous fun X => fderiv ℝ G X v :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : HasCompactSupport fun X => fderiv ℝ G X v := hc.fderiv_apply ℝ v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := G)
    (v := v) (by simp) (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hc)
    (fun X _ => differentiableAt_const _) fun X _ => hG.differentiable one_ne_zero X
  simpa using h

end Dir

/-! ## B. The wave of one atom -/

/-- `∂ₐΦ/Φ`. -/
noncomputable def logSlope (Φ : Pos 3 → ℝ) (a : Fin 3) (x : Pos 3) : ℝ :=
  fderiv ℝ Φ x (Pi.single a 1) / Φ x

/-- `ΔΦ` for a real function. -/
noncomputable def lapR (Φ : Pos 3 → ℝ) (x : Pos 3) : ℝ :=
  ∑ a, fderiv ℝ (fun y => fderiv ℝ Φ y (Pi.single a 1)) x (Pi.single a 1)

section One

variable {Φ : Pos 3 → ℝ} (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ x, 0 < Φ x)
include hΦ

lemma contDiff_slope (a : Fin 3) : ContDiff ℝ 1 fun x => fderiv ℝ Φ x (Pi.single a 1) :=
  (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_lapR : Continuous (lapR Φ) :=
  continuous_finsetSum _ fun a _ =>
    ((contDiff_slope hΦ a).continuous_fderiv one_ne_zero).clm_apply continuous_const

include h0

lemma contDiff_logSlope (a : Fin 3) : ContDiff ℝ 1 (logSlope Φ a) :=
  (contDiff_slope hΦ a).div (hΦ.of_le (by norm_num)) fun x => (h0 x).ne'

lemma sum_logSlope (x : Pos 3) :
    ∑ a, (fderiv ℝ (logSlope Φ a) x (Pi.single a 1) + logSlope Φ a x ^ 2) = lapR Φ x / Φ x := by
  rw [lapR, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have h1 := (contDiff_slope hΦ a).differentiable one_ne_zero x
  have h2 := hΦ.differentiable two_ne_zero x
  have h3 := h1.hasFDerivAt.fun_mul ((hasDerivAt_inv (h0 x).ne').comp_hasFDerivAt x h2.hasFDerivAt)
  have h4 : logSlope Φ a = fun y => fderiv ℝ Φ y (Pi.single a 1) * (Φ y)⁻¹ :=
    funext fun y => div_eq_mul_inv _ _
  rw [h4, show (fun y => fderiv ℝ Φ y (Pi.single a 1) * (Φ y)⁻¹) =
    fun y => fderiv ℝ Φ y (Pi.single a 1) * (Inv.inv ∘ Φ) y from rfl, h3.fderiv]
  have := (h0 x).ne'
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **One atom**: `∫|∇ψ|² = ∫Φ²|∇(ψ/Φ)|² - ∫(ΔΦ/Φ)|ψ|²`. -/
theorem integral_gradSq_eq {ψ : Pos 3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, gradSq ψ x = (∫ x, Φ x ^ 2 * gradSq (fun y => (Φ y)⁻¹ • ψ y) x) -
      ∫ x, lapR Φ x / Φ x * ‖ψ x‖ ^ 2 := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hG : ∀ a, ContDiff ℝ 1 fun y => logSlope Φ a y * ‖ψ y‖ ^ 2 := fun a =>
    (contDiff_logSlope hΦ h0 a).mul (hψ.norm_sq ℝ)
  have hGc : ∀ a, HasCompactSupport fun y => logSlope Φ a y * ‖ψ y‖ ^ 2 := fun a =>
    hc.mono fun x hx => by
      simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
  have hpt : ∀ x, Φ x ^ 2 * gradSq (fun y => (Φ y)⁻¹ • ψ y) x = gradSq ψ x -
      ∑ a, fderiv ℝ (fun y => logSlope Φ a y * ‖ψ y‖ ^ 2) x (Pi.single a 1) +
        lapR Φ x / Φ x * ‖ψ x‖ ^ 2 := fun x => by
    rw [← sum_logSlope hΦ h0, gradSq, gradSq, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    refine weighted_dir (hψ.differentiable one_ne_zero x) (hΦ1.differentiable one_ne_zero x)
      ((contDiff_logSlope hΦ h0 a).differentiable one_ne_zero x) (h0 x).ne' ?_
    rw [logSlope, div_mul_cancel₀ _ (h0 x).ne']
  have i1 : Integrable (gradSq ψ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hc.fderiv ℝ |>.mono fun x hx => ?_)
    · have := hψ.continuous_fderiv one_ne_zero
      unfold gradSq partialD
      fun_prop
    · simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [gradSq, partialD, h])
  have i2 : ∀ a, Integrable fun x => fderiv ℝ (fun y => logSlope Φ a y * ‖ψ y‖ ^ 2) x (Pi.single a 1) :=
    fun a => (((hG a).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hGc a).fderiv_apply ℝ _)
  have i3 : Integrable fun x => lapR Φ x / Φ x * ‖ψ x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mono fun x hx => ?_)
    · exact ((continuous_lapR hΦ).div hΦ.continuous fun x => (h0 x).ne').mul (hψ.continuous.norm.pow 2)
    · simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
  have i4 := integrable_finsetSum univ fun a _ => i2 a
  simp only [hpt]
  have i5 := i1.sub i4
  simp only [Pi.sub_def] at i5
  rw [integral_add i5 i3, integral_sub i1 i4, integral_finsetSum _ fun a _ => i2 a,
    sum_eq_zero fun a _ => integral_fderiv_zero (hG a) (hGc a) _]
  ring

end One

/-! ## C. All atoms -/

section Many

variable {ι : Type*} [Fintype ι]

/-- All atoms in the state `Φ`. -/
noncomputable def allIn (Φ : Pos 3 → ℝ) (X : ι → Pos 3) : ℝ := ∏ i, Φ (X i)

variable {Φ : Pos 3 → ℝ}

lemma allIn_pos (h0 : ∀ x, 0 < Φ x) (X : ι → Pos 3) : 0 < allIn Φ X := prod_pos fun _ _ => h0 _

lemma contDiff_allIn {n : WithTop ℕ∞} (hΦ : ContDiff ℝ n Φ) : ContDiff ℝ n (allIn (ι := ι) Φ) :=
  contDiff_prod fun i _ => hΦ.comp (contDiff_apply ℝ (fun _ : ι => Pos 3) i)

variable [DecidableEq ι]

omit [DecidableEq ι] in
lemma fderiv_comp_apply {g : Pos 3 → ℝ} {X : ι → Pos 3} {i : ι} (hg : DifferentiableAt ℝ g (X i))
    (v : ι → Pos 3) : fderiv ℝ (fun Y : ι → Pos 3 => g (Y i)) X v = fderiv ℝ g (X i) (v i) := by
  have h := hg.hasFDerivAt.comp X (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Pos 3) i).hasFDerivAt
  exact congrArg (fun L : (ι → Pos 3) →L[ℝ] ℝ => L v) h.fderiv

variable (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ x, 0 < Φ x)

include hΦ h0 in
lemma fderiv_allIn (X : ι → Pos 3) (i : ι) (a : Fin 3) :
    fderiv ℝ (allIn Φ) X (Pi.single i (Pi.single a 1)) = logSlope Φ a (X i) * allIn Φ X := by
  have hd : ∀ j, DifferentiableAt ℝ (fun Y : ι → Pos 3 => Φ (Y j)) X := fun j =>
    (hΦ.comp (contDiff_apply ℝ (fun _ : ι => Pos 3) j)).differentiable two_ne_zero X
  have h1 := HasFDerivAt.finsetProd (u := univ) (g := fun j (Y : ι → Pos 3) => Φ (Y j))
    fun j _ => (hd j).hasFDerivAt
  have h2 : fderiv ℝ (allIn Φ) X = _ := h1.fderiv
  rw [h2, _root_.sum_apply, sum_eq_single i]
  · rw [_root_.smul_apply, fderiv_comp_apply (hΦ.differentiable two_ne_zero _), Pi.single_eq_same,
      logSlope, allIn, ← mul_prod_erase univ _ (mem_univ i), smul_eq_mul]
    have := (h0 (X i)).ne'
    field_simp
  · intro j _ hj
    rw [_root_.smul_apply, fderiv_comp_apply (hΦ.differentiable two_ne_zero _), Pi.single_eq_of_ne hj,
      map_zero, smul_zero]
  · simp

variable {Ψ : (ι → Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)

/-- `Ψ` without the condensate. -/
noncomputable def quot (Φ : Pos 3 → ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℂ := (allIn Φ X)⁻¹ • Ψ X

include hΦ h0 hΨ in
omit [DecidableEq ι] in
lemma contDiff_quot : ContDiff ℝ 1 (quot Φ Ψ) :=
  ((contDiff_allIn (hΦ.of_le (by norm_num))).inv fun X => (allIn_pos h0 X).ne').smul hΨ

include h0 in
omit [DecidableEq ι] in
lemma allIn_sq_mul_norm_quot (X : ι → Pos 3) : allIn Φ X ^ 2 * ‖quot Φ Ψ X‖ ^ 2 = ‖Ψ X‖ ^ 2 := by
  have := (allIn_pos (ι := ι) h0 X).ne'
  rw [quot, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
  field_simp

include hΦ h0 in
omit [DecidableEq ι] in
lemma isWave_quot {S : ShortRange} (h : IsWave S Ψ) : IsWave S (quot Φ Ψ) where
  contDiff := contDiff_quot hΦ h0 h.contDiff
  core X i j hij hX := by rw [quot, h.core X i j hij hX, smul_zero]

include hΦ h0 hΨ in
/-- One atom of many, up to a total derivative. -/
lemma allIn_sq_mul_gradAt (i : ι) (X : ι → Pos 3) : allIn Φ X ^ 2 * gradAt i (quot Φ Ψ) X = gradAt i Ψ X -
    ∑ a, fderiv ℝ (fun Y : ι → Pos 3 => logSlope Φ a (Y i) * ‖Ψ Y‖ ^ 2) X (Pi.single i (Pi.single a 1)) +
      lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2 := by
  rw [← sum_logSlope hΦ h0, gradAt_eq (contDiff_quot hΦ h0 hΨ), gradAt_eq hΨ, mul_sum, sum_mul,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h1 := (contDiff_logSlope hΦ h0 a).differentiable one_ne_zero
  have h2 := weighted_dir (v := (Pi.single i (Pi.single a 1) : ι → Pos 3)) (hΨ.differentiable one_ne_zero X)
    ((contDiff_allIn (ι := ι) hΦ).differentiable two_ne_zero X)
    (h := fun Y : ι → Pos 3 => logSlope Φ a (Y i))
    (((contDiff_logSlope hΦ h0 a).comp (contDiff_apply ℝ (fun _ : ι => Pos 3) i)).differentiable
      one_ne_zero X) (allIn_pos h0 X).ne' (fderiv_allIn hΦ h0 X i a)
  rw [fderiv_comp_apply (h1 _), Pi.single_eq_same] at h2
  exact h2

include hc in
omit [DecidableEq ι] in
lemma integrable_weight {g : (ι → Pos 3) → ℝ} (hg : Continuous g) (hΨ : Continuous Ψ) :
    Integrable fun X => g X * ‖Ψ X‖ ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport (hg.mul (hΨ.norm.pow 2)) (hc.mono fun x hx => ?_)
  simp only [mem_support] at hx ⊢
  exact fun h => hx (by simp [h])

include hΨ hc in
lemma integrable_gradAt (i : ι) : Integrable (gradAt i Ψ) := by
  refine (continuous_gradAt hΨ i).integrable_of_hasCompactSupport (hc.fderiv ℝ |>.mono fun x hx => ?_)
  simp only [mem_support] at hx ⊢
  exact fun h => hx (by simp [gradAt_eq hΨ, h])

include hΦ h0 hΨ hc in
/-- **The kinetic energy of an atom**, with the condensate taken out of the wave. -/
theorem integral_gradAt_eq (i : ι) : Integrable (fun X => allIn Φ X ^ 2 * gradAt i (quot Φ Ψ) X) ∧
    ∫ X, gradAt i Ψ X = (∫ X, allIn Φ X ^ 2 * gradAt i (quot Φ Ψ) X) -
      ∫ X, lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2 := by
  have hG : ∀ a, ContDiff ℝ 1 fun Y : ι → Pos 3 => logSlope Φ a (Y i) * ‖Ψ Y‖ ^ 2 := fun a =>
    ((contDiff_logSlope hΦ h0 a).comp (contDiff_apply ℝ (fun _ : ι => Pos 3) i)).mul (hΨ.norm_sq ℝ)
  have hGc : ∀ a, HasCompactSupport fun Y : ι → Pos 3 => logSlope Φ a (Y i) * ‖Ψ Y‖ ^ 2 := fun a =>
    hc.mono fun x hx => by
      simp only [mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
  have i1 := integrable_gradAt hΨ hc i
  have i2 : ∀ a, Integrable fun X => fderiv ℝ (fun Y : ι → Pos 3 => logSlope Φ a (Y i) * ‖Ψ Y‖ ^ 2) X
      (Pi.single i (Pi.single a 1)) := fun a =>
    (((hG a).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hGc a).fderiv_apply ℝ _)
  have i3 : Integrable fun X : ι → Pos 3 => lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2 :=
    integrable_weight hc (((continuous_lapR hΦ).div hΦ.continuous fun x => (h0 x).ne').comp
      (continuous_apply i)) hΨ.continuous
  have i4 := integrable_finsetSum univ fun a _ => i2 a
  simp only [allIn_sq_mul_gradAt hΦ h0 hΨ]
  refine ⟨(i1.sub i4).add i3, ?_⟩
  have i5 := i1.sub i4
  simp only [Pi.sub_def] at i5
  rw [integral_add i5 i3, integral_sub i1 i4, integral_finsetSum _ fun a _ => i2 a,
    sum_eq_zero fun a _ => integral_fderiv_zero (hG a) (hGc a) _]
  ring

omit [DecidableEq ι] in
include hc in
lemma integrable_repulsion {S : ShortRange} (h : IsWave S Ψ) (i j : ι) :
    Integrable fun X => S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := by
  have h1 : Integrable fun X => ‖Ψ X‖ ^ 2 := by
    simpa using integrable_weight hc (continuous_const (y := (1 : ℝ))) h.contDiff.continuous
  refine h1.bdd_mul (c := S.bound) ?_ (ae_of_all _ fun X => ?_)
  · exact (S.boundedBy.meas.comp (continuous_eucl.comp (by fun_prop)).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact S.boundedBy.abs_le _

include hΦ h0 hc in
/-- **The energy of the trapped gas**, with the condensate taken out of the wave: what is left is the
energy of a gas without a trap, with the weight `∏ Φ²`, and a potential `q = W - ΔΦ/Φ`. -/
theorem integral_trapped_eq {S : ShortRange} (h : IsWave S Ψ) {W : Pos 3 → ℝ} (hW : Continuous W) :
    Integrable (fun X => allIn Φ X ^ 2 * ∑ i, atomDensity S (quot Φ Ψ) i X) ∧
    ∫ X, ∑ i, (atomDensity S Ψ i X + W (X i) * ‖Ψ X‖ ^ 2) =
      (∫ X, allIn Φ X ^ 2 * ∑ i, atomDensity S (quot Φ Ψ) i X) +
        ∫ X, ∑ i, (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 := by
  have hq : Continuous fun x => lapR Φ x / Φ x := (continuous_lapR hΦ).div hΦ.continuous fun x => (h0 x).ne'
  have i1 := fun i => integrable_gradAt h.contDiff hc i
  have i2 := fun i => integral_gradAt_eq hΦ h0 h.contDiff hc i
  have i3 := fun i j => integrable_repulsion hc h i j
  have i4 : ∀ i, Integrable fun X => W (X i) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_weight hc (hW.comp (continuous_apply i)) h.contDiff.continuous
  have i5 : ∀ i, Integrable fun X => lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_weight hc (hq.comp (continuous_apply i)) h.contDiff.continuous
  have i6 : ∀ i : ι, Integrable fun X => ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 := fun i =>
    integrable_finsetSum _ fun j _ => i3 i j
  have e1 : ∀ i X, allIn Φ X ^ 2 * atomDensity S (quot Φ Ψ) i X =
      allIn Φ X ^ 2 * gradAt i (quot Φ Ψ) X + ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2 :=
    fun i X => by
      rw [atomDensity, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← allIn_sq_mul_norm_quot (Ψ := Ψ) h0 X]
      ring
  have i7 : ∀ i, Integrable fun X => allIn Φ X ^ 2 * atomDensity S (quot Φ Ψ) i X := fun i => by
    simp only [e1]
    exact (i2 i).1.add (i6 i)
  have i8 : ∀ i, Integrable fun X => (W (X i) - lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2 := fun i => by
    simp only [sub_mul]
    exact (i4 i).sub (i5 i)
  have i9 : ∀ i, Integrable fun X => atomDensity S Ψ i X := fun i => (i1 i).add (i6 i)
  have i10 : ∀ i, Integrable fun X => atomDensity S Ψ i X + W (X i) * ‖Ψ X‖ ^ 2 := fun i => (i9 i).add (i4 i)
  simp only [mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => i7 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => i7 i, integral_finsetSum _ fun i _ => i8 i,
    integral_finsetSum _ fun i _ => i10 i, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_add (i9 i) (i4 i)]
  simp only [e1, sub_mul]
  rw [integral_add (i2 i).1 (i6 i), integral_sub (i4 i) (i5 i)]
  simp only [atomDensity]
  rw [integral_add (i1 i) (i6 i), (i2 i).2]
  ring

end Many

end PhyslibColdAtoms.DiluteGas
