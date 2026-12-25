/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.GrossPitaevskii

/-!
# Waves of permanent form: the identity of Jones and Roberts

## Overview

A disturbance of a uniform condensate that moves with velocity `v` along the axis `a` and keeps its
form, such as a pair of opposite vortices, a vortex ring or a grey soliton, is
`ψ(x, t) = e^{-ig n₀t/ħ} φ(x - v t eₐ)` with

  `-(ħ²/2m) Δφ + g (|φ|² - n₀) φ = -iħ v ∂ₐφ`.

Its energy relative to the uniform gas is `E = ∫ ((ħ²/2m)|∇φ|² + ½g(|φ|² - n₀)²)`. Jones and Roberts
found that this is also

  `E = (ħ²/m) ∫ |∂ₐφ|²`:

the derivative along the motion alone gives the whole energy. The reason is that the stress along `a`
has no divergence, because the force of the moving frame `-iħv ∂ₐφ` does no work on `∂ₐφ`.

## Key results

* `divergence_stress` : `∑ⱼ ∂ⱼ Sₐⱼ = 2 Re((∂ₐφ)* (-(ħ²/2m)Δφ + g(|φ|² - n₀)φ))` for every state.
* `divergence_stress_eq_zero` : it vanishes for a wave of permanent form.
* `energy_eq` : the identity.

## What is assumed

That such a wave exists, is twice continuously differentiable, and comes close enough to the uniform
gas far away that the integrals converge. Any dimension.

## References

* C. A. Jones, P. H. Roberts, *Motions in a Bose condensate: IV. Axisymmetric solitary waves*,
  J. Phys. A 15, 2599 (1982).
-/

namespace PhyslibColdAtoms.MovingWave

open MeasureTheory Finset Constants ManyAtoms GrossPitaevskii
open Complex (I)
open scoped ContDiff

variable {d : ℕ} {m g n₀ v : ℝ} {φ : Pos d → ℂ} {a : Fin d}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-- Energy density relative to the uniform gas of density `n₀`. -/
noncomputable def energyDensity (m g n₀ : ℝ) (φ : Pos d → ℂ) (x : Pos d) : ℝ :=
  ℏ ^ 2 / (2 * m) * gradSq φ x + g / 2 * (‖φ x‖ ^ 2 - n₀) ^ 2

/-- Stress `Sₐⱼ = δₐⱼ ε - (ħ²/m) Re(∂ₐφ* ∂ⱼφ)`. -/
noncomputable def stress (m g n₀ : ℝ) (φ : Pos d → ℂ) (a j : Fin d) (x : Pos d) : ℝ :=
  (if j = a then energyDensity m g n₀ φ x else 0) -
    ℏ ^ 2 / m * ⟪partialD a φ x, partialD j φ x⟫

/-- A wave that moves with velocity `v` along `a` and keeps its form. -/
def IsMovingWave (m g n₀ v : ℝ) (a : Fin d) (φ : Pos d → ℂ) : Prop :=
  ∀ x, -((ℏ ^ 2 / (2 * m) : ℝ) • lap φ x) + (g * (‖φ x‖ ^ 2 - n₀)) • φ x =
    -(I * (ℏ * v : ℝ) * partialD a φ x)

/-- Partial derivative of a real function. -/
noncomputable def partialR (j : Fin d) (F : Pos d → ℝ) (x : Pos d) : ℝ :=
  fderiv ℝ F x (Pi.single j 1)

theorem partialD_comm (hφ : ContDiff ℝ 2 φ) (a j : Fin d) (x : Pos d) :
    partialD a (partialD j φ) x = partialD j (partialD a φ) x := by
  have h1 : ∀ b : Fin d, HasFDerivAt (partialD b φ)
      ((ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ) : Pos d)).comp
        (fderiv ℝ (fderiv ℝ φ) x)) x := fun b =>
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single b (1 : ℝ) : Pos d)).hasFDerivAt.comp x
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have h2 := hφ.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  unfold partialD at h1 ⊢
  rw [(h1 j).fderiv, (h1 a).fderiv]
  exact h2 _ _

theorem contDiff_inner_partialD (hφ : ContDiff ℝ 2 φ) (a j : Fin d) :
    ContDiff ℝ 1 fun x => ⟪partialD a φ x, partialD j φ x⟫ :=
  (contDiff_partialD hφ a).inner ℝ (contDiff_partialD hφ j)

theorem partialR_inner (hφ : ContDiff ℝ 2 φ) (a j b : Fin d) (x : Pos d) :
    partialR b (fun x => ⟪partialD a φ x, partialD j φ x⟫) x =
      ⟪partialD a φ x, partialD b (partialD j φ) x⟫ + ⟪partialD b (partialD a φ) x, partialD j φ x⟫ := by
  have h := ((contDiff_partialD hφ a).differentiable one_ne_zero x).hasFDerivAt.inner ℝ
    ((contDiff_partialD hφ j).differentiable one_ne_zero x).hasFDerivAt
  rw [partialR, h.fderiv]
  rfl

theorem hasFDerivAt_normSq (hφ : ContDiff ℝ 2 φ) (x : Pos d) :
    HasFDerivAt (fun x => ‖φ x‖ ^ 2) (2 • (innerSL ℝ (φ x)).comp (fderiv ℝ φ x)) x :=
  (hφ.differentiable two_ne_zero x).hasFDerivAt.norm_sq

theorem contDiff_energyDensity (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (energyDensity m g n₀ φ) := by
  have h1 : ContDiff ℝ 1 (gradSq φ) := by
    unfold gradSq
    exact ContDiff.sum fun j _ => (contDiff_partialD hφ j).norm_sq ℝ
  have h2 : ContDiff ℝ 1 fun x => ‖φ x‖ ^ 2 := (hφ.of_le (by norm_num)).norm_sq ℝ
  unfold energyDensity
  exact (contDiff_const.mul h1).add (contDiff_const.mul ((h2.sub contDiff_const).pow 2))

theorem partialR_energyDensity (hφ : ContDiff ℝ 2 φ) (a : Fin d) (x : Pos d) :
    partialR a (energyDensity m g n₀ φ) x =
      ℏ ^ 2 / m * ∑ j, ⟪partialD j φ x, partialD a (partialD j φ) x⟫ +
        2 * (g * (‖φ x‖ ^ 2 - n₀)) * ⟪φ x, partialD a φ x⟫ := by
  have h1 : HasFDerivAt (gradSq φ)
      (∑ j, 2 • (innerSL ℝ (partialD j φ x)).comp (fderiv ℝ (partialD j φ) x)) x := by
    unfold gradSq
    exact HasFDerivAt.fun_sum fun j _ =>
      ((contDiff_partialD hφ j).differentiable one_ne_zero x).hasFDerivAt.norm_sq
  have h2 := (h1.const_mul (ℏ ^ 2 / (2 * m))).add
    ((((hasFDerivAt_normSq hφ x).sub_const n₀).pow 2).const_mul (g / 2))
  have h3 : HasFDerivAt (energyDensity m g n₀ φ) _ x := h2
  rw [partialR, h3.fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum, partialD]
  ring

/-- **Divergence of the stress**, for every state. -/
theorem divergence_stress (hφ : ContDiff ℝ 2 φ) (a : Fin d) (x : Pos d) :
    ∑ j, partialR j (stress m g n₀ φ a j) x =
      2 * ⟪partialD a φ x,
        -((ℏ ^ 2 / (2 * m) : ℝ) • lap φ x) + (g * (‖φ x‖ ^ 2 - n₀)) • φ x⟫ := by
  have e : ∀ j, partialR j (stress m g n₀ φ a j) x =
      (if j = a then partialR a (energyDensity m g n₀ φ) x else 0) -
        ℏ ^ 2 / m * (⟪partialD a φ x, partialD j (partialD j φ) x⟫ +
          ⟪partialD j (partialD a φ) x, partialD j φ x⟫) := fun j => by
    have h1 := ((contDiff_inner_partialD hφ a j).differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((contDiff_energyDensity (m := m) (g := g) (n₀ := n₀) hφ).differentiable
      one_ne_zero x).hasFDerivAt
    rw [← partialR_inner hφ]
    by_cases hj : j = a
    · subst hj
      have h3 : HasFDerivAt (stress m g n₀ φ j j) (fderiv ℝ (energyDensity m g n₀ φ) x -
          (ℏ ^ 2 / m : ℝ) • fderiv ℝ (fun x => ⟪partialD j φ x, partialD j φ x⟫) x) x := by
        refine (h2.sub (h1.const_mul (ℏ ^ 2 / m : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => ?_)
        simp only [stress, ite_true, Pi.sub_apply]
      rw [partialR, h3.fderiv]
      simp [partialR]
    · have h3 : HasFDerivAt (stress m g n₀ φ a j) (-((ℏ ^ 2 / m : ℝ) •
          fderiv ℝ (fun x => ⟪partialD a φ x, partialD j φ x⟫) x)) x := by
        refine (h1.const_mul (ℏ ^ 2 / m : ℝ)).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => ?_)
        simp only [stress, hj, ite_false, zero_sub, Pi.neg_apply]
      rw [partialR, h3.fderiv]
      simp [partialR, hj]
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, partialR_energyDensity hφ]
  have h4 : ∀ j, ⟪partialD j (partialD a φ) x, partialD j φ x⟫ =
      ⟪partialD j φ x, partialD a (partialD j φ) x⟫ := fun j => by
    rw [partialD_comm hφ j a, real_inner_comm]
  simp only [h4, mul_add, sum_add_distrib, lap, inner_add_right, inner_neg_right,
    real_inner_smul_right, inner_sum, ← mul_sum, real_inner_comm (φ x)]
  ring

/-- **For a wave of permanent form the stress has no divergence.** -/
theorem divergence_stress_eq_zero (hφ : ContDiff ℝ 2 φ) (h : IsMovingWave m g n₀ v a φ) (x : Pos d) :
    ∑ j, partialR j (stress m g n₀ φ a j) x = 0 := by
  rw [divergence_stress hφ, h x]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- **Identity of Jones and Roberts**: the energy of a wave of permanent form is `(ħ²/m) ∫ |∂ₐφ|²`,
with the derivative along its motion alone. -/
theorem energy_eq (hφ : ContDiff ℝ 2 φ) (h : IsMovingWave m g n₀ v a φ)
    (h1 : ∀ j, Integrable fun x => x a * stress m g n₀ φ a j x)
    (h2 : ∀ j, Integrable fun x => x a * partialR j (stress m g n₀ φ a j) x)
    (h3 : Integrable (energyDensity m g n₀ φ)) (h4 : Integrable fun x => ‖partialD a φ x‖ ^ 2) :
    ∫ x, energyDensity m g n₀ φ x = ℏ ^ 2 / m * ∫ x, ‖partialD a φ x‖ ^ 2 := by
  have s1 : ∀ x, stress m g n₀ φ a a x =
      energyDensity m g n₀ φ x - ℏ ^ 2 / m * ‖partialD a φ x‖ ^ 2 := fun x => by
    simp [stress, real_inner_self_eq_norm_sq]
  have i1 : Integrable (stress m g n₀ φ a a) := by
    rw [show stress m g n₀ φ a a = _ from funext s1]
    exact h3.sub (h4.const_mul _)
  have d1 : ∀ j x, DifferentiableAt ℝ (stress m g n₀ φ a j) x := fun j x => by
    have k1 := (contDiff_energyDensity (m := m) (g := g) (n₀ := n₀) hφ).differentiable one_ne_zero x
    have k2 := (contDiff_inner_partialD hφ a j).differentiable one_ne_zero x
    unfold stress
    by_cases hj : j = a
    · simp only [hj, ite_true]
      exact k1.sub (((contDiff_inner_partialD hφ a a).differentiable one_ne_zero x).const_mul _)
    · simp only [hj, ite_false]
      exact (differentiableAt_const _).sub (k2.const_mul _)
  have c1 : ∀ j x, fderiv ℝ (fun x : Pos d => x a) x (Pi.single j 1) = if j = a then 1 else 0 :=
    fun j x => by
      have : HasFDerivAt (fun x : Pos d => x a)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).hasFDerivAt
      rw [this.fderiv]
      simp [Pi.single_apply, eq_comm]
  have key : ∀ j, ∫ x, x a * partialR j (stress m g n₀ φ a j) x =
      -∫ x, (if j = a then 1 else 0) * stress m g n₀ φ a j x := fun j => by
    have k1 : Integrable fun x : Pos d =>
        fderiv ℝ (fun x : Pos d => x a) x (Pi.single j 1) * stress m g n₀ φ a j x := by
      simp only [c1]
      by_cases hj : j = a
      · subst hj; simpa using i1
      · simp [hj]
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pos d)))
      (f := fun x => x a) (g := stress m g n₀ φ a j) (v := Pi.single j 1) k1 (h2 j) (h1 j)
      (fun x _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).differentiableAt)
      (fun x _ => d1 j x)
    simp only [c1] at this
    exact this
  have s2 : ∑ j, ∫ x, x a * partialR j (stress m g n₀ φ a j) x = 0 := by
    rw [← integral_finsetSum _ fun j _ => h2 j]
    simp only [← mul_sum, divergence_stress_eq_zero hφ h, mul_zero, integral_zero]
  have s3 : ∫ x, stress m g n₀ φ a a x = 0 := by
    simp only [key, sum_neg_distrib, ite_mul, one_mul, zero_mul] at s2
    have : ∀ j, ∫ x, (if j = a then stress m g n₀ φ a j x else 0) =
        if j = a then ∫ x, stress m g n₀ φ a a x else 0 := fun j => by
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]
    simpa [this] using s2
  simp only [s1] at s3
  rw [integral_sub h3 (h4.const_mul _), integral_const_mul] at s3
  linarith

end PhyslibColdAtoms.MovingWave
