/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import PhyslibColdAtoms.Condensate.ManyAtoms

/-!
# The Gross-Pitaevskii equation, from the energy

## Overview

`ManyAtoms.tendsto_manyEnergy` gives the energy of many atoms in one state `φ`, normalised to the
number of atoms: `𝓔[φ] = ∫ ((ħ²/2m)|∇φ|² + V|φ|² + ½g|φ|⁴)`. This file derives the equations of
motion that go with it. Write `Hφ = -(ħ²/2m)Δφ + Vφ + g|φ|²φ`.

## Key results

* `hasDerivAt_gpEnergy` : `Hφ` is the gradient of the energy,
  `d/ds 𝓔[φ + sη] = 2 ∫ Re(η* Hφ)` at `s = 0`.
* `stationary_of_minimiser` : a state of lowest energy at fixed number of atoms solves
  `Hφ = μφ` at every point, with `μ = (∫ ((ħ²/2m)|∇φ|² + V|φ|² + g|φ|⁴))/N`. Neither the equation nor
  the chemical potential is put in by hand.
* `stationary_solves` : then `e^{-iμt/ħ}φ` solves the time-dependent equation.
* `number_conserved`, `energy_conserved` : solutions of `iħ∂ₜψ = Hψ` keep `∫|ψ|²` and `𝓔`.

## What is assumed

The time-dependent equation `iħ∂ₜψ = Hψ` is Hamilton's equation for the energy `𝓔`, and as such a
definition here (`IsGPSolution`). That atoms which start in one state stay in one state is not proved;
with interactions it holds only approximately. The minimiser is assumed to exist and to be twice
continuously differentiable (`DiluteGas/GroundLimit` proves both in three dimensions, for `g ≥ 0` and a
continuously differentiable trap that grows at infinity); the potential is continuous. The conservation laws are for solutions that
are twice continuously differentiable and fall off faster than `|x|⁻ᵈ`, together with the derivatives
that occur.
-/

namespace PhyslibColdAtoms.GrossPitaevskii

open MeasureTheory Filter Topology Finset Constants ManyAtoms
open Complex (I)
open scoped ContDiff

variable {d : ℕ} {m g : ℝ} {V : Pos d → ℝ} {φ η : Pos d → ℂ}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-! ## A. Derivatives -/

/-- `Δφ`. -/
noncomputable def lap (φ : Pos d → ℂ) (x : Pos d) : ℂ := ∑ a, partialD a (partialD a φ) x

/-- `Hφ = -(ħ²/2m)Δφ + Vφ + g|φ|²φ`. -/
noncomputable def gpOperator (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) (x : Pos d) : ℂ :=
  -((ℏ ^ 2 / (2 * m) : ℝ) • lap φ x) + V x • φ x + (g * ‖φ x‖ ^ 2) • φ x

theorem contDiff_partialD (h : ContDiff ℝ 2 φ) (a : Fin d) : ContDiff ℝ 1 (partialD a φ) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_partialD (h : ContDiff ℝ 1 φ) (a : Fin d) : Continuous (partialD a φ) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_partialD₂ (h : ContDiff ℝ 2 φ) (a : Fin d) : Continuous (partialD a (partialD a φ)) :=
  continuous_partialD (contDiff_partialD h a) a

theorem continuous_lap (h : ContDiff ℝ 2 φ) : Continuous (lap φ) :=
  continuous_finsetSum _ fun a _ => continuous_partialD₂ h a

theorem continuous_gpOperator (h : ContDiff ℝ 2 φ) (hV : Continuous V) :
    Continuous (gpOperator m g V φ) := by
  have h1 := continuous_lap h
  have h2 := h.continuous
  unfold gpOperator
  fun_prop

theorem partialD_add_smul {x : Pos d} (hφ : DifferentiableAt ℝ φ x) (hη : DifferentiableAt ℝ η x)
    (s : ℝ) (a : Fin d) : partialD a (φ + s • η) x = partialD a φ x + s • partialD a η x := by
  rw [partialD, (hφ.hasFDerivAt.add (hη.hasFDerivAt.const_smul s)).fderiv]
  rfl

theorem partialD_const_mul {x : Pos d} (hφ : DifferentiableAt ℝ φ x) (c : ℂ) (a : Fin d) :
    partialD a (fun x => c * φ x) x = c * partialD a φ x := by
  rw [partialD, (hφ.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem partialD_comp_support (h : HasCompactSupport η) (a : Fin d) :
    HasCompactSupport (partialD a η) :=
  h.fderiv_apply ℝ _

/-! ## B. The gradient of the energy -/

/-- `Re((ħ²/2m)∇φ*·∇η + Vφ*η + g|φ|²φ*η)`. -/
noncomputable def variation (m g : ℝ) (V : Pos d → ℝ) (φ η : Pos d → ℂ) (x : Pos d) : ℝ :=
  ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫ +
    g * (‖φ x‖ ^ 2 * ⟪φ x, η x⟫)

/-- Integration by parts moves the derivatives from `η` to `φ`. -/
theorem integral_variation (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η)
    (h1 : ∀ a, Integrable fun x => ⟪partialD a φ x, partialD a η x⟫)
    (h2 : ∀ a, Integrable fun x => ⟪partialD a (partialD a φ) x, η x⟫)
    (h3 : ∀ a, Integrable fun x => ⟪partialD a φ x, η x⟫)
    (h4 : Integrable fun x => V x * ⟪φ x, η x⟫) (h5 : Integrable fun x => ‖φ x‖ ^ 2 * ⟪φ x, η x⟫) :
    ∫ x, variation m g V φ η x = ∫ x, ⟪gpOperator m g V φ x, η x⟫ := by
  have key : ∀ a, ∫ x, ⟪partialD a φ x, partialD a η x⟫ =
      -∫ x, ⟪partialD a (partialD a φ) x, η x⟫ := fun a =>
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := innerSL ℝ (E := ℂ))
      (f := partialD a φ) (g := η) (v := Pi.single a 1) (h2 a) (h1 a) (h3 a)
      (fun x _ => (contDiff_partialD hφ a).differentiable one_ne_zero x)
      (fun x _ => hη.differentiable one_ne_zero x)
  have e : ∀ x, ⟪gpOperator m g V φ x, η x⟫ =
      ℏ ^ 2 / (2 * m) * -∑ a, ⟪partialD a (partialD a φ) x, η x⟫ + V x * ⟪φ x, η x⟫ +
        g * (‖φ x‖ ^ 2 * ⟪φ x, η x⟫) := fun x => by
    simp only [gpOperator, lap, inner_add_left, inner_neg_left, real_inner_smul_left, sum_inner]
    ring
  have i1 := (integrable_finsetSum univ fun a _ => h1 a).const_mul (ℏ ^ 2 / (2 * m) : ℝ)
  have i2 : Integrable fun x => ℏ ^ 2 / (2 * m) * -∑ a, ⟪partialD a (partialD a φ) x, η x⟫ :=
    (integrable_finsetSum univ fun a _ => h2 a).neg.const_mul _
  have s1 : Integrable fun x => ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ +
      V x * ⟪φ x, η x⟫ := i1.add h4
  have s2 : Integrable fun x => ℏ ^ 2 / (2 * m) * -∑ a, ⟪partialD a (partialD a φ) x, η x⟫ +
      V x * ⟪φ x, η x⟫ := i2.add h4
  simp only [e, variation]
  rw [integral_add s1 (h5.const_mul g), integral_add i1 h4, integral_add s2 (h5.const_mul g),
    integral_add i2 h4]
  simp only [integral_const_mul]
  rw [integral_neg, integral_finsetSum _ fun a _ => h1 a, integral_finsetSum _ fun a _ => h2 a,
    sum_congr rfl fun a _ => key a, sum_neg_distrib]

/-- States of finite energy. -/
structure FiniteEnergy (V : Pos d → ℝ) (φ : Pos d → ℂ) : Prop where
  number : Integrable fun x => ‖φ x‖ ^ 2
  kinetic : Integrable (gradSq φ)
  potential : Integrable fun x => V x * ‖φ x‖ ^ 2
  interaction : Integrable fun x => ‖φ x‖ ^ 4

theorem integral_poly {c₀ c₁ c₂ c₃ c₄ : Pos d → ℝ} (h₀ : Integrable c₀) (h₁ : Integrable c₁)
    (h₂ : Integrable c₂) (h₃ : Integrable c₃) (h₄ : Integrable c₄) (s : ℝ) :
    Integrable (fun x => c₀ x + s * c₁ x + s ^ 2 * c₂ x + s ^ 3 * c₃ x + s ^ 4 * c₄ x) ∧
      ∫ x, (c₀ x + s * c₁ x + s ^ 2 * c₂ x + s ^ 3 * c₃ x + s ^ 4 * c₄ x) =
        (∫ x, c₀ x) + s * (∫ x, c₁ x) + s ^ 2 * (∫ x, c₂ x) + s ^ 3 * (∫ x, c₃ x) + s ^ 4 * ∫ x, c₄ x := by
  have k1 := h₀.add (h₁.const_mul s)
  have k2 := k1.add (h₂.const_mul (s ^ 2))
  have k3 := k2.add (h₃.const_mul (s ^ 3))
  refine ⟨k3.add (h₄.const_mul (s ^ 4)), ?_⟩
  refine (integral_add k3 (h₄.const_mul (s ^ 4))).trans ?_
  rw [integral_add' k2 (h₃.const_mul (s ^ 3)), integral_add' k1 (h₂.const_mul (s ^ 2)),
    integral_add' h₀ (h₁.const_mul s)]
  simp only [integral_const_mul]

section Expansion

variable (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V)
  (hf : FiniteEnergy V φ)

include hc in
/-- Everything with a factor `η` is integrable. -/
theorem integrable_of_test {F : Pos d → ℝ} (hF : Continuous F) (h0 : ∀ x, x ∉ tsupport η → F x = 0) :
    Integrable F :=
  hF.integrable_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) (isClosed_tsupport _)))

theorem eta_zero {x : Pos d} (hx : x ∉ tsupport η) : η x = 0 := image_eq_zero_of_notMem_tsupport hx

theorem partialD_eta_zero {x : Pos d} (hx : x ∉ tsupport η) (a : Fin d) : partialD a η x = 0 := by
  rw [partialD, fderiv_of_notMem_tsupport ℝ hx]
  rfl

include hφ hη hc hf in
/-- The number of atoms along `φ + sη`. -/
theorem number_add (s : ℝ) :
    ∫ x, ‖(φ + s • η) x‖ ^ 2 =
      (∫ x, ‖φ x‖ ^ 2) + s * (∫ x, 2 * ⟪φ x, η x⟫) + s ^ 2 * ∫ x, ‖η x‖ ^ 2 := by
  have h1 := hφ.continuous
  have h2 := hη.continuous
  have i1 : Integrable fun x => 2 * ⟪φ x, η x⟫ :=
    integrable_of_test hc (by fun_prop) fun x hx => by simp [eta_zero hx]
  have i2 : Integrable fun x => ‖η x‖ ^ 2 :=
    integrable_of_test hc (by fun_prop) fun x hx => by simp [eta_zero hx]
  have h := (integral_poly hf.number i1 i2 (integrable_zero _ _ _) (integrable_zero _ _ _) s).2
  simp only [Pi.zero_apply, mul_zero, add_zero, integral_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

include hφ hη hc hV hf in
/-- The energy along `φ + sη` is a polynomial in `s`. Its kinetic and potential part and its
interaction part are listed separately, because they scale differently with the number of atoms. -/
theorem energy_add :
    (∃ p₂ : ℝ, ∀ s : ℝ, oneBody m V (φ + s • η) = oneBody m V φ +
      s * (2 * ∫ x, (ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫)) +
        s ^ 2 * p₂) ∧
    (∃ q₂ q₃ q₄ : ℝ, ∀ s : ℝ, ∫ x, ‖(φ + s • η) x‖ ^ 4 = (∫ x, ‖φ x‖ ^ 4) +
      s * (4 * ∫ x, ‖φ x‖ ^ 2 * ⟪φ x, η x⟫) + s ^ 2 * q₂ + s ^ 3 * q₃ + s ^ 4 * q₄) ∧
    ∀ s : ℝ, FiniteEnergy V (φ + s • η) := by
  have h1 := hφ.continuous
  have h2 := hη.continuous
  have h3 := fun a => continuous_partialD hφ a
  have h4 := fun a => continuous_partialD hη a
  have T := fun (F : Pos d → ℝ) => integrable_of_test (F := F) hc
  -- pointwise expansions
  have eK : ∀ (s : ℝ) x, gradSq (φ + s • η) x = gradSq φ x +
      s * (2 * ∑ a, ⟪partialD a φ x, partialD a η x⟫) + s ^ 2 * gradSq η x + s ^ 3 * 0 + s ^ 4 * 0 := by
    intro s x
    simp only [gradSq, partialD_add_smul (hφ.differentiable one_ne_zero x)
      (hη.differentiable one_ne_zero x), norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, sum_add_distrib, mul_sum]
    simp only [mul_zero, add_zero, mul_left_comm s 2]
  have eN : ∀ (s : ℝ) x, ‖(φ + s • η) x‖ ^ 2 = ‖φ x‖ ^ 2 + s * (2 * ⟪φ x, η x⟫) + s ^ 2 * ‖η x‖ ^ 2 := by
    intro s x
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have eV : ∀ (s : ℝ) x, V x * ‖(φ + s • η) x‖ ^ 2 = V x * ‖φ x‖ ^ 2 +
      s * (2 * (V x * ⟪φ x, η x⟫)) + s ^ 2 * (V x * ‖η x‖ ^ 2) + s ^ 3 * 0 + s ^ 4 * 0 := by
    intro s x; rw [eN]; ring
  have eI : ∀ (s : ℝ) x, ‖(φ + s • η) x‖ ^ 4 = ‖φ x‖ ^ 4 + s * (4 * (‖φ x‖ ^ 2 * ⟪φ x, η x⟫)) +
      s ^ 2 * (4 * ⟪φ x, η x⟫ ^ 2 + 2 * ‖φ x‖ ^ 2 * ‖η x‖ ^ 2) + s ^ 3 * (4 * ⟪φ x, η x⟫ * ‖η x‖ ^ 2) +
        s ^ 4 * ‖η x‖ ^ 4 := by
    intro s x
    rw [show ‖(φ + s • η) x‖ ^ 4 = (‖(φ + s • η) x‖ ^ 2) ^ 2 by ring, eN]
    ring
  -- integrability of the coefficients
  have k1 : Integrable fun x => 2 * ∑ a, ⟪partialD a φ x, partialD a η x⟫ :=
    T _ (by fun_prop) fun x hx => by simp [partialD_eta_zero hx]
  have k2 : Integrable (gradSq η) :=
    T _ (by unfold gradSq; fun_prop) fun x hx => by simp [gradSq, partialD_eta_zero hx]
  have v1 : Integrable fun x => 2 * (V x * ⟪φ x, η x⟫) :=
    T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have v2 : Integrable fun x => V x * ‖η x‖ ^ 2 := T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have i1 : Integrable fun x => 4 * (‖φ x‖ ^ 2 * ⟪φ x, η x⟫) :=
    T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have i2 : Integrable fun x => 4 * ⟪φ x, η x⟫ ^ 2 + 2 * ‖φ x‖ ^ 2 * ‖η x‖ ^ 2 :=
    T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have i3 : Integrable fun x => 4 * ⟪φ x, η x⟫ * ‖η x‖ ^ 2 :=
    T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have i4 : Integrable fun x => ‖η x‖ ^ 4 := T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have n1 : Integrable fun x => 2 * ⟪φ x, η x⟫ := T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have n2 : Integrable fun x => ‖η x‖ ^ 2 := T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have z : Integrable fun _ : Pos d => (0 : ℝ) := integrable_zero _ _ _
  have hK := fun s => integral_poly hf.kinetic k1 k2 z z s
  have hP := fun s => integral_poly hf.potential v1 v2 z z s
  have hI := fun s => integral_poly hf.interaction i1 i2 i3 i4 s
  have hN := fun s => integral_poly hf.number n1 n2 z z s
  refine ⟨⟨oneBody m V η, fun s => ?_⟩, ⟨∫ x, (4 * ⟪φ x, η x⟫ ^ 2 + 2 * ‖φ x‖ ^ 2 * ‖η x‖ ^ 2),
    ∫ x, 4 * ⟪φ x, η x⟫ * ‖η x‖ ^ 2, ∫ x, ‖η x‖ ^ 4, fun s => ?_⟩, fun s => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [integral_add ((k1.const_mul (1 / 2)).const_mul (ℏ ^ 2 / (2 * m) : ℝ) |>.congr
        (Eventually.of_forall fun x => by simp only; ring))
      ((v1.const_mul (1 / 2)).congr (Eventually.of_forall fun x => by simp only; ring)),
      integral_const_mul]
    simp only [oneBody, eK, eV, (hK s).2, (hP s).2, integral_const_mul, integral_zero]
    ring
  · simp only [eI]
    rw [(hI s).2, integral_const_mul]
  · refine (hN s).1.congr (Eventually.of_forall fun x => ?_)
    simp only [eN]; ring
  · exact (hK s).1.congr (Eventually.of_forall fun x => (eK s x).symm)
  · exact (hP s).1.congr (Eventually.of_forall fun x => (eV s x).symm)
  · exact (hI s).1.congr (Eventually.of_forall fun x => (eI s x).symm)

end Expansion

section Gradient

variable (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V)

include hφ hη hc hV in
/-- The first-order change of the energy, after integration by parts. -/
theorem integral_test :
    (∫ x, (ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫)) +
      g * ∫ x, ‖φ x‖ ^ 2 * ⟪φ x, η x⟫ = ∫ x, ⟪gpOperator m g V φ x, η x⟫ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h1 := hφ.continuous
  have h2 := hη.continuous
  have h3 := fun a => continuous_partialD hφ1 a
  have h4 := fun a => continuous_partialD hη a
  have h5 := fun a => continuous_partialD₂ hφ a
  have T := fun (F : Pos d → ℝ) => integrable_of_test (F := F) hc
  have j1 : ∀ a, Integrable fun x => ⟪partialD a φ x, partialD a η x⟫ := fun a =>
    T _ ((h3 a).inner (h4 a)) fun x hx => by simp [partialD_eta_zero hx]
  have j2 : ∀ a, Integrable fun x => ⟪partialD a (partialD a φ) x, η x⟫ := fun a =>
    T _ ((h5 a).inner h2) fun x hx => by simp [eta_zero hx]
  have j3 : ∀ a, Integrable fun x => ⟪partialD a φ x, η x⟫ := fun a =>
    T _ ((h3 a).inner h2) fun x hx => by simp [eta_zero hx]
  have j4 : Integrable fun x => V x * ⟪φ x, η x⟫ := T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  have j5 : Integrable fun x => ‖φ x‖ ^ 2 * ⟪φ x, η x⟫ :=
    T _ (by fun_prop) fun x hx => by simp [eta_zero hx]
  rw [← integral_variation hφ hη j1 j2 j3 j4 j5, ← integral_const_mul]
  exact (integral_add (((integrable_finsetSum univ fun a _ => j1 a).const_mul _).add j4)
    (j5.const_mul g)).symm

include hφ hη hc hV in
/-- **`Hφ` is the gradient of the energy**: `d/ds 𝓔[φ + sη] = 2 ∫ Re(η* Hφ)` at `s = 0`, for every
smooth `η` that vanishes far out. -/
theorem hasDerivAt_gpEnergy (hf : FiniteEnergy V φ) :
    HasDerivAt (fun s : ℝ => gpEnergy m g V (φ + s • η)) (2 * ∫ x, ⟪gpOperator m g V φ x, η x⟫) 0 := by
  obtain ⟨⟨p₂, hp⟩, ⟨q₂, q₃, q₄, hq⟩, -⟩ :=
    energy_add (m := m) (hφ.of_le (by norm_num)) hη hc hV hf
  rw [← integral_test hφ hη hc hV]
  simp only [gpEnergy, hp, hq]
  set A := ∫ x, (ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫)
  set B := ∫ x, ‖φ x‖ ^ 2 * ⟪φ x, η x⟫
  have hs := hasDerivAt_id (0 : ℝ)
  have h := (((hs.mul_const (2 * A)).const_add (oneBody m V φ)).add ((hs.pow 2).mul_const p₂)).add
    (((((((hs.mul_const (4 * B)).const_add (∫ x, ‖φ x‖ ^ 4)).add ((hs.pow 2).mul_const q₂)).add
      ((hs.pow 3).mul_const q₃)).add ((hs.pow 4).mul_const q₄))).const_mul (g / 2))
  refine h.congr_deriv ?_
  simp
  ring

/-! ## C. The stationary equation -/

/-- `φ` has the lowest energy among all states with the same number of atoms. -/
def IsMinimiser (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : Prop :=
  ∀ χ : Pos d → ℂ, ContDiff ℝ 1 χ → FiniteEnergy V χ → ∫ x, ‖χ x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 →
    gpEnergy m g V φ ≤ gpEnergy m g V χ

/-- The chemical potential, `(∫ ((ħ²/2m)|∇φ|² + V|φ|² + g|φ|⁴))/N`. -/
noncomputable def chemicalPotential (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : ℝ :=
  (oneBody m V φ + g * ∫ x, ‖φ x‖ ^ 4) / ∫ x, ‖φ x‖ ^ 2

/-- Changing the number of atoms by a factor `c²`. -/
theorem rescale (hφ : ContDiff ℝ 1 φ) (hf : FiniteEnergy V φ) (c : ℝ) :
    ContDiff ℝ 1 (c • φ) ∧ FiniteEnergy V (c • φ) ∧
      ∫ x, ‖(c • φ) x‖ ^ 2 = c ^ 2 * ∫ x, ‖φ x‖ ^ 2 ∧
      gpEnergy m g V (c • φ) = c ^ 2 * oneBody m V φ + c ^ 4 * (g / 2 * ∫ x, ‖φ x‖ ^ 4) := by
  have h2 : ∀ x, ‖(c • φ) x‖ ^ 2 = c ^ 2 * ‖φ x‖ ^ 2 := fun x => by
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : ∀ x, ‖(c • φ) x‖ ^ 4 = c ^ 4 * ‖φ x‖ ^ 4 := fun x => by
    rw [show ‖(c • φ) x‖ ^ 4 = (‖(c • φ) x‖ ^ 2) ^ 2 by ring, h2]; ring
  have hk : ∀ x, gradSq (c • φ) x = c ^ 2 * gradSq φ x := fun x => by
    simp only [gradSq, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [partialD, ((hφ.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv]
    change ‖c • partialD a φ x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨contDiff_const.smul hφ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [h2] using hf.number.const_mul _
  · rw [show gradSq (c • φ) = fun x => c ^ 2 * gradSq φ x from funext hk]
    exact hf.kinetic.const_mul _
  · simpa only [h2, mul_left_comm (V _)] using hf.potential.const_mul (c ^ 2)
  · simpa only [h4] using hf.interaction.const_mul _
  · simp only [h2, integral_const_mul]
  · simp only [gpEnergy, oneBody, h2, h4, hk, mul_left_comm (V _), integral_const_mul]
    ring

include hφ hη hc hV in
/-- At a minimiser the gradient of the energy is `μ` times that of the number of atoms. -/
theorem weak_equation (hf : FiniteEnergy V φ) (hN : 0 < ∫ x, ‖φ x‖ ^ 2) (hmin : IsMinimiser m g V φ) :
    ∫ x, ⟪gpOperator m g V φ x, η x⟫ = chemicalPotential m g V φ * ∫ x, ⟪φ x, η x⟫ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨⟨p₂, hp⟩, ⟨q₂, q₃, q₄, hq⟩, hfin⟩ := energy_add (m := m) hφ1 hη hc hV hf
  have hn := number_add hφ1 hη hc hf
  have hgrad := integral_test (m := m) (g := g) hφ hη hc hV
  rw [integral_const_mul] at hn
  set N := ∫ x, ‖φ x‖ ^ 2
  set P := oneBody m V φ with hPdef
  set Q := ∫ x, ‖φ x‖ ^ 4 with hQdef
  set A := ∫ x, (ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫)
  set B := ∫ x, ‖φ x‖ ^ 2 * ⟪φ x, η x⟫
  set C := ∫ x, ⟪φ x, η x⟫
  set D := ∫ x, ‖η x‖ ^ 2
  -- compare with `φ + sη`, rescaled to `N` atoms, and clear the denominator
  let M : ℝ → ℝ := fun s => N + s * (2 * C) + s ^ 2 * D
  let F : ℝ → ℝ := fun s => N * M s * (P + s * (2 * A) + s ^ 2 * p₂) +
    N ^ 2 * (g / 2 * (Q + s * (4 * B) + s ^ 2 * q₂ + s ^ 3 * q₃ + s ^ 4 * q₄)) -
      (P + g / 2 * Q) * M s ^ 2
  have hM : Continuous M := by fun_prop
  have hmin' : IsLocalMin F 0 := by
    have h0 : F 0 = 0 := by simp only [F, M]; ring
    have hpos : ∀ᶠ s in 𝓝 0, 0 < M s :=
      hM.continuousAt.eventually (lt_mem_nhds (by simpa [M] using hN))
    filter_upwards [hpos] with s hs
    rw [h0]
    have hcd : ContDiff ℝ 1 (φ + s • η) := hφ1.add (contDiff_const.smul hη)
    obtain ⟨c1, c2, c3, c4⟩ := rescale (m := m) (g := g) hcd (hfin s) √(N / M s)
    have hsq : √(N / M s) ^ 2 = N / M s := Real.sq_sqrt (div_pos hN hs).le
    have hn' : ∫ x, ‖(φ + s • η) x‖ ^ 2 = M s := hn s
    rw [hn', hsq, div_mul_cancel₀ _ hs.ne'] at c3
    have h := hmin _ c1 c2 c3
    rw [c4, show √(N / M s) ^ 4 = (√(N / M s) ^ 2) ^ 2 by ring, hsq, hp, hq] at h
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (M s))
    have e : (N / M s * (P + s * (2 * A) + s ^ 2 * p₂) + (N / M s) ^ 2 *
        (g / 2 * (Q + s * (4 * B) + s ^ 2 * q₂ + s ^ 3 * q₃ + s ^ 4 * q₄))) * M s ^ 2 =
        N * M s * (P + s * (2 * A) + s ^ 2 * p₂) +
          N ^ 2 * (g / 2 * (Q + s * (4 * B) + s ^ 2 * q₂ + s ^ 3 * q₃ + s ^ 4 * q₄)) := by
      have := hs.ne'
      field_simp
    rw [e] at h2
    simp only [gpEnergy, ← hPdef, ← hQdef] at h2
    simp only [F]
    linarith
  have hs := hasDerivAt_id (0 : ℝ)
  have hMd : HasDerivAt M (2 * C) 0 := by
    refine (((hs.mul_const (2 * C)).const_add N).add ((hs.pow 2).mul_const D)).congr_deriv ?_
    simp
  have hPd : HasDerivAt (fun s : ℝ => P + s * (2 * A) + s ^ 2 * p₂) (2 * A) 0 := by
    refine (((hs.mul_const (2 * A)).const_add P).add ((hs.pow 2).mul_const p₂)).congr_deriv ?_
    simp
  have hQd : HasDerivAt (fun s : ℝ => Q + s * (4 * B) + s ^ 2 * q₂ + s ^ 3 * q₃ + s ^ 4 * q₄) (4 * B) 0 := by
    refine (((((hs.mul_const (4 * B)).const_add Q).add ((hs.pow 2).mul_const q₂)).add
      ((hs.pow 3).mul_const q₃)).add ((hs.pow 4).mul_const q₄)).congr_deriv ?_
    simp
  have hFd : HasDerivAt F (N ^ 2 * (2 * A + 2 * (g * B)) - 2 * N * C * (P + g * Q)) 0 := by
    refine ((((hMd.const_mul N).mul hPd).add ((hQd.const_mul (g / 2)).const_mul (N ^ 2))).sub
      ((hMd.pow 2).const_mul (P + g / 2 * Q))).congr_deriv ?_
    simp [M]
    ring
  have h0 := hmin'.hasDerivAt_eq_zero hFd
  rw [← hgrad, chemicalPotential, ← hPdef, ← hQdef, div_mul_eq_mul_div, eq_div_iff hN.ne']
  have h1 : (2 * N) * ((A + g * B) * N - (P + g * Q) * C) = 0 := by linear_combination h0
  have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  linarith

end Gradient

/-- **The Gross-Pitaevskii equation from the energy.** A twice differentiable state of lowest energy
at fixed number of atoms solves `-(ħ²/2m)Δφ + Vφ + g|φ|²φ = μφ` everywhere, for either sign of `g`. -/
theorem stationary_of_minimiser (hφ : ContDiff ℝ 2 φ) (hV : Continuous V) (hf : FiniteEnergy V φ)
    (hN : 0 < ∫ x, ‖φ x‖ ^ 2) (hmin : IsMinimiser m g V φ) (x : Pos d) :
    gpOperator m g V φ x = chemicalPotential m g V φ • φ x := by
  set μ := chemicalPotential m g V φ
  have hcont : Continuous fun x => gpOperator m g V φ x - μ • φ x :=
    (continuous_gpOperator hφ hV).sub (hφ.continuous.const_smul μ)
  have key : ∀ c : ℂ, ∀ x, ⟪gpOperator m g V φ x - μ • φ x, c⟫ = 0 := by
    intro c
    have hc1 : Continuous fun x => ⟪gpOperator m g V φ x - μ • φ x, c⟫ := hcont.inner continuous_const
    have hae : ∀ᵐ x, ⟪gpOperator m g V φ x - μ • φ x, c⟫ = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc1.locallyIntegrable fun u hu hsu => ?_
      let η : Pos d → ℂ := fun x => u x • c
      have hη : ContDiff ℝ 1 η := (hu.of_le (by simp)).smul contDiff_const
      have hcη : HasCompactSupport η := hsu.smul_right
      have h := weak_equation hφ hη hcη hV hf hN hmin
      have i1 : Integrable fun x => ⟪gpOperator m g V φ x, η x⟫ :=
        integrable_of_test hcη
          ((continuous_gpOperator hφ hV).inner hη.continuous) fun x hx => by simp [eta_zero hx]
      have i2 : Integrable fun x => ⟪φ x, η x⟫ :=
        integrable_of_test hcη
          (hφ.continuous.inner hη.continuous) fun x hx => by simp [eta_zero hx]
      rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub i1 (i2.const_mul μ)] at h
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [η, smul_eq_mul, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
      ring
    exact fun x => congrFun ((hc1.ae_eq_iff_eq volume continuous_const).1 hae) x
  have h := key (gpOperator m g V φ x - μ • φ x) x
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h)

/-! ## D. The time-dependent equation -/

/-- `B(x) = (1 + |x|)⁻ʳ`, integrable for `r > d`. -/
noncomputable def falloff (r : ℝ) (x : Pos d) : ℝ := (1 + ‖x‖) ^ (-r)

theorem falloff_nonneg (r : ℝ) (x : Pos d) : 0 ≤ falloff r x := by unfold falloff; positivity

theorem falloff_le_one {r : ℝ} (hr : (d : ℝ) < r) (x : Pos d) : falloff r x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
    (by linarith [d.cast_nonneg (α := ℝ)])

theorem integrable_falloff {r : ℝ} (hr : (d : ℝ) < r) : Integrable (falloff r : Pos d → ℝ) :=
  integrable_one_add_norm (by simpa using hr)

/-- A solution of `iħ∂ₜψ = -(ħ²/2m)Δψ + Vψ + g|ψ|²ψ` that is twice continuously differentiable and,
near each time, falls off faster than `|x|⁻ᵈ` together with `∂ₐψ`, `∂ₐ²ψ`, `∂ₜψ` and `∂ₜ∂ₐψ`. -/
structure IsGPSolution (m g : ℝ) (V : Pos d → ℝ) (ψ : ℝ → Pos d → ℂ) : Prop where
  smooth : ContDiff ℝ 2 fun z : ℝ × Pos d => ψ z.1 z.2
  eqn : ∀ t x, I * ℏ * deriv (fun s => ψ s x) t = gpOperator m g V (ψ t) x
  decay : ∀ t, ∃ C r : ℝ, d < r ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖ψ s x‖ ≤ C * falloff r x ∧
    ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧ ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧
      ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
        ‖deriv (fun s => partialD a (ψ s) x) s‖ ≤ C * falloff r x

theorem partialD_slice {Φ : ℝ × Pos d → ℂ} {Φ' : ℝ × Pos d →L[ℝ] ℂ} {t : ℝ} {x : Pos d}
    (h : HasFDerivAt Φ Φ' (t, x)) (a : Fin d) :
    partialD a (fun y => Φ (t, y)) x = Φ' (0, Pi.single a 1) := by
  have h1 : HasFDerivAt (fun y => Φ (t, y)) (Φ'.comp ((0 : Pos d →L[ℝ] ℝ).prod (.id ℝ (Pos d)))) x :=
    h.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [partialD, h1.fderiv]
  rfl

theorem hasDerivAt_slice {Φ : ℝ × Pos d → ℂ} {Φ' : ℝ × Pos d →L[ℝ] ℂ} {t : ℝ} {x : Pos d}
    (h : HasFDerivAt Φ Φ' (t, x)) : HasDerivAt (fun s => Φ (s, x)) (Φ' (1, 0)) t :=
  h.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

section Smooth

variable {ψ : ℝ → Pos d → ℂ} (h : ContDiff ℝ 2 fun z : ℝ × Pos d => ψ z.1 z.2)

include h

theorem contDiff_slice (t : ℝ) : ContDiff ℝ 2 (ψ t) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem partialD_eq (t : ℝ) (x : Pos d) (a : Fin d) :
    partialD a (ψ t) x = fderiv ℝ (fun z : ℝ × Pos d => ψ z.1 z.2) (t, x) (0, Pi.single a 1) :=
  partialD_slice (h.differentiable two_ne_zero (t, x)).hasFDerivAt a

theorem hasDerivAt_time (t : ℝ) (x : Pos d) :
    HasDerivAt (fun s => ψ s x) (fderiv ℝ (fun z : ℝ × Pos d => ψ z.1 z.2) (t, x) (1, 0)) t :=
  hasDerivAt_slice (h.differentiable two_ne_zero (t, x)).hasFDerivAt

/-- `∂ₜψ` is once more differentiable. -/
theorem contDiff_deriv (t : ℝ) : ContDiff ℝ 1 fun x => deriv (fun s => ψ s x) t := by
  have h1 : (fun x => deriv (fun s => ψ s x) t) =
      fun x => fderiv ℝ (fun z : ℝ × Pos d => ψ z.1 z.2) (t, x) (1, 0) :=
    funext fun x => (hasDerivAt_time h t x).deriv
  rw [h1]
  exact ((h.fderiv_right (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
    contDiff_const

/-- Time and space derivatives commute. -/
theorem hasDerivAt_partialD (t : ℝ) (x : Pos d) (a : Fin d) :
    HasDerivAt (fun s => partialD a (ψ s) x) (partialD a (fun y => deriv (fun s => ψ s y) t) x) t := by
  set Ψ : ℝ × Pos d → ℂ := fun z => ψ z.1 z.2 with hΨ
  have h2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (t, x)) (t, x) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x)).hasFDerivAt
  have h3 : ∀ v : ℝ × Pos d, HasFDerivAt (fun z => fderiv ℝ Ψ z v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ Ψ) (t, x))) (t, x) := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (t, x) h2
  have h5 : (fun y => deriv (fun s => ψ s y) t) = fun y => fderiv ℝ Ψ (t, y) (1, 0) :=
    funext fun y => (hasDerivAt_time h t y).deriv
  have h6 : (fun s => partialD a (ψ s) x) = fun s => fderiv ℝ Ψ (s, x) (0, Pi.single a 1) :=
    funext fun s => partialD_eq h s x a
  have hsymm : fderiv ℝ (fderiv ℝ Ψ) (t, x) (1, 0) (0, Pi.single a 1) =
      fderiv ℝ (fderiv ℝ Ψ) (t, x) (0, Pi.single a 1) (1, 0) :=
    (h.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) _ _
  have h7 := hasDerivAt_slice (h3 (0, Pi.single a 1))
  have h8 := partialD_slice (h3 (1, 0)) a
  rw [h6, h5, h8]
  exact h7.congr_deriv hsymm

end Smooth

section Conservation

variable {ψ : ℝ → Pos d → ℂ} (h : IsGPSolution m g V ψ)

include h

/-- `Vψ` falls off as well, by the equation itself. -/
theorem potential_decay (t : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ d < r ∧ ∀ᶠ s in 𝓝 t, ∀ x,
    ‖ψ s x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧
      ‖V x • ψ s x‖ ≤ C * falloff r x ∧ ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧
        ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
          ‖partialD a (fun y => deriv (fun s => ψ s y) s) x‖ ≤ C * falloff r x := by
  obtain ⟨C, r, hr, hC⟩ := h.decay t
  have hC0 : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hC.exists
    have h1 := (norm_nonneg _).trans (hs 0).1
    have h2 : (falloff r (0 : Pos d)) = 1 := by simp [falloff]
    rwa [h2, mul_one] at h1
  set K := ℏ * C + |ℏ ^ 2 / (2 * m)| * (d * C) + |g| * C ^ 2 * C with hK
  have hh : (0 : ℝ) ≤ ℏ := ℏ_pos.le
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + K, r, by positivity, hr, ?_⟩
  filter_upwards [hC] with s hs x
  have hB := falloff_nonneg r x
  have hB1 := falloff_le_one hr x
  have mono : ∀ {y : ℝ}, y ≤ C * falloff r x → y ≤ (C + K) * falloff r x := fun hy =>
    hy.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  obtain ⟨h1, h2, h3⟩ := hs x
  refine ⟨mono h1, mono h2, ?_, fun a => ⟨mono (h3 a).1, mono (h3 a).2.1, ?_⟩⟩
  · have e : V x • ψ s x = I * ℏ * deriv (fun s => ψ s x) s + (ℏ ^ 2 / (2 * m) : ℝ) • lap (ψ s) x -
        (g * ‖ψ s x‖ ^ 2) • ψ s x := by
      rw [h.eqn s x, gpOperator]; abel
    have n1 : ‖I * ℏ * deriv (fun s => ψ s x) s‖ ≤ ℏ * C * falloff r x := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hh
    have n2 : ‖(ℏ ^ 2 / (2 * m) : ℝ) • lap (ψ s) x‖ ≤ |ℏ ^ 2 / (2 * m)| * (d * C) * falloff r x := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
      refine (sum_le_sum fun a _ => (h3 a).2.1).trans_eq ?_
      simp [mul_assoc]
    have n3 : ‖(g * ‖ψ s x‖ ^ 2) • ψ s x‖ ≤ |g| * C ^ 2 * C * falloff r x := by
      have h4 : ‖ψ s x‖ ≤ C := h1.trans (mul_le_of_le_one_right hC0 hB1)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ s x‖), mul_assoc (|g| * C ^ 2)]
      gcongr
    rw [e]
    calc _ ≤ ‖I * ℏ * deriv (fun s => ψ s x) s‖ + ‖(ℏ ^ 2 / (2 * m) : ℝ) • lap (ψ s) x‖ +
          ‖(g * ‖ψ s x‖ ^ 2) • ψ s x‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ K * falloff r x := by rw [hK]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB
  · rw [← (hasDerivAt_partialD h.smooth s x a).deriv]
    exact mono (h3 a).2.2

omit h in
/-- Products of two functions that fall off are integrable. -/
theorem integrable_of_decay {C r : ℝ} (hC : 0 ≤ C) (hr : d < r) {u v : Pos d → ℂ} (hu : Continuous u)
    (hv : Continuous v) (h1 : ∀ x, ‖u x‖ ≤ C * falloff r x) (h2 : ∀ x, ‖v x‖ ≤ C * falloff r x) :
    Integrable (fun x => ⟪u x, v x⟫) ∧ ∀ x, |⟪u x, v x⟫| ≤ C ^ 2 * falloff r x := by
  have h3 : ∀ x, |⟪u x, v x⟫| ≤ C ^ 2 * falloff r x := fun x => by
    have hB := falloff_nonneg r x
    calc _ ≤ ‖u x‖ * ‖v x‖ := abs_real_inner_le_norm _ _
      _ ≤ (C * falloff r x) * (C * falloff r x) := by gcongr; exacts [h1 x, h2 x]
      _ = C ^ 2 * (falloff r x * falloff r x) := by ring
      _ ≤ C ^ 2 * (falloff r x * 1) := by gcongr; exact falloff_le_one hr x
      _ = _ := by ring
  exact ⟨((integrable_falloff hr).const_mul (C ^ 2)).mono' (hu.inner hv).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using h3 x), h3⟩

/-- For a solution, `∫ Re((Hψ)*η)` may be computed by parts for any `η` that falls off like `ψ`. -/
theorem integral_variation_solution (hV : Continuous V) (t : ℝ) {C r : ℝ} (hC : 0 ≤ C) (hr : d < r)
    (hd : ∀ x, ‖ψ t x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) t‖ ≤ C * falloff r x ∧
      ‖V x • ψ t x‖ ≤ C * falloff r x ∧ ∀ a, ‖partialD a (ψ t) x‖ ≤ C * falloff r x ∧
        ‖partialD a (partialD a (ψ t)) x‖ ≤ C * falloff r x ∧
          ‖partialD a (fun y => deriv (fun s => ψ s y) t) x‖ ≤ C * falloff r x)
    {η : Pos d → ℂ} (hη : ContDiff ℝ 1 η) (h1 : ∀ x, ‖η x‖ ≤ C * falloff r x)
    (h2 : ∀ a x, ‖partialD a η x‖ ≤ C * falloff r x) :
    ∫ x, variation m g V (ψ t) η x = ∫ x, ⟪gpOperator m g V (ψ t) x, η x⟫ := by
  have hs := contDiff_slice h.smooth t
  have hs1 : ContDiff ℝ 1 (ψ t) := hs.of_le (by norm_num)
  have hc := hs.continuous
  have j := (integrable_of_decay hC hr hc hη.continuous (fun x => (hd x).1) h1).1
  refine integral_variation hs hη
    (fun a => (integrable_of_decay hC hr (continuous_partialD hs1 a) (continuous_partialD hη a)
      (fun x => ((hd x).2.2.2 a).1) (h2 a)).1)
    (fun a => (integrable_of_decay hC hr (continuous_partialD₂ hs a) hη.continuous
      (fun x => ((hd x).2.2.2 a).2.1) h1).1)
    (fun a => (integrable_of_decay hC hr (continuous_partialD hs1 a) hη.continuous
      (fun x => ((hd x).2.2.2 a).1) h1).1) ?_ ?_
  · refine ((integrable_of_decay (u := fun x => V x • ψ t x) hC hr (hV.smul hc) hη.continuous
      (fun x => (hd x).2.2.1) h1).1).congr (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_left]
  · refine j.bdd_mul (c := C ^ 2) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((hd x).1.trans (mul_le_of_le_one_right hC (falloff_le_one hr x))) 2

/-- The equation, with the time derivative alone on one side of an inner product. -/
theorem inner_eqn (t : ℝ) (x : Pos d) (z : ℂ) :
    ⟪gpOperator m g V (ψ t) x, z⟫ = ℏ * ⟪I * deriv (fun s => ψ s x) t, z⟫ := by
  rw [← h.eqn t x, ← real_inner_smul_left, Complex.real_smul]
  congr 1
  ring

/-- **The number of atoms is conserved.** -/
theorem number_conserved (hV : Continuous V) (t₁ t₂ : ℝ) :
    ∫ x, ‖ψ t₁ x‖ ^ 2 = ∫ x, ‖ψ t₂ x‖ ^ 2 := by
  have hh := ℏ_pos
  refine is_const_of_deriv_eq_zero (f := fun t => ∫ x, ‖ψ t x‖ ^ 2) ?_ ?_ t₁ t₂
  all_goals
    have key : ∀ t, HasDerivAt (fun t => ∫ x, ‖ψ t x‖ ^ 2) 0 t := by
      intro t
      obtain ⟨C, r, hC, hr, hev⟩ := potential_decay h t
      have hd := hev.self_of_nhds
      have hs := contDiff_slice h.smooth t
      have hs1 : ContDiff ℝ 1 (ψ t) := hs.of_le (by norm_num)
      have ht := contDiff_deriv h.smooth t
      have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := {s | ∀ x,
          ‖ψ s x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x})
        (F := fun t x => ‖ψ t x‖ ^ 2) (F' := fun t x => 2 * ⟪ψ t x, deriv (fun s => ψ s x) t⟫)
        (x₀ := t) (bound := fun x => 2 * (C ^ 2 * falloff r x))
        (hev.mono fun s hs x => ⟨(hs x).1, (hs x).2.1⟩)
        (Eventually.of_forall fun s =>
          ((contDiff_slice h.smooth s).continuous.norm.pow 2).aestronglyMeasurable)
        (by simpa only [real_inner_self_eq_norm_sq] using
          (integrable_of_decay hC hr hs.continuous hs.continuous (fun x => (hd x).1) fun x => (hd x).1).1)
        ((hs.continuous.inner ht.continuous).const_mul 2 |>.aestronglyMeasurable)
        (Eventually.of_forall fun x s hsx => by
          have hB := falloff_nonneg r x
          rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          calc _ ≤ ‖ψ s x‖ * ‖deriv (fun s => ψ s x) s‖ := abs_real_inner_le_norm _ _
            _ ≤ (C * falloff r x) * (C * falloff r x) := by gcongr; exacts [(hsx x).1, (hsx x).2]
            _ = C ^ 2 * (falloff r x * falloff r x) := by ring
            _ ≤ C ^ 2 * (falloff r x * 1) := by gcongr; exact falloff_le_one hr x
            _ = _ := by ring)
        (((integrable_falloff hr).const_mul _).const_mul 2)
        (Eventually.of_forall fun x s _ => by
          have h1 := hasDerivAt_time h.smooth s x
          rw [← h1.deriv] at h1
          exact h1.norm_sq)
      refine main.2.congr_deriv ?_
      -- the derivative is `∫ Re((Hψ)* iψ)`, and `H` is symmetric
      have hη : ContDiff ℝ 1 fun x => I * ψ t x := contDiff_const.mul hs1
      have hp : ∀ a x, partialD a (fun x => I * ψ t x) x = I * partialD a (ψ t) x := fun a x =>
        partialD_const_mul (hs1.differentiable one_ne_zero x) I a
      have h2 := integral_variation_solution h hV t hC hr hd hη
        (fun x => by simpa using (hd x).1) (fun a x => by rw [hp]; simpa using ((hd x).2.2.2 a).1)
      have h3 : ∀ z : ℂ, ⟪z, I * z⟫ = 0 := fun z => by
        rw [Complex.inner]; simp; ring
      have h4 : ∀ x, variation m g V (ψ t) (fun x => I * ψ t x) x = 0 := fun x => by
        simp only [variation, hp, h3]; simp
      have h5 : ∀ x, ⟪gpOperator m g V (ψ t) x, I * ψ t x⟫ =
          ℏ * ⟪ψ t x, deriv (fun s => ψ s x) t⟫ := fun x => by
        rw [inner_eqn h]
        congr 1
        simp only [Complex.inner]; simp; ring
      simp only [h4, h5, integral_zero, integral_const_mul] at h2
      rw [integral_const_mul]
      have := (mul_eq_zero.1 h2.symm).resolve_left hh.ne'
      rw [this, mul_zero]
  · exact fun t => (key t).differentiableAt
  · exact fun t => (key t).deriv

/-- **The Gross-Pitaevskii energy is conserved.** -/
theorem energy_conserved (hV : Continuous V) (t₁ t₂ : ℝ) :
    gpEnergy m g V (ψ t₁) = gpEnergy m g V (ψ t₂) := by
  have key : ∀ t, HasDerivAt (fun t => gpEnergy m g V (ψ t)) 0 t := by
    intro t
    obtain ⟨C, r, hC, hr, hev⟩ := potential_decay h t
    have hd := hev.self_of_nhds
    have hs := fun s => contDiff_slice h.smooth s
    have hs1 : ∀ s, ContDiff ℝ 1 (ψ s) := fun s => (hs s).of_le (by norm_num)
    have ht := contDiff_deriv h.smooth t
    let S : Set ℝ := {s | ∀ x, ‖ψ s x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧
      ‖V x • ψ s x‖ ≤ C * falloff r x ∧ ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧
        ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
          ‖partialD a (fun y => deriv (fun s => ψ s y) s) x‖ ≤ C * falloff r x}
    have hS : S ∈ 𝓝 t := hev
    have hBi := fun K : ℝ => (integrable_falloff (d := d) hr).const_mul K
    have two : ∀ {u v : ℂ} {x : Pos d}, ‖u‖ ≤ C * falloff r x → ‖v‖ ≤ C * falloff r x →
        |⟪u, v⟫| ≤ C ^ 2 * falloff r x := fun {u v x} h1 h2 => by
      have hB := falloff_nonneg r x
      calc _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (C * falloff r x) * (C * falloff r x) := by gcongr
        _ = C ^ 2 * (falloff r x * falloff r x) := by ring
        _ ≤ C ^ 2 * (falloff r x * 1) := by gcongr; exact falloff_le_one hr x
        _ = _ := by ring
    have small : ∀ {s : ℝ}, s ∈ S → ∀ x, ‖ψ s x‖ ^ 2 ≤ C ^ 2 := fun hs x =>
      pow_le_pow_left₀ (norm_nonneg _)
        ((hs x).1.trans (mul_le_of_le_one_right hC (falloff_le_one hr x))) 2
    have time : ∀ s x, HasDerivAt (fun s => ψ s x) (deriv (fun s => ψ s x) s) s := fun s x => by
      have h1 := hasDerivAt_time h.smooth s x
      rwa [← h1.deriv] at h1
    -- kinetic energy
    have dK := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := S)
      (F := fun t x => gradSq (ψ t) x) (F' := fun t x => ∑ a, 2 * ⟪partialD a (ψ t) x,
        partialD a (fun y => deriv (fun s => ψ s y) t) x⟫)
      (x₀ := t) (bound := fun x => ∑ _a : Fin d, 2 * (C ^ 2 * falloff r x)) hS
      (Eventually.of_forall fun s => (continuous_finsetSum _ fun a _ =>
        (continuous_partialD (hs1 s) a).norm.pow 2).aestronglyMeasurable)
      (integrable_finsetSum _ fun a _ => by
        simpa only [real_inner_self_eq_norm_sq] using (integrable_of_decay hC hr
          (continuous_partialD (hs1 t) a) (continuous_partialD (hs1 t) a)
          (fun x => ((hd x).2.2.2 a).1) fun x => ((hd x).2.2.2 a).1).1)
      ((continuous_finsetSum _ fun a _ => ((continuous_partialD (hs1 t) a).inner
        (continuous_partialD ht a)).const_mul 2).aestronglyMeasurable)
      (Eventually.of_forall fun x s hsx => (norm_sum_le _ _).trans (sum_le_sum fun a _ => by
        rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (two ((hsx x).2.2.2 a).1 ((hsx x).2.2.2 a).2.2) zero_le_two))
      (integrable_finsetSum _ fun a _ => (hBi _).const_mul 2)
      (Eventually.of_forall fun x s _ => HasDerivAt.fun_sum fun a _ =>
        (hasDerivAt_partialD h.smooth s x a).norm_sq)
    -- potential energy
    have dV := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := S)
      (F := fun t x => V x * ‖ψ t x‖ ^ 2)
      (F' := fun t x => V x * (2 * ⟪ψ t x, deriv (fun s => ψ s x) t⟫))
      (x₀ := t) (bound := fun x => 2 * (C ^ 2 * falloff r x)) hS
      (Eventually.of_forall fun s => (hV.mul ((hs s).continuous.norm.pow 2)).aestronglyMeasurable)
      (((integrable_of_decay (u := fun x => V x • ψ t x) hC hr (hV.smul (hs t).continuous) (hs t).continuous
        (fun x => (hd x).2.2.1) fun x => (hd x).1).1).congr (Eventually.of_forall fun x => by
          simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]))
      ((hV.mul (((hs t).continuous.inner ht.continuous).const_mul 2)).aestronglyMeasurable)
      (Eventually.of_forall fun x s hsx => by
        rw [show V x * (2 * ⟪ψ s x, deriv (fun s => ψ s x) s⟫) =
          2 * ⟪V x • ψ s x, deriv (fun s => ψ s x) s⟫ by rw [real_inner_smul_left]; ring,
          norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (two (hsx x).2.2.1 (hsx x).2.1) zero_le_two)
      ((hBi _).const_mul 2)
      (Eventually.of_forall fun x s _ => (time s x).norm_sq.const_mul (V x))
    -- interaction energy
    have dI := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := S)
      (F := fun t x => ‖ψ t x‖ ^ 4)
      (F' := fun t x => 4 * (‖ψ t x‖ ^ 2 * ⟪ψ t x, deriv (fun s => ψ s x) t⟫))
      (x₀ := t) (bound := fun x => 4 * (C ^ 2 * (C ^ 2 * falloff r x))) hS
      (Eventually.of_forall fun s => ((hs s).continuous.norm.pow 4).aestronglyMeasurable)
      (((integrable_of_decay hC hr (hs t).continuous (hs t).continuous (fun x => (hd x).1)
        fun x => (hd x).1).1.bdd_mul (c := C ^ 2) (f := fun x => ‖ψ t x‖ ^ 2)
          ((hs t).continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact small (mem_of_mem_nhds hS) x)).congr (Eventually.of_forall fun x => by
              simp only [real_inner_self_eq_norm_sq]; ring))
      (((((hs t).continuous.norm.pow 2).mul ((hs t).continuous.inner ht.continuous)).const_mul
        4).aestronglyMeasurable)
      (Eventually.of_forall fun x s hsx => by
        have hB := falloff_nonneg r x
        rw [norm_mul, norm_mul, Real.norm_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (small hsx x) (two (hsx x).1 (hsx x).2.1)
          (abs_nonneg _) (sq_nonneg _)) zero_le_four)
      (((hBi _).const_mul _).const_mul 4)
      (Eventually.of_forall fun x s _ => by
        have h1 := (time s x).norm_sq.pow 2
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp only [Pi.pow_apply]; ring
        · simp; ring)
    have hE := ((dK.2.const_mul (ℏ ^ 2 / (2 * m) : ℝ)).add dV.2).add (dI.2.const_mul (g / 2))
    refine hE.congr_deriv ?_
    -- the derivative is `2 ∫ Re((Hψ)* ∂ₜψ)`, and `Hψ = iħ∂ₜψ`
    have h2 := integral_variation_solution h hV t hC hr hd ht (fun x => (hd x).2.1)
      (fun a x => ((hd x).2.2.2 a).2.2)
    have h3 : ∀ z : ℂ, ⟪I * z, z⟫ = 0 := fun z => by
      rw [Complex.inner]; simp; ring
    have h4 : ∀ x, ⟪gpOperator m g V (ψ t) x, deriv (fun s => ψ s x) t⟫ = 0 := fun x => by
      rw [inner_eqn h, h3, mul_zero]
    simp only [h4, integral_zero] at h2
    have a1 : Integrable fun x => ℏ ^ 2 / (2 * m) * (∑ a, 2 * ⟪partialD a (ψ t) x,
        partialD a (fun y => deriv (fun s => ψ s y) t) x⟫) +
          V x * (2 * ⟪ψ t x, deriv (fun s => ψ s x) t⟫) := (dK.1.const_mul _).add dV.1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (dK.1.const_mul _) dV.1, ← integral_add a1 (dI.1.const_mul _)]
    refine Eq.trans ?_ (by rw [h2, mul_zero] : 2 * ∫ x, variation m g V (ψ t)
      (fun x => deriv (fun s => ψ s x) t) x = 0)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [variation, ← mul_sum]
    ring
  exact is_const_of_deriv_eq_zero (f := fun t => gpEnergy m g V (ψ t))
    (fun t => (key t).differentiableAt) (fun t => (key t).deriv) t₁ t₂

end Conservation

/-- **From the stationary to the time-dependent equation.** If `Hφ = μφ` then `ψ = e^{-iμt/ħ}φ`
solves `iħ∂ₜψ = Hψ`. -/
theorem stationary_solves (hφ : ContDiff ℝ 2 φ) {μ : ℝ} (h : ∀ x, gpOperator m g V φ x = μ • φ x)
    (t : ℝ) (x : Pos d) :
    let ψ : ℝ → Pos d → ℂ := fun t x => Complex.exp (((-(μ / ℏ * t) : ℝ) : ℂ) * I) * φ x
    I * ℏ * deriv (fun s => ψ s x) t = gpOperator m g V (ψ t) x := by
  intro ψ
  set c := Complex.exp (((-(μ / ℏ * t) : ℝ) : ℂ) * I) with hc
  have hc1 : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 : gpOperator m g V (ψ t) x = c * gpOperator m g V φ x := by
    have h2 : ∀ a, partialD a (ψ t) = fun x => c * partialD a φ x := fun a =>
      funext fun x => partialD_const_mul (hφ.differentiable two_ne_zero x) c a
    have h3 : lap (ψ t) x = c * lap φ x := by
      simp only [lap, h2, mul_sum]
      exact sum_congr rfl fun a _ =>
        partialD_const_mul ((contDiff_partialD hφ a).differentiable one_ne_zero x) c a
    have h4 : ψ t x = c * φ x := rfl
    simp only [gpOperator, h3, h4, norm_mul, hc1, one_mul, Complex.real_smul]
    ring
  have h5 : HasDerivAt (fun s : ℝ => ψ s x) (c * (((-(μ / ℏ) : ℝ) : ℂ) * I) * φ x) t := by
    have h6 : HasDerivAt (fun s : ℝ => -(μ / ℏ * s)) (-(μ / ℏ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (μ / ℏ)).fun_neg
    exact ((h6.ofReal_comp.mul_const I).cexp).mul_const (φ x)
  have hh : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  rw [h1, h x, h5.deriv, Complex.real_smul]
  push_cast
  field_simp
  linear_combination (-(c * φ x)) * μ * Complex.I_sq

end PhyslibColdAtoms.GrossPitaevskii
