/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PhyslibColdAtoms.ClassicalField.FokkerPlanck

/-!
# Hamilton's equations for the amplitudes of finitely many modes

## Overview

A classical field with finitely many modes has one complex amplitude `cᵢ` per mode, so its states are the
points of `ℂᴹ`. For a real energy `K` the equation of motion is `iħ dcᵢ/dt = ∂K/∂cᵢ*`. This file proves
what holds for every such `K`.

## Key results

* `conjGrad` : `∂K/∂cᵢ*`, and `fderiv_eq` : `K'(c)v = 2 ∑ᵢ Re(vᵢ* ∂K/∂cᵢ*)`.
* `along_hamiltonField` : the motion conserves `K`.
* `divergence_hamiltonField` : it has no divergence (Liouville).
* `along_hamiltonField_number` : it conserves `∑ᵢ |cᵢ|²` if `K(e^{iθ}c) = K(c)`.
* `growth` : the same motion with damping `Gᵢ` and noise,
  `dcᵢ = -(i/ħ + Gᵢ) ∂K/∂cᵢ* dt + dηᵢ` with `⟨|dηᵢ|²⟩ = 2Gᵢ kT dt`, as a `Dynamics`.
* `growth_regular`, `growth_stationary` : the Gibbs density `e^{-K/kT}` is stationary for it.
* `equipartition` : `⟨Re(cᵢ* ∂K/∂cᵢ*)⟩ = kT` for each mode, with any interactions.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset
open Complex (I)
open scoped ContDiff ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A. Real and imaginary directions -/

/-- The unit change of the real part (`b = false`) or of the imaginary part (`b = true`) of `cᵢ`. -/
noncomputable def unitDir (k : ι × Bool) : ι → ℂ := Pi.single k.1 (if k.2 then I else 1)

/-- `∂K/∂(Re cᵢ)` or `∂K/∂(Im cᵢ)`. -/
noncomputable def pd (k : ι × Bool) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) : ℝ := fderiv ℝ K c (unitDir k)

theorem eq_sum_unitDir (v : ι → ℂ) :
    v = ∑ i, ((v i).re • unitDir (i, false) + (v i).im • unitDir (i, true)) := by
  funext j
  simp only [unitDir, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  rw [sum_eq_single j]
  · simp [Complex.re_add_im]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

variable {K : (ι → ℂ) → ℝ} {c v : ι → ℂ}

theorem fderiv_eq_sum (K : (ι → ℂ) → ℝ) (c v : ι → ℂ) :
    fderiv ℝ K c v = ∑ i, ((v i).re * pd (i, false) K c + (v i).im * pd (i, true) K c) := by
  conv_lhs => rw [eq_sum_unitDir v, map_sum]
  simp only [map_add, map_smul, smul_eq_mul, pd]

/-- `∂K/∂cᵢ* = (∂K/∂(Re cᵢ) + i ∂K/∂(Im cᵢ))/2`. -/
noncomputable def conjGrad (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  ((pd (i, false) K c / 2 : ℝ) : ℂ) + ((pd (i, true) K c / 2 : ℝ) : ℂ) * I

omit [Fintype ι] in
theorem conjGrad_re (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
    (conjGrad K c i).re = pd (i, false) K c / 2 := by simp [conjGrad]

omit [Fintype ι] in
theorem conjGrad_im (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
    (conjGrad K c i).im = pd (i, true) K c / 2 := by simp [conjGrad]

/-- `K'(c)v = 2 ∑ᵢ Re(vᵢ* ∂K/∂cᵢ*)`. -/
theorem fderiv_eq (K : (ι → ℂ) → ℝ) (c v : ι → ℂ) :
    fderiv ℝ K c v = 2 * ∑ i, (conj (v i) * conjGrad K c i).re := by
  rw [fderiv_eq_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, conjGrad_re, conjGrad_im]
  ring

/-- The gradient is the only vector with this property. -/
theorem conjGrad_unique {F : ι → ℂ} (h : ∀ v, fderiv ℝ K c v = 2 * ∑ i, (conj (v i) * F i).re) :
    conjGrad K c = F := by
  funext i
  have h1 := h (unitDir (i, false))
  have h2 := h (unitDir (i, true))
  have e : ∀ z : ℂ, ∑ j, (conj ((Pi.single i z : ι → ℂ) j) * F j).re = (conj z * F i).re := fun z => by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [unitDir, e, Bool.false_eq_true, ite_true, ite_false] at h1 h2
  apply Complex.ext
  · rw [conjGrad_re, pd, unitDir]
    simp only [Bool.false_eq_true, ite_false]
    rw [h1]; simp
  · rw [conjGrad_im, pd, unitDir]
    simp only [ite_true]
    rw [h2]; simp

theorem temperate_pd (hK : K.HasTemperateGrowth) (k : ι × Bool) : (pd k K).HasTemperateGrowth :=
  temperate_along (X := fun _ => unitDir k) (.const _) hK

/-- A map to `ℂᴹ` is smooth with polynomial growth if each component is. -/
theorem temperate_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → ι → ℂ}
    (h : ∀ i, (fun x => X x i).HasTemperateGrowth) : X.HasTemperateGrowth := by
  have e : X = fun x => ∑ i, ContinuousLinearMap.single ℝ (fun _ : ι => ℂ) i (X x i) := by
    funext x
    exact (Finset.univ_sum_single (X x)).symm
  rw [e]
  exact .sum fun i _ => (ContinuousLinearMap.hasTemperateGrowth _).comp (h i)

omit [DecidableEq ι] in
theorem fderiv_apply_comp {X : (ι → ℂ) → ι → ℂ} (hX : DifferentiableAt ℝ X c) (v : ι → ℂ) (i : ι) :
    fderiv ℝ X c v i = fderiv ℝ (fun c => X c i) c v := by
  have h : HasFDerivAt (fun c => X c i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).comp (fderiv ℝ X c)) c :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt.comp c hX.hasFDerivAt
  rw [h.fderiv]; rfl

/-- The divergence in terms of the amplitudes. -/
theorem divergence_modes (X : (ι → ℂ) → ι → ℂ) (c : ι → ℂ) :
    divergence X c = ∑ i, ((fderiv ℝ X c (unitDir (i, false)) i).re +
      (fderiv ℝ X c (unitDir (i, true)) i).im) := by
  rw [divergence_eq_sum (Pi.basis fun _ : ι => Complex.basisOneI), Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp [unitDir, Pi.basis_apply, Pi.basis_repr, Module.Basis.coord_apply]

/-! ## B. Hamilton's equations -/

/-- Right-hand side of `dcᵢ/dt = -(i/ħ) ∂K/∂cᵢ*`. -/
noncomputable def hamiltonField (hbar : ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  -(I / hbar) * conjGrad K c i

omit [Fintype ι] in
theorem hamiltonField_eq (hbar : ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
    hamiltonField hbar K c i = (((2 * hbar)⁻¹ * pd (i, true) K c : ℝ) : ℂ) -
      (((2 * hbar)⁻¹ * pd (i, false) K c : ℝ) : ℂ) * I := by
  rw [hamiltonField, conjGrad]
  push_cast
  rw [mul_inv]
  linear_combination -((hbar : ℂ)⁻¹ * (pd (i, true) K c : ℂ) / 2) * Complex.I_sq

theorem temperate_hamiltonField (hbar : ℝ) (hK : K.HasTemperateGrowth) :
    (hamiltonField hbar K).HasTemperateGrowth := by
  refine temperate_pi fun i => ?_
  simp only [hamiltonField_eq]
  have h1 := temperate_pd hK (i, true)
  have h2 := temperate_pd hK (i, false)
  have h3 : (fun c => (((2 * hbar)⁻¹ * pd (i, true) K c : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const _).fun_mul h1)
  have h4 : (fun c => (((2 * hbar)⁻¹ * pd (i, false) K c : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const _).fun_mul h2)
  exact h3.fun_sub (h4.fun_mul (.const I))

/-- **The energy is conserved.** -/
theorem along_hamiltonField (hbar : ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) :
    along (hamiltonField hbar K) K c = 0 := by
  rw [along, fderiv_eq_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [hamiltonField_eq]
  simp
  ring

/-- **Liouville**: the motion has no divergence in the space of amplitudes. -/
theorem divergence_hamiltonField (hbar : ℝ) (hK : K.HasTemperateGrowth) (c : ι → ℂ) :
    divergence (hamiltonField hbar K) c = 0 := by
  have hX := differentiable_of_temperate (temperate_hamiltonField hbar hK)
  have h2 : DifferentiableAt ℝ (fderiv ℝ K) c := differentiable_of_temperate (temperate_fderiv hK) c
  have hs : IsSymmSndFDerivAt ℝ K c := (hK.1.contDiffAt (x := c)).isSymmSndFDerivAt (by simp)
  have hp : ∀ k : ι × Bool, HasFDerivAt (pd k K)
      ((ContinuousLinearMap.apply ℝ ℝ (unitDir k)).comp (fderiv ℝ (fderiv ℝ K) c)) c := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (unitDir k)).hasFDerivAt.comp c h2.hasFDerivAt
  have hre : ∀ i, HasFDerivAt (fun c => hamiltonField hbar K c i) (Complex.ofRealCLM.comp
      ((2 * hbar)⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ (unitDir (i, true))).comp
        (fderiv ℝ (fderiv ℝ K) c))) - I • Complex.ofRealCLM.comp
      ((2 * hbar)⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ (unitDir (i, false))).comp
        (fderiv ℝ (fderiv ℝ K) c)))) c := fun i => by
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp c ((hp (i, true)).const_mul (2 * hbar)⁻¹)
    have h4 := (Complex.ofRealCLM.hasFDerivAt.comp c
      ((hp (i, false)).const_mul (2 * hbar)⁻¹)).const_smul I
    refine (h3.sub h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => ?_)
    simp only [hamiltonField_eq, Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  rw [divergence_modes]
  refine sum_eq_zero fun i _ => ?_
  rw [fderiv_apply_comp (hX c), fderiv_apply_comp (hX c), (hre i).fderiv]
  have := hs (unitDir (i, false)) (unitDir (i, true))
  simp [this]

/-- The number of atoms, `∑ᵢ |cᵢ|²`. -/
noncomputable def number (c : ι → ℂ) : ℝ := ∑ i, ‖c i‖ ^ 2

omit [DecidableEq ι] in
theorem temperate_coord (i : ι) : (fun c : ι → ℂ => c i).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasTemperateGrowth

omit [DecidableEq ι] in
theorem temperate_normSq (i : ι) : (fun c : ι → ℂ => ‖c i‖ ^ 2).HasTemperateGrowth :=
  (Function.hasTemperateGrowth_norm_sq ℂ).comp (temperate_coord i)

omit [DecidableEq ι] in
theorem hasFDerivAt_normSq (i : ι) (c : ι → ℂ) : HasFDerivAt (fun c : ι → ℂ => ‖c i‖ ^ 2)
    (2 • (innerSL ℝ (c i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i)) c :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt.norm_sq

omit [DecidableEq ι] in
theorem fderiv_normSq (i : ι) (c v : ι → ℂ) :
    fderiv ℝ (fun c : ι → ℂ => ‖c i‖ ^ 2) c v = 2 * (conj (c i) * v i).re := by
  rw [(hasFDerivAt_normSq i c).fderiv]
  simp [Complex.inner]
  ring

omit [DecidableEq ι] in
/-- Derivative of a weighted sum of the occupations. -/
theorem fderiv_weighted (w : ι → ℝ) (c v : ι → ℂ) :
    fderiv ℝ (fun c : ι → ℂ => ∑ i, w i * ‖c i‖ ^ 2) c v = 2 * ∑ i, w i * (conj (c i) * v i).re := by
  have h : HasFDerivAt (fun c : ι → ℂ => ∑ i, w i * ‖c i‖ ^ 2)
      (∑ i, w i • fderiv ℝ (fun c : ι → ℂ => ‖c i‖ ^ 2) c) c :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_normSq i c).differentiableAt.hasFDerivAt.const_mul (w i)
  rw [h.fderiv, sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_apply, fderiv_normSq, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem temperate_weighted (w : ι → ℝ) :
    (fun c : ι → ℂ => ∑ i, w i * ‖c i‖ ^ 2).HasTemperateGrowth :=
  .sum fun i _ => (Function.HasTemperateGrowth.const (w i)).fun_mul (temperate_normSq i)

omit [DecidableEq ι] in
theorem number_eq_weighted : (number : (ι → ℂ) → ℝ) = fun c => ∑ i, (1 : ℝ) * ‖c i‖ ^ 2 := by
  funext c; simp [number]

omit [DecidableEq ι] in
/-- An energy that does not change under `c → e^{iθ}c` has no slope along `ic`. -/
theorem fderiv_I_smul (hK : DifferentiableAt ℝ K c)
    (hθ : ∀ θ : ℝ, K (fun i => Complex.exp (θ * I) * c i) = K c) :
    fderiv ℝ K c (fun i => I * c i) = 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => fun i => Complex.exp (θ * I) * c i) (fun i => I * c i) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) I 0 := by
      have h3 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
      simpa using h3.cexp
    exact h2.mul_const (c i)
  have h4 : HasDerivAt (fun θ : ℝ => K fun i => Complex.exp (θ * I) * c i)
      (fderiv ℝ K c fun i => I * c i) 0 := by
    have h5 : HasFDerivAt K (fderiv ℝ K c) (fun i => Complex.exp (((0 : ℝ) : ℂ) * I) * c i) := by
      simpa using hK.hasFDerivAt
    exact h5.comp_hasDerivAt 0 h1
  have h6 : HasDerivAt (fun θ : ℝ => K fun i => Complex.exp (θ * I) * c i) 0 0 := by
    simp only [hθ]; exact hasDerivAt_const _ _
  exact h4.unique h6

/-- **The number of atoms is conserved** if the energy does not depend on the overall phase. -/
theorem along_hamiltonField_number (hbar : ℝ) (hK : DifferentiableAt ℝ K c)
    (hθ : ∀ θ : ℝ, K (fun i => Complex.exp (θ * I) * c i) = K c) :
    along (hamiltonField hbar K) number c = 0 := by
  have h := fderiv_I_smul hK hθ
  rw [fderiv_eq_sum] at h
  rw [along, number_eq_weighted, fderiv_weighted]
  have e : ∀ i, (1 : ℝ) * (conj (c i) * hamiltonField hbar K c i).re = (2 * hbar)⁻¹ *
      ((I * c i).re * pd (i, false) K c + (I * c i).im * pd (i, true) K c) := fun i => by
    rw [hamiltonField_eq]; simp; ring
  simp only [e]
  rw [← mul_sum, h, mul_zero, mul_zero]

/-! ## C. Damping and noise in every mode -/

/-- The equation `dcᵢ = -(i/ħ + Gᵢ) ∂K/∂cᵢ* dt + dηᵢ` with `⟨|dηᵢ|²⟩ = 2Gᵢ kT dt`: the real and the
imaginary part of `cᵢ` each have friction `Gᵢ/2` and noise strength `Gᵢ kT/2`. -/
noncomputable def growth (hbar kT : ℝ) (G : ι → ℝ) (K : (ι → ℂ) → ℝ) :
    Dynamics (ι × Bool) (ι → ℂ) where
  stream := hamiltonField hbar K
  dir k _ := unitDir k
  friction k := G k.1 / 2
  noise k := G k.1 * kT / 2

/-- The damping in `growth` is `-Gᵢ ∂K/∂cᵢ*`. -/
theorem growth_damping (hbar kT : ℝ) (G : ι → ℝ) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) (i : ι) :
    (∑ k, (-((growth hbar kT G K).friction k * along ((growth hbar kT G K).dir k) K c)) •
      (growth hbar kT G K).dir k c) i = -(G i : ℂ) * conjGrad K c i := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, sum_eq_single i]
  · simp only [growth, along, Fintype.sum_bool, Pi.smul_apply, unitDir, Pi.single_eq_same, ite_true,
      Bool.false_eq_true, ite_false, conjGrad, pd, Complex.real_smul]
    push_cast
    ring
  · intro j _ hj
    simp [growth, unitDir, Pi.single_eq_of_ne hj.symm]
  · simp

theorem growth_regular (hbar kT : ℝ) (G : ι → ℝ) (hK : K.HasTemperateGrowth) :
    (growth hbar kT G K).Regular K where
  stream_growth := temperate_hamiltonField hbar hK
  stream_div := divergence_hamiltonField hbar hK
  stream_energy := along_hamiltonField hbar K
  dir_growth _ := .const _
  dir_div _ _ := divergence_const _

/-- **The Gibbs density `e^{-K/kT}` is stationary** for the classical field with damping and noise. -/
theorem growth_stationary (hbar : ℝ) {kT : ℝ} (hT : kT ≠ 0) (G : ι → ℝ) (hK : K.HasTemperateGrowth)
    (c : ι → ℂ) : (growth hbar kT G K).fokkerPlanck K (weight kT⁻¹ K) c = 0 :=
  fokkerPlanck_gibbs (growth_regular hbar kT G hK) hK (fun k => by simp only [growth]; field_simp) c

/-! ## D. Equipartition -/

/-- The field that rescales mode `i`. -/
noncomputable def scaleMode (i : ι) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (ContinuousLinearMap.single ℝ (fun _ : ι => ℂ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i)

omit [Fintype ι] in
theorem scaleMode_apply (i : ι) (c : ι → ℂ) : scaleMode i c = Pi.single i (c i) := by
  simp [scaleMode]

theorem divergence_scaleMode (i : ι) (c : ι → ℂ) : divergence (fun c => scaleMode i c) c = 2 := by
  rw [divergence_modes, (scaleMode i).hasFDerivAt.fderiv, sum_eq_single i]
  · simp [scaleMode_apply, unitDir]; norm_num
  · intro j _ hj
    simp [scaleMode_apply, unitDir, Pi.single_eq_of_ne hj]
  · simp

theorem along_scaleMode (i : ι) (K : (ι → ℂ) → ℝ) (c : ι → ℂ) :
    along (fun c => scaleMode i c) K c = 2 * (conj (c i) * conjGrad K c i).re := by
  rw [along, fderiv_eq, sum_eq_single i]
  · simp [scaleMode_apply]
  · intro j _ hj
    simp [scaleMode_apply, Pi.single_eq_of_ne hj]
  · simp

/-- The average of `f` in the state `e^{-K/kT}/Z` of the classical field. -/
noncomputable def thermalMean (kT : ℝ) (K f : (ι → ℂ) → ℝ) : ℝ :=
  mean volume (fun c => kT⁻¹ * K c) f

/-- **Equipartition with interactions**: `⟨Re(cᵢ* ∂K/∂cᵢ*)⟩ = kT` for every mode. -/
theorem equipartition {kT : ℝ} (hT : 0 < kT) (hK : Confined fun c => kT⁻¹ * K c) (i : ι) :
    thermalMean kT K (fun c => (conj (c i) * conjGrad K c i).re) = kT := by
  have hKd := differentiable_of_temperate (temperate_of_confined (inv_pos.2 hT).ne' hK)
  have h := mean_along (μ := (volume : Measure (ι → ℂ))) hK (scaleMode i).hasTemperateGrowth
  have e1 : along (fun c => scaleMode i c) (fun c => kT⁻¹ * K c) =
      fun c => 2 * kT⁻¹ * (conj (c i) * conjGrad K c i).re := funext fun c => by
    rw [along_const_mul _ (hKd c), along_scaleMode]; ring
  have e2 : divergence (fun c => scaleMode i c) = fun _ => 2 := funext (divergence_scaleMode i)
  rw [e1, e2, mean_const hK, mean_const_mul] at h
  rw [thermalMean]
  linear_combination (kT / 2) * h - mean volume (fun c => kT⁻¹ * K c)
    (fun c => (conj (c i) * conjGrad K c i).re) * inv_mul_cancel₀ hT.ne'

end PhyslibColdAtoms.ClassicalField
