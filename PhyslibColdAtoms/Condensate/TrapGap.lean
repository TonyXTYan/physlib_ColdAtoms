/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import PhyslibColdAtoms.Condensate.Condensation
import PhyslibColdAtoms.Trap.AllLevels

/-!
# Weakly interacting atoms in a harmonic trap are in one state

## Overview

`Condensation` derives from a gap in the levels of one atom that nearly all of many weakly interacting
atoms are in one state. Here the gap is proved for an anisotropic harmonic trap in any dimension, as an
inequality for every wave `f` of finite energy, and not only for the stationary ones:

  `⟨f|H|f⟩ ≥ E₀ ∫|f|² + q (∫|f|² - |⟨ψ₀, f⟩|²)`   if `q ≤ ħωᵢ` for every axis `i`.

The proof uses the lowering operators `aᵢ = (xᵢ/ξᵢ + ξᵢ∂ᵢ)/√2`: integration by parts gives
`⟨f|H|f⟩ = E₀∫|f|² + ∑ᵢ ħωᵢ ∫|aᵢf|²`, and `aᵢ` moves the amplitude of `f` on the level `n + eᵢ` to the
level `n` with a factor `√(nᵢ + 1)`.

## Key results

* `hasSum_coef` : `∫|f|² = ∑ₙ |⟨ψₙ, f⟩|²` over the product waves `ψₙ` (Parseval).
* `oneBody_eq` : the energy in terms of the lowering operators.
* `gap` : the inequality above.
* `exists_condensate` : **for a harmonic trap and a repulsion of positive type with `w(0) < ħωᵢ`** for
  every axis, there is for each `ε > 0` one state that holds a share of at least `1 - ε` of the atoms,
  for every large number of atoms with nearly the lowest energy. Nothing else is assumed.
-/

namespace PhyslibColdAtoms.HarmonicTrap

open MeasureTheory Filter Topology Finset Constants
open QuantumMechanics.OneDimension (HarmonicOscillator)
open PhyslibQuantumMechanics.Oscillator
open ManyAtoms

variable {d : ℕ} (T : HarmonicTrap d)

/-! ## A. Parseval -/

theorem conj_wave (n : Fin d → ℕ) (x : Fin d → ℝ) : (starRingEnd ℂ) (T.wave n x) = T.wave n x := by
  simp only [wave, map_prod, HarmonicOscillator.eigenfunction_conj]

/-- The amplitude of `f` on the product wave `n`. -/
noncomputable def coef (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℂ) : ℂ := ∫ x, T.wave n x * f x

theorem overlap_wave (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℂ) : overlap (T.wave n) f = T.coef n f := by
  simp only [overlap, conj_wave, coef]

/-- The product waves as vectors. -/
noncomputable def waveVec (n : Fin d → ℕ) : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
  (T.memLp_wave n).toLp

theorem inner_waveVec (n : Fin d → ℕ) {F : (Fin d → ℝ) → ℂ} (hF : MemLp F 2 volume) :
    inner ℂ (T.waveVec n) hF.toLp = T.coef n F := by
  rw [L2.inner_def, coef]
  refine integral_congr_ae ?_
  filter_upwards [(T.memLp_wave n).coeFn_toLp, hF.coeFn_toLp] with x h1 h2
  rw [waveVec, h1, h2, RCLike.inner_apply, conj_wave, mul_comm]

theorem orthonormal_waveVec : Orthonormal ℂ T.waveVec := by
  rw [orthonormal_iff_ite]
  intro n p
  exact (T.inner_waveVec n (T.memLp_wave p)).trans (integral_wave_mul_wave T n p)

theorem span_waveVec_orthogonal : (Submodule.span ℂ (Set.range T.waveVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  rw [Submodule.mem_orthogonal] at hG
  have h1 : ∀ n, T.coef n G = 0 := fun n => by
    have h2 := hG (T.waveVec n) (Submodule.subset_span ⟨n, rfl⟩)
    have h3 := T.inner_waveVec n (Lp.memLp G)
    rw [Lp.toLp_coeFn, h2] at h3
    exact h3.symm
  exact Lp.eq_zero_iff_ae_eq_zero.2 (ae_zero_of_orthogonal_prod T.axis (Lp.memLp G) h1)

/-- **Parseval**: the product waves carry all of a square-integrable `f`. -/
theorem hasSum_coef {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 volume) :
    HasSum (fun n => ‖T.coef n f‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  have h := (HilbertBasis.mkOfOrthogonalEqBot T.orthonormal_waveVec
    T.span_waveVec_orthogonal).hasSum_inner_mul_inner hf.toLp hf.toLp
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  have e1 : ∀ n, inner ℂ hf.toLp (T.waveVec n) * inner ℂ (T.waveVec n) hf.toLp =
      ((‖T.coef n f‖ ^ 2 : ℝ) : ℂ) := fun n => by
    rw [← inner_conj_symm, inner_waveVec, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : inner ℂ hf.toLp hf.toLp = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x h1
    rw [h1, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e2] at h
  exact Complex.hasSum_ofReal.1 (h.congr_fun fun n => (e1 n).symm)

/-! ## B. The product waves along one axis -/

theorem wave_update (n : Fin d → ℕ) (i : Fin d) (k : ℕ) (x : Fin d → ℝ) :
    T.wave (Function.update n i k) x =
      (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) * (T.axis i).eigenfunction k (x i) := by
  have h : ∀ j ∈ univ.erase i, (T.axis j).eigenfunction (Function.update n i k j) (x j) =
      (T.axis j).eigenfunction (n j) (x j) := fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [wave, ← prod_erase_mul univ _ (mem_univ i), Function.update_self, prod_congr rfl h]

theorem wave_eq (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) : T.wave n x =
    (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
      (T.axis i).eigenfunction (n i) (x i) := by
  rw [← wave_update, Function.update_eq_self]

/-- `xᵢψₙ` from the neighbouring levels. -/
theorem x_mul_wave (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) :
    (x i : ℂ) * T.wave n x = ((T.axis i).ξ : ℂ) *
      ((√((n i + 1) / 2) : ℝ) * T.wave (Function.update n i (n i + 1)) x +
        (√(n i / 2) : ℝ) * T.wave (Function.update n i (n i - 1)) x) := by
  rw [wave_update, wave_update, wave_eq T n i]
  linear_combination (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
    x_mul_eigenfunction (T.axis i) (n i) (x i)

/-- `∂ᵢψₙ` from the neighbouring levels. -/
theorem partialD_wave (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) :
    partialD i (T.wave n) x = ((1 / (T.axis i).ξ : ℝ) : ℂ) *
      ((√(n i / 2) : ℝ) * T.wave (Function.update n i (n i - 1)) x -
        (√((n i + 1) / 2) : ℝ) * T.wave (Function.update n i (n i + 1)) x) := by
  have h1 := congrFun (deriv_slice ((T.contDiff_wave n).differentiable (by simp)) x i) (x i)
  simp only [Function.update_eq_self] at h1
  have e : (fun y => T.wave n (Function.update x i y)) = fun y =>
      (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
        (T.axis i).eigenfunction (n i) y :=
    funext fun y => prod_update (fun j => (T.axis j).eigenfunction (n j)) x i y
  rw [e, ((hasDerivAt_eigenfunction (T.axis i) (n i) (x i)).const_mul _).deriv] at h1
  rw [← h1, wave_update, wave_update]
  ring

theorem memLp_x_mul_wave (n : Fin d → ℕ) (i : Fin d) :
    MemLp (fun x : Fin d → ℝ => (x i : ℂ) * T.wave n x) 2 volume := by
  simp only [x_mul_wave]
  exact (((T.memLp_wave _).const_mul _).add ((T.memLp_wave _).const_mul _)).const_mul _

theorem memLp_partialD_wave (n : Fin d → ℕ) (i : Fin d) :
    MemLp (partialD i (T.wave n)) 2 volume := by
  rw [funext (T.partialD_wave n i)]
  exact (((T.memLp_wave _).const_mul _).sub ((T.memLp_wave _).const_mul _)).const_mul _

/-! ## C. Waves of finite energy -/

/-- The potential `½ m ∑ᵢ ωᵢ² xᵢ²` of the trap. -/
noncomputable def harmonicPotential (x : Fin d → ℝ) : ℝ := ∑ i, 1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2

theorem harmonicPotential_nonneg (x : Fin d → ℝ) : 0 ≤ T.harmonicPotential x := by
  have := T.hm
  exact sum_nonneg fun i _ => by positivity

theorem isWave_wave (n : Fin d → ℕ) : IsWave T.harmonicPotential (T.wave n) where
  diff := (T.contDiff_wave n).differentiable (by simp)
  density := (memLp_two_iff_integrable_sq_norm (T.memLp_wave n).aestronglyMeasurable).1 (T.memLp_wave n)
  kinetic := integrable_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (T.memLp_partialD_wave n i).aestronglyMeasurable).1
      (T.memLp_partialD_wave n i)
  potential := by
    have h : ∀ x : Fin d → ℝ, T.harmonicPotential x * ‖T.wave n x‖ ^ 2 =
        ∑ i, 1 / 2 * T.m * T.ω i ^ 2 * ‖(x i : ℂ) * T.wave n x‖ ^ 2 := fun x => by
      rw [harmonicPotential, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp only [h]
    exact integrable_finsetSum _ fun i _ => ((memLp_two_iff_integrable_sq_norm
      (T.memLp_x_mul_wave n i).aestronglyMeasurable).1 (T.memLp_x_mul_wave n i)).const_mul _

section Wave

variable {T} {f : (Fin d → ℝ) → ℂ} (hf : IsWave T.harmonicPotential f)

include hf

theorem memLp_partialD (i : Fin d) : MemLp (partialD i f) 2 volume := by
  have hm : Measurable (partialD i f) := measurable_fderiv_apply_const ℝ _ _
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  refine hf.kinetic.mono' (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact single_le_sum (f := fun a => ‖partialD a f x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem memLp_x_mul (i : Fin d) : MemLp (fun x : Fin d → ℝ => (x i : ℂ) * f x) 2 volume := by
  have hc := hf.diff.continuous
  have hm := T.hm
  have hω := T.hω i
  have hcm : Continuous fun x : Fin d → ℝ => (x i : ℂ) * f x := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcm.aestronglyMeasurable).2 ?_
  refine (hf.potential.const_mul (2 / (T.m * T.ω i ^ 2))).mono' (hcm.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : 1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2 ≤ T.harmonicPotential x :=
    single_le_sum (f := fun i => 1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2)
      (fun j _ => by positivity) (mem_univ i)
  calc x i ^ 2 = 2 / (T.m * T.ω i ^ 2) * (1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Wave

/-! ## D. Lowering operators -/

/-- `aᵢf = (xᵢ/ξᵢ f + ξᵢ ∂ᵢf)/√2`. -/
noncomputable def lowerAt (i : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (((√2)⁻¹ : ℝ) : ℂ) * (((1 / (T.axis i).ξ : ℝ) : ℂ) * ((x i : ℂ) * f x) +
    ((T.axis i).ξ : ℂ) * partialD i f x)

section Lower

variable {T} {f : (Fin d → ℝ) → ℂ} (hf : IsWave T.harmonicPotential f)

include hf

theorem memLp_lowerAt (i : Fin d) : MemLp (T.lowerAt i f) 2 volume :=
  (((memLp_x_mul hf i).const_mul _).add ((memLp_partialD hf i).const_mul _)).const_mul _

/-- `aᵢ` moves the amplitude on the level `n + eᵢ` to the level `n`. -/
theorem coef_lowerAt (n : Fin d → ℕ) (i : Fin d) : T.coef n (T.lowerAt i f) =
    ((√(n i + 1) : ℝ) : ℂ) * T.coef (Function.update n i (n i + 1)) f := by
  have hξ : ((T.axis i).ξ : ℂ) ≠ 0 := by exact_mod_cast (T.axis i).ξ_ne_zero
  have i2 : Integrable fun x => T.wave n x * partialD i f x :=
    (T.memLp_wave n).integrable_mul (memLp_partialD hf i)
  have i3 : Integrable fun x => partialD i (T.wave n) x * f x :=
    (T.memLp_partialD_wave n i).integrable_mul hf.memLp
  have i4 : Integrable fun x => T.wave n x * f x := (T.memLp_wave n).integrable_mul hf.memLp
  have i5 : Integrable fun x : Fin d → ℝ => (x i : ℂ) * T.wave n x * f x :=
    (T.memLp_x_mul_wave n i).integrable_mul hf.memLp
  -- integration by parts
  have h1 : ∫ x, T.wave n x * partialD i f x = -∫ x, partialD i (T.wave n) x * f x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i3 i2 i4
      (fun x _ => (T.isWave_wave n).diff x) fun x _ => hf.diff x
  have e1 : ∀ x, T.wave n x * T.lowerAt i f x = (((√2)⁻¹ : ℝ) : ℂ) *
      ((((1 / (T.axis i).ξ : ℝ) : ℂ) * ((x i : ℂ) * T.wave n x * f x)) +
        ((T.axis i).ξ : ℂ) * (T.wave n x * partialD i f x)) := fun x => by rw [lowerAt]; ring
  have e2 : ∀ x, (((√2)⁻¹ : ℝ) : ℂ) * ((((1 / (T.axis i).ξ : ℝ) : ℂ) *
      ((x i : ℂ) * T.wave n x * f x)) - ((T.axis i).ξ : ℂ) * (partialD i (T.wave n) x * f x)) =
      ((√(n i + 1) : ℝ) : ℂ) * (T.wave (Function.update n i (n i + 1)) x * f x) := fun x => by
    rw [x_mul_wave, partialD_wave, ← two_sqrt_half (n i + 1) (by positivity)]
    have h2 : (√2 : ℂ) ≠ 0 := by
      have : (√2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    push_cast
    field_simp
    ring
  rw [coef, coef, ← integral_const_mul]
  simp only [← e2, e1, integral_const_mul]
  rw [integral_add (i5.const_mul _) (i2.const_mul _), integral_sub (i5.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rw [h1]
  ring

/-- `∫ xᵢ ∂ᵢ|f|² = -∫|f|²`. -/
theorem integral_virial (i : Fin d) :
    2 * ∫ x, ((starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x).re = -∫ x, ‖f x‖ ^ 2 := by
  have m1 := memLp_x_mul hf i
  have m2 := memLp_partialD hf i
  have hc : ∀ {g : (Fin d → ℝ) → ℂ}, MemLp g 2 volume →
      MemLp (fun x => (starRingEnd ℂ) (g x)) 2 volume := fun hg => hg.star
  -- derivative of `xᵢ f*`
  have hd : ∀ x, HasFDerivAt (fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((x i : ℂ) • fderiv ℝ f x +
        f x • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)))) x := fun x => by
    have h1 : HasFDerivAt (fun x : Fin d → ℝ => (x i : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) x :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)).hasFDerivAt
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (h1.mul (hf.diff x).hasFDerivAt)
  have hd' : ∀ x, partialD i (fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x)) x =
      (starRingEnd ℂ) (f x) + (starRingEnd ℂ) ((x i : ℂ) * partialD i f x) := fun x => by
    rw [partialD, (hd x).fderiv]
    simp [partialD, add_comm]
  have i1 : Integrable fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x :=
    (hc m1).integrable_mul m2
  have i2 : Integrable fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * partialD i f x) * f x := by
    refine ((hc m2).integrable_mul m1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, map_mul, Complex.conj_ofReal]
    ring
  have i3 : Integrable fun x : Fin d → ℝ => (starRingEnd ℂ) (f x) * f x :=
    (hc hf.memLp).integrable_mul hf.memLp
  have i4 : Integrable fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x) * f x :=
    (hc m1).integrable_mul hf.memLp
  have i5 : Integrable fun x : Fin d → ℝ =>
      partialD i (fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x)) x * f x := by
    simp only [hd', add_mul]
    exact i3.add i2
  have h1 : ∫ x, (starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x =
      -∫ x, partialD i (fun x : Fin d → ℝ => (starRingEnd ℂ) ((x i : ℂ) * f x)) x * f x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i5 i1 i4
      (fun x _ => (hd x).differentiableAt) fun x _ => hf.diff x
  simp only [hd', add_mul] at h1
  rw [integral_add i3 i2] at h1
  have h2 : ∫ x, (starRingEnd ℂ) (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := overlap_self f
  have h3 : ∫ x, (starRingEnd ℂ) ((x i : ℂ) * partialD i f x) * f x =
      (starRingEnd ℂ) (∫ x, (starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [h2, h3] at h1
  have h4 := congrArg Complex.re h1
  rw [Complex.neg_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at h4
  have h5 : ∫ x, ((starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x).re =
      (∫ x, (starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x).re := integral_re i1
  rw [h5]
  linarith

/-- The energy along one axis, above `½ħωᵢ`. -/
theorem integral_lowerAt (i : Fin d) : T.quantum i * ∫ x, ‖T.lowerAt i f x‖ ^ 2 =
    ℏ ^ 2 / (2 * T.m) * (∫ x, ‖partialD i f x‖ ^ 2) +
      1 / 2 * T.m * T.ω i ^ 2 * (∫ x, ‖(x i : ℂ) * f x‖ ^ 2) - T.quantum i / 2 * ∫ x, ‖f x‖ ^ 2 := by
  have m1 := memLp_x_mul hf i
  have m2 := memLp_partialD hf i
  have hξ := (T.axis i).ξ_pos
  have hm := T.hm
  have hω := T.hω i
  have hħ : (0 : ℝ) < ℏ := ℏ_pos
  have hξ2 : (T.axis i).ξ ^ 2 = ℏ / (T.m * T.ω i) := (T.axis i).ξ_sq
  have i1 := (memLp_two_iff_integrable_sq_norm m1.aestronglyMeasurable).1 m1
  have i2 := (memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2
  have i3 : Integrable fun x : Fin d → ℝ =>
      ((starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x).re :=
    ((m1.star).integrable_mul m2).re
  have e : ∀ x, ‖T.lowerAt i f x‖ ^ 2 = 1 / 2 * (((T.axis i).ξ ^ 2)⁻¹ * ‖(x i : ℂ) * f x‖ ^ 2 +
      (T.axis i).ξ ^ 2 * ‖partialD i f x‖ ^ 2 +
        2 * ((starRingEnd ℂ) ((x i : ℂ) * f x) * partialD i f x).re) := fun x => by
    rw [lowerAt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt zero_le_two]
    generalize (x i : ℂ) * f x = s
    generalize partialD i f x = t
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    field_simp
    ring
  simp only [e, integral_const_mul]
  have i4 : Integrable fun x : Fin d → ℝ => ((T.axis i).ξ ^ 2)⁻¹ * ‖(x i : ℂ) * f x‖ ^ 2 +
      (T.axis i).ξ ^ 2 * ‖partialD i f x‖ ^ 2 := (i1.const_mul _).add (i2.const_mul _)
  rw [integral_add i4 (i3.const_mul 2), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_virial hf i, hξ2, quantum]
  field_simp
  ring

/-- **The energy in terms of the lowering operators.** -/
theorem oneBody_eq : oneBody T.m T.harmonicPotential f = T.groundEnergy * (∫ x, ‖f x‖ ^ 2) +
    ∑ i, T.quantum i * ∫ x, ‖T.lowerAt i f x‖ ^ 2 := by
  have i2 : ∀ i, Integrable fun x => ‖partialD i f x‖ ^ 2 := fun i =>
    (memLp_two_iff_integrable_sq_norm (memLp_partialD hf i).aestronglyMeasurable).1
      (memLp_partialD hf i)
  have i1 : ∀ i, Integrable fun x : Fin d → ℝ => ‖(x i : ℂ) * f x‖ ^ 2 := fun i =>
    (memLp_two_iff_integrable_sq_norm (memLp_x_mul hf i).aestronglyMeasurable).1 (memLp_x_mul hf i)
  have e1 : ∫ x, gradSq f x = ∑ i, ∫ x, ‖partialD i f x‖ ^ 2 := integral_finsetSum _ fun i _ => i2 i
  have e2 : ∫ x, T.harmonicPotential x * ‖f x‖ ^ 2 =
      ∑ i, 1 / 2 * T.m * T.ω i ^ 2 * ∫ x : Fin d → ℝ, ‖(x i : ℂ) * f x‖ ^ 2 := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (i1 i).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [harmonicPotential, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  simp only [integral_lowerAt hf]
  rw [oneBody, e1, e2, groundEnergy, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    ← sum_div]
  ring

/-- **The gap of a harmonic trap**, for every wave of finite energy: what is not in the lowest level
costs at least `q`, for any `q ≤ ħωᵢ`. -/
theorem gap {q : ℝ} (hq : 0 ≤ q) (hqω : ∀ i, q ≤ T.quantum i) :
    T.groundEnergy * (∫ x, ‖f x‖ ^ 2) + q * ((∫ x, ‖f x‖ ^ 2) - ‖T.coef 0 f‖ ^ 2) ≤
      oneBody T.m T.harmonicPotential f := by
  have hP := T.hasSum_coef hf.memLp
  -- the weight outside the lowest level
  have h1 : HasSum (fun n : Fin d → ℕ => if n = 0 then 0 else ‖T.coef n f‖ ^ 2)
      ((∫ x, ‖f x‖ ^ 2) - ‖T.coef 0 f‖ ^ 2) := by
    refine (hP.sub (hasSum_ite_eq (0 : Fin d → ℕ) (‖T.coef 0 f‖ ^ 2))).congr_fun ?_
    intro n
    by_cases h : n = 0 <;> simp [h]
  -- the quanta along axis `i`
  have h2 : ∀ i, HasSum (fun n : Fin d → ℕ => (n i : ℝ) * ‖T.coef n f‖ ^ 2)
      (∫ x, ‖T.lowerAt i f x‖ ^ 2) := fun i => by
    have hinj : Function.Injective fun n : Fin d → ℕ => Function.update n i (n i + 1) := by
      intro n p h
      ext j
      have h3 := congrFun h j
      by_cases hj : j = i
      · subst hj; simpa using h3
      · simpa [Function.update_of_ne hj] using h3
    refine (hinj.hasSum_iff fun n hn => ?_).1 ?_
    · have h0 : n i = 0 := by
        by_contra h0
        refine hn ⟨Function.update n i (n i - 1), ?_⟩
        simp only [Function.update_self, Function.update_idem]
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0), Function.update_eq_self]
      rw [h0, Nat.cast_zero, zero_mul]
    · refine (T.hasSum_coef (memLp_lowerAt hf i)).congr_fun fun n => ?_
      simp only [Function.comp, Function.update_self]
      rw [coef_lowerAt hf, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
      push_cast
      ring
  have h3 := hasSum_le (fun n => ?_) h1 (hasSum_sum fun i (_ : i ∈ univ) => h2 i)
  · rw [oneBody_eq hf]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h3 hq).trans ?_)
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hqω i) (integral_nonneg fun x => sq_nonneg _)
  · split_ifs with h
    · exact sum_nonneg fun i _ => by positivity
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have h4 : (1 : ℝ) ≤ n i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      calc ‖T.coef n f‖ ^ 2 ≤ n i * ‖T.coef n f‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h4
        _ ≤ _ := single_le_sum (f := fun i => (n i : ℝ) * ‖T.coef n f‖ ^ 2)
          (fun i _ => by positivity) (mem_univ i)

end Lower

/-- The lowest level has the energy `½ ∑ ħωᵢ`. -/
theorem oneBody_wave_zero : oneBody T.m T.harmonicPotential (T.wave 0) = T.groundEnergy := by
  have h1 : ∀ i x, T.lowerAt i (T.wave 0) x = 0 := fun i x => by
    have hξ : ((T.axis i).ξ : ℂ) ≠ 0 := by exact_mod_cast (T.axis i).ξ_ne_zero
    rw [lowerAt, x_mul_wave, partialD_wave]
    push_cast
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    field_simp
    ring
  have h2 : ∫ x, ‖T.wave 0 x‖ ^ 2 = 1 := by
    have h3 := overlap_self (T.wave 0)
    rw [overlap_wave, coef, integral_wave_mul_wave, ite_eq_left rfl] at h3
    exact_mod_cast h3.symm
  rw [oneBody_eq (T.isWave_wave 0), h2]
  simp [h1]

/-! ## E. Many atoms in the trap -/

/-- **Bose-Einstein condensation of weakly interacting atoms in a harmonic trap.** Bosons with the
interaction `w/(N - 1)`, with `w ≥ 0` of positive type and `w(0) < ħωᵢ` for every axis `i`. For every
`ε > 0` there is a state `φ` of one atom, the same for all `N`, that holds a share of at least `1 - ε` of
the atoms, in every state of `N ≥ N₀` atoms whose energy per atom is within `τ` of the lowest. -/
theorem exists_condensate {w : (Fin d → ℝ) → ℝ} (hw : IsPositiveType w) (hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hd : 0 < d) (hq : ∀ i, w 0 < T.quantum i) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, IsOneState T.harmonicPotential w φ ∧ ∃ τ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ Φ : (Fin (n + 1) → Fin d → ℝ) → ℂ,
        IsState T.harmonicPotential (fun x => w x / ((n + 1 : ℕ) - 1)) Φ →
        manyEnergy T.m T.harmonicPotential (fun x => w x / ((n + 1 : ℕ) - 1)) Φ / (n + 1 : ℕ) ≤
          ManyAtoms.groundEnergy (n + 1) T.m T.harmonicPotential
            (fun x => w x / ((n + 1 : ℕ) - 1)) / (n + 1 : ℕ) + τ →
        1 - ε ≤ share φ Φ := by
  -- the softest axis
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ T.quantum ⟨⟨0, hd⟩, mem_univ _⟩
  have hnorm : ∫ x, ‖T.wave 0 x‖ ^ 2 = 1 := by
    have h3 := overlap_self (T.wave 0)
    rw [overlap_wave, coef, integral_wave_mul_wave, ite_eq_left rfl] at h3
    exact_mod_cast h3.symm
  refine ManyAtoms.exists_condensate hw hwm T.hm T.harmonicPotential_nonneg hw0
    ((T.isWave_wave 0).isOneState hwm hw.abs_le hnorm) (hq i₀) (fun f hf => ?_) hε
  rw [oneBody_wave_zero, overlap_wave]
  exact gap hf (T.quantum_pos i₀).le fun i => hi₀ i (mem_univ i)

end PhyslibColdAtoms.HarmonicTrap
