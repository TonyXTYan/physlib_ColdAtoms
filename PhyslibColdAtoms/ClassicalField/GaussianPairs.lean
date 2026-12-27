/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.ClassicalField.IdealModes

/-!
# Pairs of modes in an ideal classical field

## Overview

A pair amplitude is a sum of products of two modes, with no complex conjugation.
We integrate against the product density `∏ᵢ (exp(-|zᵢ|²)/π)` from the ideal gas.
Integration by parts gives the two possible pairings with a conjugate amplitude.
When the coefficients are symmetric the two contributions are equal.

## Key results

* `average_mul`, `average_mul_conj`, `average_four` give the second and fourth moments,
  including repeated indices.
* `average_pair`, `pair_variance` give the mean and variance of a pair amplitude.
* `pair_variance_le` bounds the variance when each mode has its own scale.
-/

namespace PhyslibColdAtoms.ClassicalField.GaussianPairs

open MeasureTheory Finset
open Complex (I)
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- Average over independent circular complex Gaussian modes of unit mean square. -/
noncomputable def average (f : (ι → ℂ) → ℂ) : ℂ :=
  ∫ z, (gaussian 0 1 z : ℂ) * f z

private theorem confined : Confined (idealEnergy (1 : ι → ℝ)) where
  growth := temperate_idealEnergy _
  coercive := by
    refine ⟨1, one_pos, 0, fun z => ?_⟩
    simp only [idealEnergy, Pi.one_apply, one_mul, sub_zero]
    have hn : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine (Real.le_sqrt (norm_nonneg _) hn).mp
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (Real.le_sqrt (norm_nonneg _) hn).mpr ?_)
    exact single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

private theorem density (z : ι → ℂ) :
    gaussian 0 1 z = (∏ _ : ι, Real.pi)⁻¹ * Real.exp (-idealEnergy 1 z) := by
  simp [gaussian_eq, idealEnergy]

variable {f g : (ι → ℂ) → ℂ}

/-- In particular all polynomial moments used below are absolutely integrable. -/
theorem integrable (hf : f.HasTemperateGrowth) :
    Integrable (fun z => (gaussian 0 1 z : ℂ) * f z) := by
  have h := confined.integrable (μ := volume) (differentiable_of_temperate hf).continuous
    (polyBound_of_temperate hf)
  simpa only [density, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
    h.const_mul (((∏ _ : ι, Real.pi)⁻¹ : ℝ) : ℂ)

private theorem avg_const (a : ℂ) : average (fun _ : ι → ℂ => a) = a := by
  rw [average, integral_mul_const, integral_complex_ofReal, integral_gaussian (s := 1) _ (fun _ => one_pos)]
  simp

private theorem avg_mul (a : ℂ) (f : (ι → ℂ) → ℂ) :
    average (fun z => a * f z) = a * average f := by
  simp only [average, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)

private theorem avg_add (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    average (fun z => f z + g z) = average f + average g := by
  simp only [average, mul_add, integral_add (integrable hf) (integrable hg)]

private theorem avg_sum {α : Type*} [Fintype α] {F : α → (ι → ℂ) → ℂ}
    (h : ∀ a, (F a).HasTemperateGrowth) :
    average (fun z => ∑ a, F a z) = ∑ a, average (F a) := by
  simp only [average, mul_sum]
  exact integral_finsetSum _ fun a _ => integrable (h a)

private theorem tempD (hf : f.HasTemperateGrowth) (v : ι → ℂ) :
    (fun z => fderiv ℝ f z v).HasTemperateGrowth :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasTemperateGrowth.comp (temperate_fderiv hf)

private theorem tempCoord (k : ι × Bool) :
    (fun z => (coord k z : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (coord k).hasTemperateGrowth

variable [DecidableEq ι]

private theorem parts (k : ι × Bool) (hf : f.HasTemperateGrowth) :
    average (fun z => fderiv ℝ f z (unitDir k)) =
      2 * average (fun z => (coord k z : ℂ) * f z) := by
  let p := gaussian (0 : ι → ℂ) 1
  have he : p = fun z => (∏ _ : ι, Real.pi)⁻¹ * Real.exp (-idealEnergy 1 z) := funext density
  have du := (confined (ι := ι)).differentiable
  have dp : Differentiable ℝ p := by rw [he]; exact du.neg.exp.const_mul _
  have hD (z : ι → ℂ) : fderiv ℝ p z (unitDir k) = -(2 * coord k z) * p z := by
    change along (fun _ => unitDir k) p z = _
    have de : DifferentiableAt ℝ (fun x => Real.exp (-idealEnergy 1 x)) z := (du z).neg.exp
    rw [he, along_const_mul _ de, along_exp_neg (du z), along_idealEnergy]
    simp only [Pi.one_apply]
    ring
  have hd (z : ι → ℂ) : fderiv ℝ p z (unitDir k) • f z =
      -(2 : ℂ) * ((p z : ℂ) * ((coord k z : ℂ) * f z)) := by
    rw [hD, Complex.real_smul]
    push_cast
    ring
  have hi : Integrable (fun z => fderiv ℝ p z (unitDir k) • f z) := by
    simp only [hd]
    exact (integrable ((tempCoord k).fun_mul hf)).const_mul _
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := p) (g := f)
    (v := unitDir k) hi (by simpa only [Complex.real_smul] using integrable (tempD hf (unitDir k)))
    (by simpa only [Complex.real_smul] using integrable hf)
    (fun z _ => dp z) (fun z _ => differentiable_of_temperate hf z)
  simp only [hd, integral_neg, integral_const_mul, neg_mul, neg_neg, Complex.real_smul] at h
  exact h

private noncomputable def dBar (i : ι) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  (fderiv ℝ f z (unitDir (i, false)) + I * fderiv ℝ f z (unitDir (i, true))) / 2

private theorem avg_dBar (i : ι) (hf : f.HasTemperateGrowth) :
    average (fun z => z i * f z) = average (dBar i f) := by
  have h (z : ι → ℂ) : z i * f z =
      (coord (i, false) z : ℂ) * f z + I * ((coord (i, true) z : ℂ) * f z) := by
    conv_lhs => rw [← Complex.re_add_im (z i)]
    rw [coord_false, coord_true]
    ring
  have hd : dBar i f = fun z => (2 : ℂ)⁻¹ *
      (fderiv ℝ f z (unitDir (i, false)) + I * fderiv ℝ f z (unitDir (i, true))) :=
    funext fun _ => div_eq_inv_mul _ _
  simp only [h, hd]
  rw [avg_add ((tempCoord _).fun_mul hf)
      ((Function.HasTemperateGrowth.const I).fun_mul ((tempCoord _).fun_mul hf)),
    avg_mul, avg_mul, avg_add (tempD hf _)
      ((Function.HasTemperateGrowth.const I).fun_mul (tempD hf _)),
    avg_mul, parts _ hf, parts _ hf]
  ring

private theorem dBar_mul (i : ι) (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth)
    (z : ι → ℂ) :
    dBar i (fun z => f z * g z) z = f z * dBar i g z + g z * dBar i f z := by
  simp only [dBar, fderiv_fun_mul (differentiable_of_temperate hf z)
    (differentiable_of_temperate hg z), add_apply,
    smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
private theorem dBar_coord (i j : ι) (z : ι → ℂ) : dBar i (fun z => z j) z = 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) j
  change dBar i L z = _
  by_cases h : i = j
  · subst j
    simp [dBar, L, unitDir]
  · simp [dBar, L, unitDir, Pi.single_eq_of_ne (Ne.symm h)]

omit [Fintype ι] in
private theorem dBar_conj (i j : ι) (z : ι → ℂ) :
    dBar i (fun z => conj (z j)) z = if i = j then 1 else 0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) j
  change dBar i (Complex.conjCLE.toContinuousLinearMap.comp L) z = _
  by_cases h : i = j
  · subst j
    simp [dBar, L, unitDir]
  · simp [dBar, L, unitDir, h]

omit [DecidableEq ι] in
private theorem tempConj (j : ι) : (fun z : ι → ℂ => conj (z j)).HasTemperateGrowth :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp (temperate_coord j)

omit [DecidableEq ι] in
/-- Two unconjugated amplitudes have zero average, even in the same mode. -/
theorem average_mul (i j : ι) : average (fun z => z i * z j) = 0 := by
  classical
  rw [avg_dBar i (temperate_coord j), funext (dBar_coord i j), avg_const]

/-- The covariance is the identity. -/
theorem average_mul_conj (i j : ι) :
    average (fun z => z i * conj (z j)) = if i = j then 1 else 0 := by
  rw [avg_dBar i (tempConj j), funext (dBar_conj i j), avg_const]

/-- The two pairings of a fourth moment. If all four indices coincide the result is two. -/
theorem average_four (i j k l : ι) :
    average (fun z => z i * (z j * (conj (z k) * conj (z l)))) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have h (z : ι → ℂ) :
      dBar i (fun z => z j * (conj (z k) * conj (z l))) z =
        (if i = k then 1 else 0) * (z j * conj (z l)) +
        (if i = l then 1 else 0) * (z j * conj (z k)) := by
    rw [dBar_mul i (temperate_coord j) ((tempConj k).fun_mul (tempConj l)),
      dBar_mul i (tempConj k) (tempConj l), dBar_coord, dBar_conj, dBar_conj]
    ring
  rw [avg_dBar i ((temperate_coord j).fun_mul ((tempConj k).fun_mul (tempConj l))),
    funext h, avg_add ((Function.HasTemperateGrowth.const _).fun_mul
      ((temperate_coord j).fun_mul (tempConj l))) ((Function.HasTemperateGrowth.const _).fun_mul
      ((temperate_coord j).fun_mul (tempConj k))),
    avg_mul, avg_mul, average_mul_conj, average_mul_conj]

omit [DecidableEq ι]

/-- The pair amplitude with coefficient matrix `A`. -/
noncomputable def pair (A : ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * (z i * z j)

private theorem tempPair (A : ι → ι → ℂ) : (pair A).HasTemperateGrowth :=
  .sum fun i _ => .sum fun j _ => (Function.HasTemperateGrowth.const (A i j)).fun_mul
    ((temperate_coord i).fun_mul (temperate_coord j))

/-- The pair amplitude has zero mean. -/
theorem average_pair (A : ι → ι → ℂ) : average (pair A) = 0 := by
  have ht (i j : ι) := (Function.HasTemperateGrowth.const (A i j)).fun_mul
    ((temperate_coord i).fun_mul (temperate_coord j))
  unfold pair
  rw [avg_sum (fun i => .sum fun j _ => ht i j)]
  simp only [avg_sum (ht _), avg_mul, average_mul, mul_zero, sum_const_zero]

private theorem contraction (B : ι → ι → ℂ) (i j : ι) :
    average (fun z => z i * z j * conj (pair B z)) = conj (B i j) + conj (B j i) := by
  classical
  have h (z : ι → ℂ) : z i * z j * conj (pair B z) =
      ∑ k, ∑ l, conj (B k l) * (z i * (z j * (conj (z k) * conj (z l)))) := by
    simp only [pair, map_sum, map_mul, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have ht (k l : ι) := (Function.HasTemperateGrowth.const (conj (B k l))).fun_mul
    ((temperate_coord i).fun_mul ((temperate_coord j).fun_mul
      ((tempConj k).fun_mul (tempConj l))))
  simp only [h]
  rw [avg_sum (fun k => .sum fun l _ => ht k l)]
  simp only [avg_sum (ht _), avg_mul, average_four, mul_add, sum_add_distrib]
  simp [mul_ite]

/-- Cross moment for two arbitrary coefficient matrices. -/
theorem average_pair_mul_conj (A B : ι → ι → ℂ) :
    average (fun z => pair A z * conj (pair B z)) =
      ∑ i, ∑ j, A i j * (conj (B i j) + conj (B j i)) := by
  have ht (i j : ι) :
      (fun z => A i j * (z i * z j * conj (pair B z))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (A i j)).fun_mul
      (((temperate_coord i).fun_mul (temperate_coord j)).fun_mul
        (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp (tempPair B)))
  have h (z : ι → ℂ) : pair A z * conj (pair B z) =
      ∑ i, ∑ j, A i j * (z i * z j * conj (pair B z)) := by
    unfold pair
    simp only [sum_mul, mul_assoc]
  simp only [h]
  rw [avg_sum (fun i => .sum fun j _ => ht i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum (ht i)]
  exact sum_congr rfl fun j _ => by rw [avg_mul, contraction]

/-- For symmetric coefficients the variance is twice the squared Hilbert–Schmidt norm.
The factor of two is independent of the number of modes. -/
theorem pair_variance (A : ι → ι → ℂ) (hs : ∀ i j, A i j = A j i) :
    (∫ z, gaussian 0 1 z * ‖pair A z‖ ^ 2) = 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (z : ι → ℂ) : ((gaussian 0 1 z * ‖pair A z‖ ^ 2 : ℝ) : ℂ) =
      (gaussian 0 1 z : ℂ) * (pair A z * conj (pair A z)) := by
    rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  simp only [he, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, mul_sum]
  rw [← average, average_pair_mul_conj]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hs i j, mul_add, Complex.mul_conj', Complex.ofReal_pow, two_mul]

private theorem pair_scaled (A : ι → ι → ℂ) (s z : ι → ℂ) :
    pair A (fun i => s i * z i) = pair (fun i j => A i j * (s i * s j)) z :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The mean remains zero under separate complex rescalings of the modes. -/
theorem average_pair_scaled (A : ι → ι → ℂ) (s : ι → ℂ) :
    average (fun z => pair A (fun i => s i * z i)) = 0 := by
  simp only [pair_scaled, average_pair]

/-- Scaling the modes separately weights the squared coefficients by the two mean squares. -/
theorem pair_variance_scaled (A : ι → ι → ℂ) (hs : ∀ i j, A i j = A j i) (s : ι → ℂ) :
    (∫ z, gaussian 0 1 z * ‖pair A (fun i => s i * z i)‖ ^ 2) =
      2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 * (‖s i‖ ^ 2 * ‖s j‖ ^ 2) := by
  let B := fun i j => A i j * (s i * s j)
  have hb (i j : ι) : B i j = B j i := by simp only [B, hs i j, mul_comm (s i)]
  simp only [pair_scaled]
  rw [pair_variance B hb]
  simp only [B, norm_mul, mul_pow]

/-- If every mode has mean square at most `n`, the variance is at most
`2 n²` times the squared Hilbert–Schmidt norm of the symmetric coefficient matrix. -/
theorem pair_variance_le (A : ι → ι → ℂ) (hs : ∀ i j, A i j = A j i) (s : ι → ℂ)
    {n : ℝ} (hn : ∀ i, ‖s i‖ ^ 2 ≤ n) :
    (∫ z, gaussian 0 1 z * ‖pair A (fun i => s i * z i)‖ ^ 2) ≤
      2 * n ^ 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [pair_variance_scaled A hs, mul_assoc, mul_comm (n ^ 2)]
  simp only [sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
  rw [sq n]
  exact mul_le_mul (hn i) (hn j) (sq_nonneg _) ((sq_nonneg _).trans (hn i))

end PhyslibColdAtoms.ClassicalField.GaussianPairs
