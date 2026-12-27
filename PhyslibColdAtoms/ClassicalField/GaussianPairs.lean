/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.ClassicalField.IdealModes

/-!
# Pairs and triples of modes in an ideal classical field

## Overview

Write the modes of an ideal classical field as `sᵢ zᵢ`, where the `zᵢ` are independent
circular complex Gaussians of unit mean square. We integrate against the product density
`∏ᵢ (exp(-|zᵢ|²)/π)`. The mean square of the scaled mode is `|sᵢ|²`.

Pair and triple amplitudes sum over ordered indices, with no complex conjugation.
Integration by parts gives two ways to match a pair to a conjugate pair and six ways
to match a triple. Repeated indices keep their multiplicities. For symmetric coefficients
these contributions are equal, giving factors of two and six in the variances.

## Key results

* `average_mul`, `average_mul_conj`, `average_four` give the second and fourth moments,
  including repeated indices.
* `average_pair`, `pair_variance` give the mean and variance of a pair amplitude.
* `pair_variance_le` bounds the variance when each mode has its own scale.
* `average_six_scaled` matches three amplitudes to three conjugates at arbitrary mode scales.
* `average_triple_mul_conj_scaled` gives the interference of two cubic amplitudes.
* `triple_variance_scaled` gives the variance for symmetric coefficients.
* `two_mode_interference` shows how the relative phase changes the mean intensity.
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

section Pairs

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

end Pairs

section Triples

/-- Count all bijections from the three positions on the left to those on the right
that match equal mode indices. Equal indices still occupy distinct positions. -/
def sixPairings (i j k l m n : ι) : ℂ :=
  (if i = l ∧ j = m ∧ k = n then 1 else 0) + (if i = l ∧ j = n ∧ k = m then 1 else 0) +
  ((if i = m ∧ j = l ∧ k = n then 1 else 0) + (if i = m ∧ j = n ∧ k = l then 1 else 0)) +
  ((if i = n ∧ j = l ∧ k = m then 1 else 0) + (if i = n ∧ j = m ∧ k = l then 1 else 0))

/-- The sixth moment of three amplitudes and three conjugates. Pair the first amplitude
with each conjugate in turn, leaving the two pairings of a fourth moment. -/
theorem average_six (i j k l m n : ι) :
    average (fun z => z i * (z j * z k) * conj (z l * (z m * z n))) =
      sixPairings i j k l m n := by
  have t (a b : ι) := (temperate_coord j).fun_mul ((temperate_coord k).fun_mul
    ((tempConj a).fun_mul (tempConj b)))
  have tc (c : ℂ) (a b : ι) := (Function.HasTemperateGrowth.const c).fun_mul (t a b)
  have h (z : ι → ℂ) :
      dBar i (fun z => z j * (z k * (conj (z l) * (conj (z m) * conj (z n))))) z =
        (if i = l then 1 else 0) * (z j * (z k * (conj (z m) * conj (z n)))) +
        (if i = m then 1 else 0) * (z j * (z k * (conj (z l) * conj (z n)))) +
        (if i = n then 1 else 0) * (z j * (z k * (conj (z l) * conj (z m)))) := by
    have u := (tempConj m).fun_mul (tempConj n)
    have v := (tempConj l).fun_mul u
    rw [dBar_mul i (temperate_coord j) ((temperate_coord k).fun_mul v),
      dBar_mul i (temperate_coord k) v, dBar_mul i (tempConj l) u,
      dBar_mul i (tempConj m) (tempConj n), dBar_coord, dBar_coord,
      dBar_conj, dBar_conj, dBar_conj]
    ring
  simp only [map_mul, mul_assoc]
  rw [avg_dBar i ((temperate_coord j).fun_mul ((temperate_coord k).fun_mul
      ((tempConj l).fun_mul ((tempConj m).fun_mul (tempConj n))))),
    funext h, avg_add ((tc _ m n).fun_add (tc _ l n)) (tc _ l m),
    avg_add (tc _ m n) (tc _ l n), avg_mul, avg_mul, avg_mul,
    average_four, average_four, average_four]
  simp only [sixPairings, mul_add, ite_mul, one_mul, zero_mul, ← ite_and]

/-- For three amplitudes and three conjugates each matching contributes the product
of three mean squares. The complex scales may be zero. -/
theorem average_six_scaled (s : ι → ℂ) (i j k l m n : ι) :
    average (fun z => s i * z i * (s j * z j * (s k * z k)) *
      conj (s l * z l * (s m * z m * (s n * z n)))) =
      ((‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2) : ℝ) : ℂ) * sixPairings i j k l m n := by
  have h (z : ι → ℂ) :
      s i * z i * (s j * z j * (s k * z k)) * conj (s l * z l * (s m * z m * (s n * z n))) =
      (s i * (s j * s k) * conj (s l * (s m * s n))) *
        (z i * (z j * z k) * conj (z l * (z m * z n))) := by
    simp only [map_mul]
    ring
  simp only [h]
  rw [avg_mul, average_six, ← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul,
    Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [sixPairings, mul_add]
  repeat' apply congrArg₂ (· + ·)
  all_goals
    split
    · rename_i hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      ac_rfl
    · simp

/-- A cubic monomial with one conjugate also reduces to the sixth moment.
The two conjugated slots change sides in the list of matchings. -/
theorem average_mixed_mul_conj_scaled (s : ι → ℂ) (i j k l m n : ι) :
    average (fun z => (s i * z i * (s j * z j) * conj (s k * z k)) *
      conj (s l * z l * (s m * z m) * conj (s n * z n))) =
      ((‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s n‖ ^ 2) : ℝ) : ℂ) * sixPairings i j n l m k := by
  rw [← average_six_scaled]
  apply congrArg average
  funext z
  simp only [map_mul, starRingEnd_self_apply]
  ring

omit [DecidableEq ι] in
/-- The sixth absolute moment of a single mode is six times the cube of its mean square. -/
theorem mean_sixth_power (i : ι) (a : ℂ) :
    (∫ z : ι → ℂ, gaussian 0 1 z * ‖a * z i‖ ^ 6) = 6 * ‖a‖ ^ 6 := by
  classical
  have h (w : ℂ) : ((‖w‖ ^ 6 : ℝ) : ℂ) = w * (w * w) * conj (w * (w * w)) := by
    rw [Complex.mul_conj', Complex.ofReal_pow, norm_mul, norm_mul]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  conv_lhs => simp only [Complex.ofReal_mul, h]
  rw [← average, average_six_scaled (fun _ => a)]
  norm_num [sixPairings]
  ring

/-- The sum of the six entries with permuted indices, without a factor of one sixth. -/
def permutationSum (B : ι → ι → ι → ℂ) (i j k : ι) : ℂ :=
  B i j k + B i k j + (B j i k + B k i j) + (B j k i + B k j i)

private theorem contract (B : ι → ι → ι → ℂ) (i j k : ι) :
    (∑ l, ∑ m, ∑ n, B l m n * sixPairings i j k l m n) = permutationSum B i j k := by
  simp [sixPairings, permutationSum, mul_add, sum_add_distrib, mul_ite, ite_and, sum_ite_irrel]

omit [DecidableEq ι]

/-- The cubic amplitude with coefficients on ordered triples of modes. -/
noncomputable def triple (A : ι → ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, A i j k * (z i * (z j * z k))

private theorem tempProduct (s : ι → ℂ) (i j k : ι) :
    (fun z : ι → ℂ => s i * z i * (s j * z j * (s k * z k))).HasTemperateGrowth := by
  have t (a : ι) := (Function.HasTemperateGrowth.const (s a)).fun_mul (temperate_coord a)
  exact (t i).fun_mul ((t j).fun_mul (t k))

private theorem tempConjugate (hf : f.HasTemperateGrowth) :
    (fun z => conj (f z)).HasTemperateGrowth :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp hf

private theorem avg_sum_three {F : ι → ι → ι → (ι → ℂ) → ℂ}
    (h : ∀ i j k, (F i j k).HasTemperateGrowth) :
    average (fun z => ∑ i, ∑ j, ∑ k, F i j k z) = ∑ i, ∑ j, ∑ k, average (F i j k) := by
  rw [avg_sum (fun i => .sum fun j _ => .sum fun k _ => h i j k)]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum (fun j => .sum fun k _ => h i j k)]
  exact sum_congr rfl fun j _ => avg_sum (h i j)

/-- The cubic amplitude has zero mean at any mode scales. -/
theorem average_triple_scaled (A : ι → ι → ι → ℂ) (s : ι → ℂ) :
    average (fun z => triple A (fun i => s i * z i)) = 0 := by
  classical
  have h (i j k : ι) : average (fun z => z i * (z j * z k)) = 0 := by
    have d (z : ι → ℂ) : dBar i (fun z => z j * z k) z = 0 := by
      rw [dBar_mul i (temperate_coord j) (temperate_coord k), dBar_coord, dBar_coord]
      simp
    rw [avg_dBar i ((temperate_coord j).fun_mul (temperate_coord k)), funext d, avg_const]
  have e (i j k : ι) (z : ι → ℂ) : s i * z i * (s j * z j * (s k * z k)) =
      s i * (s j * s k) * (z i * (z j * z k)) := by ring
  unfold triple
  rw [avg_sum_three (fun i j k => (Function.HasTemperateGrowth.const (A i j k)).fun_mul
    (tempProduct s i j k))]
  simp only [e, avg_mul, h, mul_zero, sum_const_zero]

private theorem triple_contraction (B : ι → ι → ι → ℂ) (s : ι → ℂ) (i j k : ι) :
    average (fun z => s i * z i * (s j * z j * (s k * z k)) *
      conj (triple B (fun a => s a * z a))) =
      ((‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2) : ℝ) : ℂ) * conj (permutationSum B i j k) := by
  classical
  have h (z : ι → ℂ) :
      s i * z i * (s j * z j * (s k * z k)) * conj (triple B (fun a => s a * z a)) =
      ∑ l, ∑ m, ∑ n, conj (B l m n) * (s i * z i * (s j * z j * (s k * z k)) *
        conj (s l * z l * (s m * z m * (s n * z n)))) := by
    simp only [triple, map_sum, map_mul, mul_sum, mul_left_comm (conj (B _ _ _))]
  have ht (l m n : ι) := (Function.HasTemperateGrowth.const (conj (B l m n))).fun_mul
    ((tempProduct s i j k).fun_mul (tempConjugate (tempProduct s l m n)))
  simp only [h]
  rw [avg_sum_three ht]
  simp only [avg_mul, average_six_scaled]
  simp only [mul_left_comm (conj (B _ _ _)), ← mul_sum]
  rw [contract]
  simp only [permutationSum, map_add]

/-- Interference of two cubic amplitudes with arbitrary complex coefficients.
Each ordered triple is weighted by the product of its three mean squares. -/
theorem average_triple_mul_conj_scaled (A B : ι → ι → ι → ℂ) (s : ι → ℂ) :
    average (fun z => triple A (fun i => s i * z i) * conj (triple B (fun i => s i * z i))) =
      ∑ i, ∑ j, ∑ k, A i j k * (((‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2) : ℝ) : ℂ) *
        conj (permutationSum B i j k)) := by
  have t : (fun z : ι → ℂ => triple B (fun i => s i * z i)).HasTemperateGrowth :=
    .sum fun i _ => .sum fun j _ => .sum fun k _ =>
      (Function.HasTemperateGrowth.const (B i j k)).fun_mul (tempProduct s i j k)
  have ht (i j k : ι) := (Function.HasTemperateGrowth.const (A i j k)).fun_mul
    ((tempProduct s i j k).fun_mul (tempConjugate t))
  have h (z : ι → ℂ) :
      triple A (fun i => s i * z i) * conj (triple B (fun i => s i * z i)) =
      ∑ i, ∑ j, ∑ k, A i j k * (s i * z i * (s j * z j * (s k * z k)) *
        conj (triple B (fun a => s a * z a))) := by
    simp only [triple, sum_mul, mul_assoc]
  simp only [h]
  rw [avg_sum_three ht]
  simp only [avg_mul, triple_contraction]

/-- For symmetric coefficients, all six permutations contribute equally to the variance.
The two adjacent swaps generate all permutations of three indices. -/
theorem triple_variance_scaled (A : ι → ι → ι → ℂ)
    (h₁₂ : ∀ i j k, A i j k = A j i k) (h₂₃ : ∀ i j k, A i j k = A i k j) (s : ι → ℂ) :
    (∫ z, gaussian 0 1 z * ‖triple A (fun i => s i * z i)‖ ^ 2) =
      6 * ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * (‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2)) := by
  have hp (i j k : ι) : permutationSum A i j k = 6 * A i j k := by
    rw [permutationSum, ← h₁₂ j k i, ← h₂₃ j i k, ← h₁₂ i k j, ← h₁₂ i j k, ← h₂₃ i j k]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, mul_sum,
    Complex.ofReal_pow, ← Complex.mul_conj']
  rw [← average, average_triple_mul_conj_scaled]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [hp, map_mul, map_ofNat]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- Two cubic amplitudes share the term `x²y` but have different pure cubes.
Only their common term interferes. Equal unit coefficients give 20 and opposite ones give 12. -/
theorem two_mode_interference (a b : ℂ) :
    (∫ z : Bool → ℂ, gaussian 0 1 z *
      ‖a * (z false ^ 3 + z false ^ 2 * z true) +
        b * (z true ^ 3 + z true * z false ^ 2)‖ ^ 2) =
      6 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * ‖a + b‖ ^ 2 := by
  let A : Bool → Bool → Bool → ℂ :=
    fun i j k => if i then (if j = k then b else 0) else (if j then 0 else a)
  have h (z : Bool → ℂ) :
      a * (z false ^ 3 + z false ^ 2 * z true) + b * (z true ^ 3 + z true * z false ^ 2) =
        triple A z := by
    simp [triple, A]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [h, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj']
  rw [← average]
  have e := average_triple_mul_conj_scaled A A (fun _ => 1)
  simp [A, permutationSum] at e
  rw [e]
  push_cast
  rw [map_add]
  ring

end Triples

end PhyslibColdAtoms.ClassicalField.GaussianPairs
