/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A local upper bound for the binomial law

## Overview

At the empirical success rate, monotonicity of the Stirling sequence bounds
the largest possible mass of an interior count. A change of success rate
costs an exponential factor. The binary Pinsker inequality controls this
factor using only the deviation of the count from its mean.

## Key results

* `BellLaw.binMass_peak` bounds the mass at its maximising parameter.
* `BellLaw.binMass_gaussian` gives a finite Gaussian upper envelope on the
  high side of the mean.

## Hypotheses

The count lies strictly between zero and the number of trials.
The Gaussian envelope assumes a positive success probability at most
the observed fraction of successes. It uses no limit approximation.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Real Stirling
noncomputable section

private theorem binary_log_bound {q x : ℝ} (hq : 0 < q) (hqx : q ≤ x) (hx : x < 1) :
    x * (log q - log x) + (1 - x) * (log (1 - q) - log (1 - x)) + 2 * (x - q)^2 ≤ 0 := by
  let f := fun t : ℝ => x * (log t - log x) +
    (1 - x) * (log (1 - t) - log (1 - x)) + 2 * (x - t)^2
  let g := fun t : ℝ => (x - t) * (1 - 2 * t)^2 / (t * (1 - t))
  have hd (t : ℝ) (ht : t ∈ Set.Icc q x) : HasDerivAt f (g t) t := by
    have ht₀ := hq.trans_le ht.1
    have ht₁ := sub_pos.mpr (ht.2.trans_lt hx)
    have h₁ := ((Real.hasDerivAt_log ht₀.ne').sub_const (log x)).const_mul x
    have h₂ := ((((hasDerivAt_id' t).const_sub 1).log ht₁.ne').sub_const
      (log (1 - x))).const_mul (1 - x)
    have h₃ := (((hasDerivAt_id' t).const_sub x).pow 2).const_mul 2
    convert (h₁.add h₂).add h₃ using 1
    dsimp [g]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc q x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc q x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hh : t ∈ Set.Icc q x := interior_subset ht
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) (sq_nonneg _))
      (mul_nonneg (hq.le.trans hh.1) (sub_nonneg.mpr (hh.2.trans hx.le)))
  have h := hm (Set.left_mem_Icc.mpr hqx) (Set.right_mem_Icc.mpr hqx) hqx
  simpa [f] using h

private theorem peak_identity {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    binMass n ((k : ℝ) / n) k * √(2 * k) * √(2 * ((n : ℝ) - k)) *
      stirlingSeq k * stirlingSeq (n - k) = √(2 * n) * stirlingSeq n := by
  have hl : 0 < n - k := Nat.sub_pos_of_lt hn
  have hn₀ := hk.trans hn
  have hk₁ : (0 : ℝ) < k := by exact_mod_cast hk
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hl₁ : (0 : ℝ) < ↑(n - k) := by exact_mod_cast hl
  have ha : ((n : ℝ) / exp 1) * (k / (n : ℝ)) = k / exp 1 := by field_simp
  have hb : ((n : ℝ) / exp 1) * (1 - k / (n : ℝ)) = ↑(n - k) / exp 1 := by
    rw [Nat.cast_sub hn.le]
    field_simp
  have hp : ((n : ℝ) / exp 1)^n * (k / (n : ℝ))^k * (1 - k / (n : ℝ))^(n - k) =
      ((k : ℝ) / exp 1)^k * (↑(n - k) / exp 1)^(n - k) := by
    rw [← ha, ← hb, mul_pow, mul_pow]
    have he : ((n : ℝ) / exp 1)^n = ((n : ℝ) / exp 1)^k * ((n : ℝ) / exp 1)^(n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hn.le]
    rw [he]
    ring
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfl : (0 : ℝ) < (n-k).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [← Nat.cast_sub hn.le, binMass, Nat.cast_choose ℝ hn.le]
  unfold stirlingSeq
  field_simp at hp ⊢
  exact hp

/-- The binomial mass at its empirical success rate is at most the
reciprocal of the Gaussian normalisation at that rate. -/
theorem binMass_peak {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    binMass n ((k : ℝ) / n) k * √(2 * π * k * ((n : ℝ) - k) / n) ≤ 1 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hk.trans hn
  have hl₀ : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hn)
  have hq : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn₀).mpr (by exact_mod_cast hn.le)⟩
  have hsk := sqrt_pi_le_stirlingSeq hk.ne'
  have hk₀ : 0 < stirlingSeq k := lt_of_lt_of_le (by positivity) hsk
  have hs : stirlingSeq n ≤ stirlingSeq k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans hn).ne'
    exact stirlingSeq'_antitone (Nat.le_of_succ_le_succ hn.le)
  have hr : √(2 * π * k * ((n : ℝ) - k) / n) * √(2 * n) =
      √(2 * k) * √(2 * ((n : ℝ) - k)) * √π := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < √(2 * (n : ℝ)) by positivity)
  rw [mul_assoc, hr, one_mul, ← mul_assoc, ← mul_assoc]
  apply le_of_mul_le_mul_right _ hk₀
  have hmass := binMass_nonneg hq n k
  calc
    _ = binMass n ((k : ℝ) / n) k * √(2 * k) * √(2 * ((n : ℝ) - k)) *
        stirlingSeq k * √π := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sqrt_pi_le_stirlingSeq (Nat.sub_pos_of_lt hn).ne') (by positivity)
    _ = _ := peak_identity hk hn
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- A finite local bound above the mean. The exponential uses the worst
possible standard deviation of a binomial count, namely `√n / 2`. -/
theorem binMass_gaussian {n k : ℕ} {q : ℝ} (hk : 0 < k) (hn : k < n)
    (hq : 0 < q) (hle : q ≤ (k : ℝ) / n) :
    binMass n q k * √(2 * π * k * ((n : ℝ) - k) / n) ≤
      exp (-((2 / √(n : ℝ)) * (k - n * q))^2 / 2) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hk.trans hn
  let x : ℝ := k / (n : ℝ)
  have hx : x < 1 := (div_lt_one hn₀).mpr (by exact_mod_cast hn)
  have hx₀ : 0 < x := hq.trans_le hle
  have hx₁ := sub_pos.mpr hx
  have hq₁ := sub_pos.mpr (hle.trans_lt hx)
  let z := (k : ℝ) * (log q - log x) +
    ↑(n - k) * (log (1 - q) - log (1 - x))
  have hm : binMass n q k = binMass n x k * exp z := by
    rw [binMass, binMass, show exp z = _ from exp_add _ _, exp_nat_mul, exp_nat_mul,
      exp_sub, exp_sub, exp_log hq, exp_log hx₀, exp_log hq₁, exp_log hx₁,
      div_pow q x, div_pow (1 - q) (1 - x)]
    field_simp
  have he : z ≤ -((2 / √(n : ℝ)) * (k - n * q))^2 / 2 := by
    have h := mul_nonpos_of_nonneg_of_nonpos hn₀.le (binary_log_bound hq hle hx)
    have heq : -((2 / √(n : ℝ)) * (k - n * q))^2 / 2 = -(2 * n * (x - q)^2) := by
      rw [mul_pow, div_pow, sq_sqrt hn₀.le]
      dsimp [x]
      field_simp
    have hnx : (n : ℝ) * x = k := by dsimp [x]; field_simp
    rw [heq]
    dsimp [z]
    rw [Nat.cast_sub hn.le]
    change ↑n * (x * (log q - log x) + (1 - x) * (log (1 - q) - log (1 - x)) +
      2 * (x - q)^2) ≤ 0 at h
    rw [mul_add, mul_add, ← mul_assoc, hnx, ← mul_assoc _ (1 - x), mul_sub (n : ℝ) 1 x, mul_one, hnx] at h
    linarith only [h]
  rw [hm, mul_right_comm]
  exact (mul_le_of_le_one_left (exp_pos z).le (binMass_peak hk hn)).trans (exp_le_exp.mpr he)

end
end PhyslibColdAtoms.Scattering.BellLaw
