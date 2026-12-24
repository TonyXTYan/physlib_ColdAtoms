/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PhyslibColdAtoms.BoseGas.Occupation

/-!
# Bosons in one level as independent clusters

## Overview

The atoms of an ideal Bose gas in one level can be drawn as **independent** clusters: the number of
clusters of `l` atoms is a Poisson number with the mean `qˡ/l`, `q = e^{-(E-μ)/k_BT}`. These are the
cycles of the permutations in Feynman's picture of the Bose gas. The bunching of bosons is then
carried by the atoms that share a cluster.

A number is described by its generating function `G(z)`, the mean of `zⁿ`: `e^{λ(z - 1)}` for a
Poisson number with mean `λ`, `e^{λ(zˡ - 1)}` for `l` times one, and products for sums of
independent numbers.

## Key results

* `hasProd_clusters` : all clusters together have the generating function `(1 - q)/(1 - qz)`.
* `hasSum_occupation` : this is that of the weights `(1 - q) qⁿ`, the Bose occupation.
* `hasSum_cluster_atoms`, `hasSum_cluster_partners` : the clusters hold `n̄ = q/(1 - q)` atoms in
  the mean, and `n̄²` ordered pairs of atoms sit in the same cluster. An atom has `n̄` partners.
* `hasSum_cluster_number`, `one_sub_inv_one_add` : there are `log(1 + n̄)` clusters in the mean.
-/

namespace PhyslibColdAtoms

open Real

/-- Generating function of the atoms in clusters of `l` atoms. -/
noncomputable def clusterGen (q z : ℝ) (l : ℕ) : ℝ := exp (q ^ l / l * (z ^ l - 1))

variable {q z : ℝ}

/-- `∑ₗ qˡ/l = -log(1 - q)`, the sum from `l = 1`. -/
theorem hasSum_log {y : ℝ} (hy : |y| < 1) :
    HasSum (fun l : ℕ => y ^ (l + 1) / (l + 1 : ℕ)) (-log (1 - y)) := by
  simpa using hasSum_pow_div_log_of_abs_lt_one hy

/-- **Independent clusters make the Bose occupation.** -/
theorem hasProd_clusters (hq0 : 0 ≤ q) (hq : q < 1) (hz : |z| ≤ 1) :
    HasProd (fun l : ℕ => clusterGen q z (l + 1)) ((1 - q) / (1 - q * z)) := by
  have h1 : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have h2 : |q * z| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt h1
  have h3 := ((hasSum_log h2).sub (hasSum_log h1)).rexp
  have p1 : 0 < 1 - q := by linarith
  have p2 : 0 < 1 - q * z := by linarith [(abs_lt.1 h2).2]
  have e : exp (-log (1 - q * z) - -log (1 - q)) = (1 - q) / (1 - q * z) := by
    rw [show -log (1 - q * z) - -log (1 - q) = log (1 - q) - log (1 - q * z) by ring, exp_sub,
      exp_log p1, exp_log p2]
  rw [e] at h3
  refine h3.congr_fun fun l => ?_
  simp only [Function.comp, clusterGen]
  congr 1
  rw [mul_pow]; ring

/-- Generating function of the weights `(1 - q) qⁿ`. -/
theorem hasSum_occupation (hq0 : 0 ≤ q) (hq : q < 1) (hz : |z| ≤ 1) :
    HasSum (fun n : ℕ => (1 - q) * q ^ n * z ^ n) ((1 - q) / (1 - q * z)) := by
  have h2 : ‖q * z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right hq0 hz).trans_lt hq
  have h := (hasSum_geometric_of_norm_lt_one h2).mul_left (1 - q)
  rw [← div_eq_mul_inv] at h
  exact h.congr_fun fun n => by rw [mul_pow]; ring

/-- **Atoms in clusters**: `∑ₗ l · qˡ/l = q/(1 - q)`. -/
theorem hasSum_cluster_atoms (hq0 : 0 ≤ q) (hq : q < 1) :
    HasSum (fun l : ℕ => (l + 1 : ℕ) * (q ^ (l + 1) / (l + 1 : ℕ))) (q / (1 - q)) := by
  have h := (hasSum_geometric_of_lt_one hq0 hq).mul_left q
  rw [← div_eq_mul_inv] at h
  refine h.congr_fun fun l => ?_
  have : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- **Bunching**: the mean number of ordered pairs of atoms in the same cluster is the square of the
mean number of atoms, so an atom has as many partners as the level has atoms. -/
theorem hasSum_cluster_partners (hq0 : 0 ≤ q) (hq : q < 1) :
    HasSum (fun l : ℕ => ((l + 1 : ℕ) * ((l + 1 : ℕ) - 1) : ℝ) * (q ^ (l + 1) / (l + 1 : ℕ)))
      ((q / (1 - q)) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hq0] : ‖q‖ < 1)).mul_left q
  have e : q * (q / (1 - q) ^ 2) = (q / (1 - q)) ^ 2 := by rw [div_pow]; ring
  rw [e] at h
  refine h.congr_fun fun l => ?_
  have : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; push_cast; ring

/-- `1 - q = 1/(1 + n̄)` for `n̄ = q/(1 - q)`. -/
theorem one_sub_inv_one_add (hq : q < 1) : 1 - q = (1 + q / (1 - q))⁻¹ := by
  have : 1 - q ≠ 0 := by linarith
  field_simp; ring

/-- **Number of clusters** in the mean: `log(1 + n̄)`. -/
theorem hasSum_cluster_number (hq0 : 0 ≤ q) (hq : q < 1) :
    HasSum (fun l : ℕ => q ^ (l + 1) / (l + 1 : ℕ)) (log (1 + q / (1 - q))) := by
  have h := hasSum_log (by rwa [abs_of_nonneg hq0] : |q| < 1)
  rwa [one_sub_inv_one_add hq, log_inv, neg_neg] at h

/-- For a level at `x = (E - μ)/k_BT` the mean number is the Bose occupation. -/
theorem cluster_atoms_bose (x : ℝ) : exp (-x) / (1 - exp (-x)) = bose x := (bose_eq x).symm

end PhyslibColdAtoms
