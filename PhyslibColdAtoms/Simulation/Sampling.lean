/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Moments.Variance

/-!
# How many runs a mean needs

## Overview

A stochastic simulation gives one possible history per run. Means over `R` independent runs scatter
by `√(v/R)`, `v` the variance of one run. For a quantity per atom, `v` itself falls like `1/N` if
the atoms are nearly independent. The number of runs for a wanted accuracy then falls with the
number of atoms, and pays for one power of `N` in the cost of a run.

## Key results

* `variance_mean` : the variance of the mean is `v/R`.
* `prob_mean_ge` : the mean is off by `ε` or more with probability at most `v/(R ε²)`.
* `runs_enough` : `R ≥ v/(δ ε²)` runs are off by less than `ε` with probability at least `1 - δ`.
* `total_cost_le` : if one run costs at most `K N^a` and `v ≤ c/N`, then runs of a total cost of at
  most `K (c/(δ ε²)) N^{a-1} + K N^a` are enough.

The bound `v ≤ c/N` is a hypothesis. It fails for the number of atoms in a condensate near its
onset, whose fluctuations do not average out in a larger gas in this way.
-/

namespace PhyslibColdAtoms.Simulation

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : ℕ} {X : Fin R → Ω → ℝ} {v m ε : ℝ}

/-- Mean over the runs. -/
noncomputable def runMean (X : Fin R → Ω → ℝ) (ω : Ω) : ℝ := (R : ℝ)⁻¹ * ∑ i, X i ω

theorem memLp_runMean (hX : ∀ i, MemLp (X i) 2 P) : MemLp (runMean X) 2 P :=
  (memLp_finsetSum univ fun i _ => hX i).const_mul _

/-- **Variance of the mean over `R` independent runs.** -/
theorem variance_mean (hR : R ≠ 0) (hX : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, Var[X i; P] = v) :
    Var[runMean X; P] = v / R := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR
  have h : Var[fun ω => ∑ i, X i ω; P] = R * v := by
    have h1 := IndepFun.variance_sum (s := univ) (fun i _ => hX i)
      (fun i _ j _ hij => hi hij)
    rw [show (fun ω => ∑ i, X i ω) = ∑ i, X i by ext ω; simp, h1]
    simp [hv]
  unfold runMean
  rw [variance_const_mul, h]
  field_simp

theorem mean_runMean (hR : R ≠ 0) (hX : ∀ i, MemLp (X i) 2 P) (hm : ∀ i, ∫ ω, X i ω ∂P = m) :
    ∫ ω, runMean X ω ∂P = m := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR
  unfold runMean
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
  simp [hm, hR']

/-- **Probability of a large error** (Chebyshev). -/
theorem prob_mean_ge (hR : R ≠ 0) (hX : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, Var[X i; P] = v)
    (hm : ∀ i, ∫ ω, X i ω ∂P = m) (hε : 0 < ε) :
    P {ω | ε ≤ |runMean X ω - m|} ≤ ENNReal.ofReal (v / (R * ε ^ 2)) := by
  have h := meas_ge_le_variance_div_sq (memLp_runMean hX) hε
  rwa [mean_runMean hR hX hm, variance_mean hR hX hi hv, div_div] at h

/-- **Runs that are enough** for the error `ε` with probability `1 - δ`. -/
theorem runs_enough {δ : ℝ} (hR : R ≠ 0) (hX : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, Var[X i; P] = v)
    (hm : ∀ i, ∫ ω, X i ω ∂P = m) (hε : 0 < ε) (hδ : 0 < δ) (h : v / (δ * ε ^ 2) ≤ R) :
    P {ω | ε ≤ |runMean X ω - m|} ≤ ENNReal.ofReal δ := by
  refine (prob_mean_ge hR hX hi hv hm hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-- **Cost of the mean as the gas grows.** One run costs `C ≤ K N^a`, one run scatters by
`v ≤ c/N`, and `⌈v/(δε²)⌉` runs are made. The first term, all but the last run, has the exponent
`a - 1`. -/
theorem total_cost_le {N K a c δ C : ℝ} (hN : 0 < N) (hC0 : 0 ≤ C) (hC : C ≤ K * N ^ a)
    (hv0 : 0 ≤ v) (hv : v ≤ c / N) (hε : 0 < ε) (hδ : 0 < δ) :
    (⌈v / (δ * ε ^ 2)⌉₊ : ℝ) * C ≤ K * (c / (δ * ε ^ 2)) * N ^ (a - 1) + K * N ^ a := by
  have h1 : (⌈v / (δ * ε ^ 2)⌉₊ : ℝ) ≤ c / N / (δ * ε ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans
      (add_le_add_left (div_le_div_of_nonneg_right hv (by positivity)) 1)
  have h2 : 0 ≤ c / N / (δ * ε ^ 2) + 1 := le_trans (Nat.cast_nonneg _) h1
  calc _ ≤ (c / N / (δ * ε ^ 2) + 1) * (K * N ^ a) := mul_le_mul h1 hC hC0 h2
    _ = _ := by rw [Real.rpow_sub hN, Real.rpow_one]; field_simp

end PhyslibColdAtoms.Simulation
