/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A photon count bound for a moving atom

## Overview

When each photon changes the velocity, the next emission rate can depend
on the entire past. Let `p n t` be the chance of at least `n` completed
cycles by time `t`. Only paths with exactly `n` cycles can cross into level
`n+1` in one jump. Bounding that flow by the maximum rate times the mass
of level `n` bounds every count tail by the corresponding Poisson tail.

## Key results

* `BoundedFlux.le_poisson` gives the comparison for every level and time.
* `poisson_flux` attains equality at the constant maximum rate.
* `benchmark_tail_sharp` gives less than 0.000372 chance of at least
  76 completed cycles in 50 lifetimes at a rate of at most one per lifetime.
* `benchmark_range` also gives a lower bound at constant unit rate.

## Hypotheses

Start with no completed cycles. Use continuous count tails and a
differentiable forward equation in the open time interval. The flux
bound is on each level separately. A bound on the unconditional mean
rate alone would not suffice. No independence of waits or marks is used.
-/

namespace PhyslibColdAtoms.Doppler.Recoil
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

/-- Sufficient inequalities for level-crossing probabilities up to time
`T`. The upper derivative at level `k+1` is the rate cap times the mass
between successive tails. -/
structure BoundedFlux (p : ℕ → ℝ → ℝ) (Λ T : ℝ) : Prop where
  /-- The probability of a nonnegative count is at most one. -/
  base : ∀ t ∈ Icc 0 T, p 0 t ≤ 1
  /-- All positive levels start empty. -/
  start : ∀ k, p (k + 1) 0 ≤ 0
  /-- The probability of reaching a level has no jump in time. -/
  continuous : ∀ k, ContinuousOn (p (k + 1)) (Icc 0 T)
  /-- A path at level k can leave it at rate at most Λ. -/
  flow : ∀ k t, t ∈ Ioo 0 T →
    ∃ r, HasDerivAt (p (k + 1)) r t ∧ r ≤ Λ * (p k t - p (k + 1) t)

/-- Probability of at least n counts for a Poisson law with mean x ≥ 0. -/
def poissonTail (n : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ j ∈ Finset.range n, x ^ j / j.factorial

/-- The finite expression computes the tail of Mathlib's Poisson measure. -/
theorem poissonTail_eq (n : ℕ) (x : ℝ≥0) :
    poissonTail n x = (poissonMeasure x).real {k | n ≤ k} := by
  have e : {k | n ≤ k} = (⋃ k ∈ Finset.range n, ({k} : Set ℕ))ᶜ := by
    ext k
    simp
    constructor
    · intro h i hi; omega
    · intro h
      by_contra! hn
      exact h k hn rfl
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun k => ({k} : Set ℕ)) := by
    intro i hi j hj hij
    simp [hij]
  rw [e, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ,
    measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _), poissonTail,
    Finset.mul_sum]
  simp only [poissonMeasure_real_singleton, mul_div_assoc]

/-- Every count is nonnegative. -/
@[simp] theorem poissonTail_zero (x : ℝ) : poissonTail 0 x = 1 := by
  simp [poissonTail]

/-- With mean zero, no cycles have occurred. -/
@[simp] theorem poissonTail_initial (n : ℕ) : poissonTail (n + 1) 0 = 0 := by
  simp [poissonTail, Finset.sum_range_succ']

private theorem poly_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (k + 1), y ^ j / j.factorial)
      (∑ j ∈ Finset.range k, x ^ j / j.factorial) x := by
  induction k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    rw [Finset.sum_range_succ (n := k)]
    have d := ((hasDerivAt_id' x).fun_pow (k + 1)).div_const (↑(k + 1).factorial : ℝ)
    have d' : HasDerivAt (fun y : ℝ => y ^ (k + 1) / (k + 1).factorial)
        (x ^ k / k.factorial) x := by
      refine d.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
      have hp : 0 < (↑(k + 1) : ℝ) := by positivity
      field_simp
    simpa only [Finset.sum_range_succ (n := k + 1)] using ih.fun_add d'

/-- For fixed intensity the crossing flux is exactly the rate times
the probability of the preceding level. -/
theorem poisson_deriv (k : ℕ) (Λ t : ℝ) :
    HasDerivAt (fun s => poissonTail (k + 1) (Λ * s))
      (Λ * (poissonTail k (Λ * t) - poissonTail (k + 1) (Λ * t))) t := by
  have d := (hasDerivAt_id' t).const_mul Λ
  have hp := (poly_deriv k (Λ * t)).comp t d
  refine ((d.fun_neg.exp.fun_mul hp).const_sub 1).congr_deriv ?_
  simp only [Function.comp_apply, poissonTail]
  ring

/-- The constant-rate law satisfies all the conditions at equality. -/
theorem poisson_flux (Λ T : ℝ) :
    BoundedFlux (fun n t => poissonTail n (Λ * t)) Λ T where
  base _ _ := by simp
  start _ := by simp
  continuous k t _ := (poisson_deriv k Λ t).continuousAt.continuousWithinAt
  flow k t _ := ⟨_, poisson_deriv k Λ t, le_rfl⟩

/-- If a difference of two crossing probabilities starts nonpositive
and has derivative at most −Λ times itself, it remains nonpositive. -/
theorem flux_comparison {f : ℝ → ℝ} {Λ T t : ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 ≤ 0)
    (hd : ∀ s ∈ Ioo 0 T, ∃ r, HasDerivAt f r s ∧ r ≤ -Λ * f s)
    (ht : t ∈ Icc 0 T) : f t ≤ 0 := by
  let g := fun s => Real.exp (Λ * s) * f s
  have hg : ∀ s ∈ interior (Icc 0 T), ∃ r, HasDerivAt g r s ∧ r ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨r, hr, hb⟩ := hd s hs
    refine ⟨_, ((hasDerivAt_id' s).const_mul Λ).exp.fun_mul hr, ?_⟩
    linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (Λ * s)).le]
  have hm : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (ContinuousOn.mul _ hc)
    · intro s hs
      obtain ⟨_, d, _⟩ := hg s hs
      exact d.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_, d, h⟩ := hg s hs
      change deriv g s ≤ 0
      rwa [d.deriv]
    · fun_prop
  have hh := hm (show 0 ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hh
  exact nonpos_of_mul_nonpos_right (hh.trans h0) (Real.exp_pos _)

variable {p : ℕ → ℝ → ℝ} {Λ T t : ℝ}

/-- A process with bounded crossing flux is stochastically dominated
by a Poisson count at the maximum rate. -/
theorem BoundedFlux.le_poisson (h : BoundedFlux p Λ T) (hΛ : 0 ≤ Λ) (n : ℕ)
    (ht : t ∈ Icc 0 T) : p n t ≤ poissonTail n (Λ * t) := by
  induction n generalizing t with
  | zero => simpa using h.base t ht
  | succ n ih =>
    rw [← sub_nonpos]
    refine flux_comparison (f := fun s => p (n + 1) s - poissonTail (n + 1) (Λ * s))
      (Λ := Λ) ((h.continuous n).sub ?_) ?_ ?_ ht
    · exact fun s _ => (poisson_deriv n Λ s).continuousAt.continuousWithinAt
    · simpa using h.start n
    · intro s hs
      obtain ⟨r, hr, hb⟩ := h.flow n s hs
      refine ⟨_, hr.fun_sub (poisson_deriv n Λ s), ?_⟩
      linarith [mul_le_mul_of_nonneg_left (ih (Ioo_subset_Icc_self hs)) hΛ]

private theorem mass_step {x : ℝ} (hx : 0 ≤ x) (n j : ℕ) :
    Real.exp (-x) * x ^ (j + n) / (j + n).factorial ≤
      Real.exp (-x) * x ^ n / n.factorial * (x / (n + 1)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    calc
      _ = Real.exp (-x) * x ^ (j + n) / (j + n).factorial * (x / ((↑(j + n) : ℝ) + 1)) := by
          rw [div_mul_div_comm, mul_comm (↑(j + n).factorial : ℝ), mul_assoc]
      _ ≤ Real.exp (-x) * x ^ n / n.factorial * (x / (n + 1)) ^ j *
          (x / (n + 1)) :=
        mul_le_mul ih (div_le_div_of_nonneg_left hx (by positivity)
          (by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)
          (by positivity)
      _ = _ := mul_assoc _ _ _

/-- For a threshold above the mean, the first term of the Poisson
tail times a geometric correction bounds the full tail. This avoids
subtracting nearly equal numbers at very small probabilities. -/
theorem poissonTail_geometric {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : x < n + 1) :
    poissonTail n x ≤ Real.exp (-x) * x ^ n / n.factorial * (1 - x / (n + 1))⁻¹ := by
  have hp : HasSum (fun j : ℕ => Real.exp (-x) * x ^ (j + n) / (j + n).factorial)
      (poissonTail n x) := by
    have h : HasSum (fun j : ℕ => Real.exp (-x) * x ^ j / j.factorial) 1 :=
      hasSum_one_poissonMeasure (⟨x, hx⟩ : ℝ≥0)
    rw [poissonTail, Finset.mul_sum]
    simp only [← mul_div_assoc]
    exact (hasSum_nat_add_iff' n).mpr h
  have hr : x / (n + 1) < 1 := by rwa [div_lt_one (by positivity)]
  exact hasSum_le (mass_step hx n) hp
    ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem finite_check :
    let S := ∑ j ∈ Finset.range 76, (50 : ℝ) ^ j / j.factorial
    (1 - 372 / 1000000) * (2.7182818286 : ℝ) ^ 50 < S ∧
      S < (1 - 3719 / 10000000) * (2.7182818283 : ℝ) ^ 50 := by
  intro S
  unfold S
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4096 in
/-- The exact worst-case crossing probability for 76 counts in 50
lifetimes is less than 0.000372. Only an upper bound on e is needed. -/
theorem benchmark_tail_sharp (h : BoundedFlux p 1 50) :
    p 76 50 < 372 / 1000000 := by
  have e : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
  have hb := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 50
  refine lt_of_le_of_lt (h.le_poisson zero_le_one 76 ⟨by norm_num, le_rfl⟩) ?_
  rw [one_mul, poissonTail, Real.exp_neg, e, sub_lt_comm, lt_inv_mul_iff₀ (by positivity)]
  rw [mul_comm (Real.exp 1 ^ 50)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0 : ℝ) ≤ 1 - 372 / 1000000)) finite_check.1

set_option maxRecDepth 4096 in
/-- The Poisson tail governing the general bound lies in an interval
of width one in ten million. -/
theorem benchmark_range :
    3719 / 10000000 < poissonTail 76 50 ∧ poissonTail 76 50 < 372 / 1000000 := by
  constructor
  · have e : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283)
      Real.exp_one_gt_d9.le 50
    rw [poissonTail, Real.exp_neg, e, lt_sub_comm, inv_mul_lt_iff₀ (by positivity)]
    rw [mul_comm (Real.exp 1 ^ 50)]
    exact lt_of_lt_of_le finite_check.2
      (mul_le_mul_of_nonneg_left hb (by norm_num))
  · simpa only [one_mul] using benchmark_tail_sharp (poisson_flux 1 50)

/-- A budget of three in a thousand suffices for 76 or more cycles. -/
theorem benchmark_tail (h : BoundedFlux p 1 50) :
    p 76 50 < 3 / 1000 := (benchmark_tail_sharp h).trans (by norm_num)

end
end PhyslibColdAtoms.Doppler.Recoil
