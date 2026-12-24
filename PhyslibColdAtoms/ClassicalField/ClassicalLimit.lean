/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import PhyslibColdAtoms.BoseGas.Occupation

/-!
# Which modes may be treated as a classical field

## Overview

In thermal equilibrium a level with `x = (E - μ)/kT` holds `1/(eˣ - 1)` atoms on average. A classical
field gives `1/x` (`Modes.mean_normSq_ideal`). This file compares the two, without interactions.

## Key results

* `classical_sub_bose` : the classical value is too large, by less than half an atom, at every `x`.
* `classical_rel_error` : in a mode with `n` atoms the relative error is below `1/(2n)`, so `n ≥ 1/(2r)`
  is enough for an error below `r`.
* `inv_le_bose_add_half`, `bose_add_half_le` : `1/x` is much closer to `n + 1/2`, off by at most `x/12`.
  So `|c|²` stands for the number of atoms plus one half, as in the Wigner representation.
* `sum_classical_sub_bose` : with `M` modes the total is too large by less than `M/2` atoms.
* `variance_rel_error` : the classical variance `n²` misses the fraction `1/(1 + n)` of `n² + n`.
* `not_summable_classical` : without a cutoff the classical total is infinite as soon as the levels
  contain a sequence that rises at most linearly, as in any harmonic trap.
-/

namespace PhyslibColdAtoms.ClassicalField

open Real Finset

variable {x : ℝ}

/-- **The classical occupation is too large by less than half an atom.** -/
theorem classical_sub_bose (hx : 0 < x) : 0 < 1 / x - bose x ∧ 1 / x - bose x < 1 / 2 :=
  ⟨sub_pos.2 (bose_lt_inv hx), by linarith [inv_sub_half_lt_bose hx]⟩

/-- **The relative error in a mode with `n` atoms is below `1/(2n)`.** -/
theorem classical_rel_error (hx : 0 < x) : (1 / x - bose x) / bose x < 1 / (2 * bose x) := by
  have hb := bose_pos hx
  rw [div_lt_div_iff₀ hb (by positivity)]
  nlinarith [(classical_sub_bose hx).2]

/-- A mode with at least `1/(2r)` atoms has a relative error below `r`. -/
theorem classical_rel_error_lt (hx : 0 < x) {r : ℝ} (hr : 0 < r) (hn : 1 / (2 * r) ≤ bose x) :
    (1 / x - bose x) / bose x < r := by
  have hb := bose_pos hx
  refine (classical_rel_error hx).trans_le ?_
  rw [div_le_iff₀ (by positivity)] at hn ⊢
  linarith

/-- `1/x < n + 1/2`. -/
theorem inv_le_bose_add_half (hx : 0 < x) : 1 / x < bose x + 1 / 2 := by
  linarith [inv_sub_half_lt_bose hx]

/-- A function that starts at zero and has a nonnegative slope is nonnegative. -/
private theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (h : ∀ y, 0 ≤ y → 0 ≤ f' y) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    fun y hy => by rw [(hf y).deriv]; exact h y (interior_subset hy)
  have := hm Set.self_mem_Ici hy hy
  rwa [h0] at this

/-- **The classical value stands for `n + 1/2`**: `n + 1/2 ≤ 1/x + x/12`. -/
theorem bose_add_half_le (hx : 0 < x) : bose x + 1 / 2 ≤ 1 / x + x / 12 := by
  have d2 : ∀ y : ℝ, HasDerivAt (fun y => y ^ 2) (2 * y) y := fun y => by
    simpa using hasDerivAt_pow 2 y
  have dl : ∀ a y : ℝ, HasDerivAt (fun y => a * y) a y := fun a y => by
    simpa using (hasDerivAt_id' y).const_mul a
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ (2 + y ^ 2 - 2 * y) * exp y - 2 := fun y hy =>
    nonneg_of_deriv (f := fun y => (2 + y ^ 2 - 2 * y) * exp y - 2) (f' := fun y => y ^ 2 * exp y)
      (fun y => by
        refine (((((d2 y).const_add 2).fun_sub (dl 2 y)).fun_mul
          (hasDerivAt_exp y)).sub_const 2).congr_deriv ?_
        ring) (by simp) (fun y _ => by positivity) hy
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ (6 + y ^ 2 - 4 * y) * exp y - (2 * y + 6) := fun y hy =>
    nonneg_of_deriv (f := fun y => (6 + y ^ 2 - 4 * y) * exp y - (2 * y + 6))
      (f' := fun y => (2 + y ^ 2 - 2 * y) * exp y - 2) (fun y => by
        refine ((((d2 y).const_add 6).fun_sub (dl 4 y)).fun_mul
          (hasDerivAt_exp y)).fun_sub ((dl 2 y).add_const 6) |>.congr_deriv ?_
        ring) (by simp) h2 hy
  have h0 : 0 ≤ (12 + x ^ 2 - 6 * x) * exp x - (12 + x ^ 2 + 6 * x) :=
    nonneg_of_deriv (f := fun x => (12 + x ^ 2 - 6 * x) * exp x - (12 + x ^ 2 + 6 * x))
      (f' := fun y => (6 + y ^ 2 - 4 * y) * exp y - (2 * y + 6)) (fun y => by
        refine ((((d2 y).const_add 12).fun_sub (dl 6 y)).fun_mul
          (hasDerivAt_exp y)).fun_sub (((d2 y).const_add 12).fun_add (dl 6 y)) |>.congr_deriv ?_
        ring) (by simp) h1 hx.le
  have he := exp_sub_one_pos hx
  rw [bose, div_add_div _ _ he.ne' two_ne_zero, div_add_div _ _ hx.ne' (by norm_num),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **`M` modes hold less than `M/2` atoms too many** in the classical field. -/
theorem sum_classical_sub_bose {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) :
    0 < ∑ i ∈ s, 1 / x i - ∑ i ∈ s, bose (x i) ∧
      ∑ i ∈ s, 1 / x i - ∑ i ∈ s, bose (x i) < #s / 2 := by
  rw [← sum_sub_distrib]
  refine ⟨sum_pos (fun i hi => (classical_sub_bose (hx i hi)).1) hs, ?_⟩
  calc _ < ∑ _i ∈ s, (1 / 2 : ℝ) := sum_lt_sum_of_nonempty hs fun i hi => (classical_sub_bose (hx i hi)).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Fluctuations**: the variance of the occupation is `n(1 + n)`, and the classical `n²` misses the
fraction `1/(1 + n)` of it. -/
theorem variance_rel_error (hx : 0 < x) :
    (bose x * (1 + bose x) - bose x ^ 2) / (bose x * (1 + bose x)) = 1 / (1 + bose x) := by
  have hb := bose_pos hx
  field_simp
  ring

/-- **A classical field needs a cutoff**: if some sequence of levels rises at most linearly, the
classical occupations add up to infinity. -/
theorem not_summable_classical {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {a b : ℝ} (h : ∀ n, x n ≤ a * n + b) :
    ¬Summable fun n => 1 / x n := by
  intro hs
  have hc : 0 < |a| + |b| + 1 := by positivity
  have h1 : Summable fun n : ℕ => (|a| + |b| + 1) * (1 / x n) := hs.mul_left _
  refine (Real.not_summable_one_div_natCast) (.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hx 0
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (hx n), one_mul]
    refine (h n).trans ?_
    nlinarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b,
      mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity : (0 : ℝ) ≤ n)]

end PhyslibColdAtoms.ClassicalField
