/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.JumpClock

/-!
# Mean squared photon count before a stopping level

## Overview

Suppose the kick size is bounded. To estimate the squared Doppler
shift, using the largest allowed number of kicks throughout the
observation can be wasteful. At time t the expected square of the
count stopped at m is at most Λt + (Λt)², where Λ bounds the rate
only up to the stopping level.

The proof writes the square as a sum of consecutive odd numbers.
This gives an exact finite sum of weighted crossing probabilities.
The flux bound gives a differential inequality first for the mean,
then for the second moment.

## Key results

* `JumpLaw.stopped_second` bounds the second moment of the stopped
  count by that of a Poisson count at the maximum rate.

## Hypotheses

Nondecreasing counts start at zero and obey the level-crossing law.
No bound on the intensity after the stopping level is needed.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

open MeasureTheory Set
noncomputable section

-- b = 0 counts steps. For b = 2 the weights are 1, 3, 5, ...
private def weighted (p : ℕ → ℝ → ℝ) (b : ℝ) (m : ℕ) : ℝ → ℝ :=
  fun t => ∑ k ∈ Finset.range m, (1 + b * k) * p (k + 1) t

variable {p : ℕ → ℝ → ℝ} {Λ T t b : ℝ}

private theorem weighted_deriv (h : BoundedFlux p Λ T) (hb : 0 ≤ b)
    (m : ℕ) (ht : t ∈ Ioo 0 T) :
    ∃ r, HasDerivAt (weighted p b m) r t ∧
      r ≤ Λ * (p 0 t + b * weighted p 0 m t - (1 + b * m) * p m t) := by
  induction m with
  | zero =>
    refine ⟨0, ?_, by simp [weighted]⟩
    unfold weighted
    simpa using hasDerivAt_const t (0 : ℝ)
  | succ m ih =>
    obtain ⟨r, dr, hr⟩ := ih
    obtain ⟨v, dv, hv⟩ := h.flow m t ht
    refine ⟨r + (1 + b * m) * v, ?_, ?_⟩
    · unfold weighted at dr ⊢
      simpa only [Finset.sum_range_succ] using dr.fun_add (dv.const_mul (1 + b * m))
    · apply (add_le_add hr (mul_le_mul_of_nonneg_left hv
        (by positivity : 0 ≤ 1 + b * m))).trans
      simp only [weighted, Finset.sum_range_succ, Nat.cast_succ]
      exact le_of_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ}

private theorem weighted_le (h : BoundedFlux (countTail P N) Λ T) (hΛ : 0 ≤ Λ)
    (hb : 0 ≤ b) (m : ℕ) (ht : t ∈ Icc 0 T)
    (h₁ : ∀ s ∈ Ioo 0 T, b * weighted (countTail P N) 0 m s ≤ b * (Λ * s)) :
    weighted (countTail P N) b m t ≤ Λ * t + b / 2 * (Λ * t) ^ 2 := by
  rw [← sub_nonpos]
  refine flux_comparison (f := fun s => weighted (countTail P N) b m s -
    (Λ * s + b / 2 * (Λ * s) ^ 2)) (Λ := 0) ?_ ?_ ?_ ht
  · have hc : ContinuousOn (fun s => Λ * s) (Icc 0 T) :=
      continuousOn_const.mul continuousOn_id
    exact (continuousOn_finsetSum _ (fun k _ =>
      continuousOn_const.mul (h.continuous k))).sub
        (hc.add (continuousOn_const.mul (hc.pow 2)))
  · simp only [weighted, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
    exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (h.start k))
  · intro s hs
    obtain ⟨r, d, hr⟩ := weighted_deriv h hb m hs
    have dl := (hasDerivAt_id' s).const_mul Λ
    refine ⟨_, d.fun_sub (dl.fun_add ((dl.fun_pow 2).const_mul (b / 2))), ?_⟩
    have hl : 0 ≤ (1 + b * m) * countTail P N m s :=
      mul_nonneg (by positivity) measureReal_nonneg
    have hi := mul_le_mul_of_nonneg_left
      ((sub_le_self _ hl).trans (add_le_add (h.base _ (Ioo_subset_Icc_self hs)) (h₁ s hs))) hΛ
    norm_num
    linarith

variable [IsProbabilityMeasure P]

/-- The square of a stopped count is a bounded random variable. -/
theorem stopped_integrable (hm : Measurable (N t)) (m : ℕ) :
    Integrable (fun ω => (↑(min (N t ω) m) : ℝ) ^ 2) P := by
  have hy := (measurable_of_countable (fun n : ℕ => (↑(min n m) : ℝ) ^ 2)).comp hm
  refine (integrable_const ((m : ℝ) ^ 2)).mono' hy.aestronglyMeasurable
    (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le_right (N t ω) m) _

private theorem second_eq (hm : Measurable (N t)) (m : ℕ) :
    (∫ ω, (↑(min (N t ω) m) : ℝ) ^ 2 ∂P) = weighted (countTail P N) 2 m t := by
  induction m with
  | zero => simp [weighted]
  | succ m ih =>
    let A := {ω | m + 1 ≤ N t ω}
    have ha : MeasurableSet A := measurableSet_le measurable_const hm
    have he : (fun ω => (↑(min (N t ω) (m + 1)) : ℝ) ^ 2) =
        (fun ω => (↑(min (N t ω) m) : ℝ) ^ 2 + A.indicator (fun _ => 1 + 2 * (m : ℝ)) ω) := by
      ext ω
      by_cases hω : m + 1 ≤ N t ω
      · rw [indicator_of_mem (show ω ∈ A from hω), min_eq_right hω,
          min_eq_right ((Nat.le_succ m).trans hω), Nat.cast_succ]
        ring
      · have h := Nat.le_of_not_lt hω
        rw [indicator_of_notMem (show ω ∉ A from hω), min_eq_left h,
          min_eq_left (h.trans (Nat.le_succ m)), add_zero]
    rw [he, integral_add (stopped_integrable (N := N) hm m)
      ((integrable_const _).indicator ha), ih, integral_indicator_const _ ha, smul_eq_mul,
      mul_comm (P.real A)]
    simp only [weighted, Finset.sum_range_succ, countTail, A]

/-- With a rate cap below level m the second moment of the count
stopped at m is bounded by the Poisson second moment at rate Λ. -/
theorem JumpLaw.stopped_second {r : ℝ → Ω → ℝ} (h : JumpLaw P N r T)
    {m : ℕ} (hΛ : 0 ≤ Λ)
    (hr : ∀ s ∈ Ioo 0 T, ∀ ω, N s ω < m → r s ω ≤ Λ) (ht : t ∈ Icc 0 T) :
    (∫ ω, (↑(min (N t ω) m) : ℝ) ^ 2 ∂P) ≤ Λ * t + (Λ * t) ^ 2 := by
  have hf := h.stop_flux hΛ hr
  have hu := weighted_le hf hΛ (by norm_num : (0 : ℝ) ≤ 2) m ht (by
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa using weighted_le hf hΛ le_rfl m (Ioo_subset_Icc_self hs) (by simp))
  rw [← second_eq (N := fun s ω => min (N s ω) m) ((h.stop m).measurable _ ht) m] at hu
  simpa [min_assoc] using hu

end
end PhyslibColdAtoms.Doppler.Recoil
