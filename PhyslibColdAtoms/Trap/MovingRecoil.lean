/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.RecoilFlux

/-!
# Leaving a Doppler interval during an observation

## Overview

Use the dimensionless shift `u = kv/Γ` just after each completed cycle.
A recoil of projected momentum `ħk(a − e)` changes the shift by
`ħk²(a − e)/(mΓ)`, where `a` and `e` are the absorption and emission
direction cosines. The shift stays fixed between jumps. Bounding every
partial sum controls an excursion that later returns to the interval.

## Key results

* `flux_of_intensity` turns a forward equation with a history-dependent
  rate into a bound on all the crossing fluxes.
* `shift_step` and `exit_probability` convert the finite impulse budget
  to a probability of leaving the prescribed speed range.
* `benchmark_exit` bounds the chance of ever exceeding 1/30 of a
  linewidth during 50 lifetimes, starting from rest.
* `benchmark_record_sharp` adds the excursion budget to an upper bound
  for an observation made on paths that stay in range.

## Hypotheses

Use unit count jumps, no external acceleration, and a bound on every
completed-cycle kick. The observation includes any gap between live
windows. The count includes photons missed by a detector. The forward
equation for flux into each count level is a hypothesis. No distribution
of recoil directions is prescribed. With only a deterministic bound on
kicks the estimate also covers all kicks aligned in the same direction.
-/

namespace PhyslibColdAtoms.Doppler.Recoil

open MeasureTheory Set
noncomputable section

variable {Ω : Type*} {L a b U T Λ : ℝ}

/-- The dimensionless recoil step from two direction cosines. -/
theorem shift_step (ħ k Γ m v x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |k * (v + ħ * k * (x - y) / m) / Γ - k * v / Γ| ≤ 2 * |ħ * k ^ 2 / (m * Γ)| := by
  rw [show k * (v + ħ * k * (x - y) / m) / Γ - k * v / Γ =
      (x - y) * (ħ * k ^ 2 / (m * Γ)) by simp only [div_eq_mul_inv, mul_inv]; ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)

/-- Maximum displacement after j completed cycles with an arbitrary
choice of directions, even if they depend on the past. -/
theorem partial_shift {v : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ j < n, |v (j + 1) - v j| ≤ a)
    {j : ℕ} (hj : j ≤ n) : |v j| ≤ |v 0| + j * a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hstep j hj
    have h' := ih (Nat.le_of_succ_le hj)
    rw [Nat.cast_succ]
    have ht := abs_add_le (v (j + 1) - v j) (v j)
    rw [sub_add_cancel] at ht
    linarith

/-- All paths that have left the interval by count n, including those
back inside it at the end. The shift at index zero is the initial shift. -/
def exitSet (n : Ω → ℕ) (u : ℕ → Ω → ℝ) (L : ℝ) : Set Ω :=
  {ω | ∃ j ≤ n ω, L < |u j ω|}

/-- To cross the boundary the count must exceed the budget m. -/
theorem exit_subset {n : Ω → ℕ} {u : ℕ → Ω → ℝ} {m : ℕ}
    (h0 : ∀ ω, |u 0 ω| ≤ U)
    (hstep : ∀ ω j, j < n ω → |u (j + 1) ω - u j ω| ≤ a)
    (ha : 0 ≤ a) (hL : U + m * a ≤ L) :
    exitSet n u L ⊆ {ω | m + 1 ≤ n ω} := by
  rintro ω ⟨j, hj, hu⟩
  change m + 1 ≤ n ω
  by_contra! h
  have h' : (j : ℝ) ≤ m := by exact_mod_cast hj.trans (Nat.le_of_lt_succ h)
  apply hu.not_ge
  exact (partial_shift (v := fun i => u i ω) (hstep ω) hj).trans
    ((add_le_add (h0 ω) (mul_le_mul_of_nonneg_right h' ha)).trans hL)

variable [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}

/-- Probability that the count has reached level n by time t. -/
def countTail (P : Measure Ω) (N : ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  P.real {ω | n ≤ N t ω}

/-- Measurable counts and post-jump shifts give a measurable excursion. -/
theorem measurableSet_exitSet {n : Ω → ℕ} (hn : Measurable n)
    (hu : ∀ j, Measurable (u j)) (L : ℝ) : MeasurableSet (exitSet n u L) := by
  rw [show exitSet n u L = ⋃ j, {ω | j ≤ n ω} ∩ {ω | L < |u j ω|} by
    ext ω; simp [exitSet]]
  exact MeasurableSet.iUnion (fun j => (measurableSet_le measurable_const hn).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hu j))))

variable [IsProbabilityMeasure P]

/-- The mass of one count level is the gap between successive tails. -/
theorem level_mass {t : ℝ} (hm : Measurable (N t)) (k : ℕ) :
    P.real {ω | N t ω = k} = countTail P N k t - countTail P N (k + 1) t := by
  have hs : {ω | N t ω = k} = {ω | k ≤ N t ω} \ {ω | k + 1 ≤ N t ω} := by
    ext ω
    change N t ω = k ↔ k ≤ N t ω ∧ ¬k + 1 ≤ N t ω
    omega
  have hsub : {ω | k + 1 ≤ N t ω} ⊆ {ω | k ≤ N t ω} :=
    fun _ h => (Nat.le_succ k).trans h
  rw [hs, measureReal_sdiff hsub (measurableSet_le measurable_const hm)]
  rfl

/-- Rate cap for a counting process whose crossing flux is the integral
of its instantaneous intensity on each count level. The intensity may
vary with time, velocity and unobserved internal state. -/
theorem flux_of_intensity {r : ℝ → Ω → ℝ}
    (h0 : ∀ ω, N 0 ω = 0)
    (hm : ∀ t ∈ Ioo 0 T, Measurable (N t))
    (hc : ∀ k, ContinuousOn (countTail P N (k + 1)) (Icc 0 T))
    (hi : ∀ t ∈ Ioo 0 T, Integrable (r t) P)
    (hr : ∀ t ∈ Ioo 0 T, ∀ᵐ ω ∂P, r t ω ≤ Λ)
    (hf : ∀ k t, t ∈ Ioo 0 T → HasDerivAt (countTail P N (k + 1))
      (∫ ω in {ω | N t ω = k}, r t ω ∂P) t) :
    BoundedFlux (countTail P N) Λ T where
  base _ _ := measureReal_le_one
  start k := by simp [countTail, h0]
  continuous := hc
  flow k t ht := by
    refine ⟨_, hf k t ht, ?_⟩
    have h := setIntegral_mono_ae (s := {ω | N t ω = k}) (hi t ht).integrableOn
      (integrable_const Λ).integrableOn (hr t ht)
    rw [setIntegral_const, smul_eq_mul, mul_comm, level_mass (N := N) (hm t ht) k] at h
    exact h

/-- Probability of an excursion for a general shift budget and a
general rate cap. The Poisson law here is a bound on the actual law. -/
theorem exit_probability {m : ℕ}
    (h : BoundedFlux (countTail P N) Λ T) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T)
    (h0 : ∀ ω, |u 0 ω| ≤ U)
    (hstep : ∀ ω j, j < N T ω → |u (j + 1) ω - u j ω| ≤ a)
    (ha : 0 ≤ a) (hL : U + m * a ≤ L) :
    P.real (exitSet (N T) u L) ≤ poissonTail (m + 1) (Λ * T) :=
  (measureReal_mono (exit_subset h0 hstep ha hL)).trans
    (h.le_poisson hΛ (m + 1) ⟨hT, le_rfl⟩)

/-- The first possible exit is after 76 kicks. Under the unit rate cap
its probability is less than 0.000372 over 50 lifetimes. -/
theorem benchmark_exit (h : BoundedFlux (countTail P N) 1 50)
    (h0 : ∀ ω, u 0 ω = 0)
    (hstep : ∀ ω j, j < N 50 ω → |u (j + 1) ω - u j ω| ≤ 2 / 4500) :
    P.real (exitSet (N 50) u (1 / 30)) < 372 / 1000000 := by
  have hi : ∀ ω, |u 0 ω| ≤ 0 := by simp [h0]
  have hs := exit_subset (m := 75) hi hstep (by norm_num) (by norm_num : (0 : ℝ) +
    (75 : ℕ) * (2 / 4500 : ℝ) ≤ 1 / 30)
  exact lt_of_le_of_lt (measureReal_mono hs) (benchmark_tail_sharp h)

/-- An arbitrary event can be controlled by bounding its probability on
the paths that remain in range. No independence from recoil is required. -/
theorem benchmark_record_sharp {A : Set Ω}
    (h : BoundedFlux (countTail P N) 1 50)
    (h0 : ∀ ω, u 0 ω = 0)
    (hstep : ∀ ω j, j < N 50 ω → |u (j + 1) ω - u j ω| ≤ 2 / 4500)
    (hgood : P.real (A \ exitSet (N 50) u (1 / 30)) ≤ b) :
    P.real A < b + 372 / 1000000 := by
  exact lt_of_le_of_lt ((measureReal_mono (subset_sdiff_union _ _)).trans
    (measureReal_union_le _ _)) (add_lt_add_of_le_of_lt hgood (benchmark_exit h h0 hstep))

/-- The same transfer with a rounded budget of three in a thousand. -/
theorem benchmark_record {A : Set Ω}
    (h : BoundedFlux (countTail P N) 1 50)
    (h0 : ∀ ω, u 0 ω = 0)
    (hstep : ∀ ω j, j < N 50 ω → |u (j + 1) ω - u j ω| ≤ 2 / 4500)
    (hgood : P.real (A \ exitSet (N 50) u (1 / 30)) ≤ b) :
    P.real A < b + 3 / 1000 :=
  (benchmark_record_sharp h h0 hstep hgood).trans
    (add_lt_add_right (by norm_num : (372 : ℝ) / 1000000 < 3 / 1000) b)

/-- If all excess mass has been charged to level 76 or higher, add the
same allowance directly to the in-range estimate. -/
theorem record_of_tail {p : ℕ → ℝ → ℝ} {q : ℝ}
    (h : BoundedFlux p 1 50) (hgood : q ≤ b + p 76 50) :
    q < b + 372 / 1000000 :=
  lt_of_le_of_lt hgood (add_lt_add_right (benchmark_tail_sharp h) b)

end
end PhyslibColdAtoms.Doppler.Recoil
