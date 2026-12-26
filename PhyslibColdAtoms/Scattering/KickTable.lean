/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickReadout
import PhyslibColdAtoms.Scattering.KickMarginals

/-!
# Nine recorded outcomes for a pair of Bragg observations

## Overview

Each station accepts a union of two windows before the settings are chosen.
The two filters agree at zero total momentum. Inside the windows, the
offset labels orthogonal momentum ladders. Integrate the nine weights,
adding the complement to the double miss, then divide by the weight of
the entire packet. This needs no lower bound on the admitted fraction.

## Key results

* `fullKickTable_law` proves positivity and normalisation.
* `fullKickTable_left` and `fullKickTable_right` prove that neither
  station's recorded marginal depends on the other pulse.
* `clickProduct_fullKickTable` gives the correlation including misses.

## Hypotheses

A trial starts with one distinguishable pair of nonzero total weight.
The local filters retain coherence, and the independent detectors
work with probability 17/20. A miss and any rung other than one
score +1. A detection on rung one scores −1.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

/-- Weight outside the union of both incident momentum windows. -/
def kickOutside (x : SquareIntegrable) : ℝ := ∫ k in kickUnionᶜ, ‖x k‖ ^ 2

/-- Outside events have nonnegative weight. -/
lemma kickOutside_nonneg (x : SquareIntegrable) : 0 ≤ kickOutside x :=
  integral_nonneg fun _ => sq_nonneg _

/-- The incident mass splits into admitted and rejected pairs. -/
theorem kickWeight_add_outside (x : SquareIntegrable) :
    kickWeight x + kickOutside x = ‖x‖ ^ 2 := by
  rw [kickWeight_union, kickOutside, norm_sq_eq_integral]
  exact integral_add_compl measurableSet_kickUnion ((Lp.memLp x).integrable_norm_pow two_ne_zero)

variable {α β α' β' : ℝ} (a : KickSetting α) (b : KickSetting β) (x : SquareIntegrable)

/-- Joint probabilities on all incident pairs. A rejection at both
stations contributes to the double miss. -/
def fullKickTable (i j : Click) : ℝ :=
  ((∫ k in kickWindow, kickCounts a b x k i j) +
    (if i = none ∧ j = none then kickOutside x else 0)) / ‖x‖ ^ 2

private theorem average (r : Click → Click → ℝ) :
    (∑ i, ∑ j, r i j * fullKickTable a b x i j) =
      ((∫ k in kickWindow, ∑ i, ∑ j, r i j * kickCounts a b x k i j) +
        r none none * kickOutside x) / ‖x‖ ^ 2 := by
  have hi (i j : Click) : IntegrableOn (fun k => r i j * kickCounts a b x k i j) kickWindow :=
    ((integrable_kickCounts a b x i j).const_mul _).integrableOn
  simp only [fullKickTable, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_const_mul]
  · simp [Fintype.sum_option]

/-- Probabilities are nonnegative and sum to one even when the
admission probability is zero. -/
theorem fullKickTable_law (hx : 0 < ‖x‖ ^ 2) :
    (∀ i j, 0 ≤ fullKickTable a b x i j) ∧ ∑ i, ∑ j, fullKickTable a b x i j = 1 := by
  constructor
  · intro i j
    apply div_nonneg _ hx.le
    apply add_nonneg
    · exact integral_nonneg fun k => (kickClicks_law (a.pulse k) (b.pulse k)
        (x k) (x (k + kickQ))).1 i j
    · split_ifs
      · exact kickOutside_nonneg x
      · exact le_rfl
  · have hs (k : Space3) : ∑ i, ∑ j, kickCounts a b x k i j = kickInput x k :=
      (kickClicks_law (a.pulse k) (b.pulse k) (x k) (x (k + kickQ))).2
    have ht := average a b x (fun _ _ => 1)
    simp only [one_mul, hs] at ht
    rw [ht, ← kickWeight, kickWeight_add_outside, div_self hx.ne']

/-- The distribution of the first record is independent of the second pulse. -/
theorem fullKickTable_left (b' : KickSetting β') (i : Click) :
    ∑ j, fullKickTable a b x i j = ∑ j, fullKickTable a b' x i j := by
  simp only [fullKickTable, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← integral_finsetSum _ fun j _ => (integrable_kickCounts a b x i j).integrableOn,
    ← integral_finsetSum _ fun j _ => (integrable_kickCounts a b' x i j).integrableOn]
  have he (k : Space3) : ∑ j, kickCounts a b x k i j = ∑ j, kickCounts a b' x k i j :=
    kickClicks_left _ _ _ _ _ _
  simp_rw [he]

/-- The distribution of the second record is independent of the first pulse. -/
theorem fullKickTable_right (a' : KickSetting α') (j : Click) :
    ∑ i, fullKickTable a b x i j = ∑ i, fullKickTable a' b x i j := by
  simp only [fullKickTable, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← integral_finsetSum _ fun i _ => (integrable_kickCounts a b x i j).integrableOn,
    ← integral_finsetSum _ fun i _ => (integrable_kickCounts a' b x i j).integrableOn]
  have he (k : Space3) : ∑ i, kickCounts a b x k i j = ∑ i, kickCounts a' b x k i j :=
    kickClicks_right _ _ _ _ _ _
  simp_rw [he]

/-- Unnormalised signed product at a given momentum label. -/
def kickCorr (k : Space3) : ℝ := clickProduct (kickCounts a b x k)

/-- The signed product is integrable over the admitted labels. -/
lemma integrable_kickCorr : IntegrableOn (kickCorr a b x) kickWindow := by
  unfold kickCorr clickProduct
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((integrable_kickCounts a b x i j).const_mul _).integrableOn

/-- Each pair outside the windows contributes one to the signed product. -/
theorem clickProduct_fullKickTable :
    clickProduct (fullKickTable a b x) =
      ((∫ k in kickWindow, kickCorr a b x k) + kickOutside x) / ‖x‖ ^ 2 := by
  simpa only [clickProduct, kickCorr, value, one_mul] using
    average a b x (fun i j => value 1 i * value 1 j)

end

end PhyslibColdAtoms.Scattering
