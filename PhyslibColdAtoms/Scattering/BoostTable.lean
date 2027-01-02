/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostReadout
import PhyslibColdAtoms.Scattering.BoostWeight

/-!
# A detector table with two local filters

## Overview

Partition the incident pairs according to which stations accept.
If one atom passes alone, only its own pulse can influence the recorded
event. If neither passes, record two misses. Add the four contributions
to each cell before dividing by the full incident weight.

## Key results

* `KickSelection.boost_law` proves normalisation and positivity.
* `KickSelection.boost_left` and `KickSelection.boost_right` give the
  two local marginals, including the one-sided trials.
* `KickSelection.boost_product` computes the all-pair correlation.
* `KickSelection.boost_zero` recovers the original table cell by cell.

## Hypotheses

The relative wavefunction is common to the two branches, with
nonzero incident weight. The geometry keeps all accepted labels
inside one transverse ball. The filters preserve coherence within
each ladder and are fixed independently of the settings.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory Set PhyslibQuantumMechanics.Bell
noncomputable section

variable (S : KickSelection) (s : Space3) (x : SquareIntegrable)

/-- A pair contributes to this weight if either station admits it. -/
def seen : ℝ := pairedWeight (S.joint s) x + S.singleWeight s x

/-- All momenta rejected by both stations, including the complement
of the two transverse balls. -/
def unseen : ℝ := ∫ k in (pairedRegion (S.eitherSide s))ᶜ, ‖x k‖ ^ 2

/-- The sum of three disjoint weights is the weight on the union. -/
theorem seen_eq : S.seen s x = pairedWeight (S.eitherSide s) x := by
  have hu : S.eitherSide s = S.joint s ∪ (S.solo s ∪ S.solo (-s)) := by
    simp only [eitherSide, joint, solo, neg_neg]
    grind
  have hd : Disjoint (S.joint s) (S.solo s ∪ S.solo (-s)) := by
    simp only [Set.disjoint_left, joint, solo, neg_neg]
    grind
  have hd' : Disjoint (S.solo s) (S.solo (-s)) :=
    Set.disjoint_left.mpr fun _ h h' => h.2 h'.1
  have hi (D : Set Space3) := (integrable_kickInput x).integrableOn (s := D)
  unfold seen singleWeight pairedWeight
  rw [hu, setIntegral_union hd ((S.measurable_solo s).union (S.measurable_solo (-s)))
    (hi _) (hi _), setIntegral_union hd' (S.measurable_solo (-s)) (hi _) (hi _)]

/-- The four admission cases account for the whole packet. -/
theorem partition (h : S.Overlap s) : S.seen s x + S.unseen s x = ‖x‖ ^ 2 := by
  rw [seen_eq, pairedWeight_union (S.measurable_eitherSide s) h.inside,
    unseen, norm_sq_eq_integral]
  exact integral_add_compl (measurableSet_pairedRegion (S.measurable_eitherSide s))
    ((Lp.memLp x).integrable_norm_pow two_ne_zero)

/-- Nonnegativity of the rejected weight. -/
lemma unseen_nonneg : 0 ≤ S.unseen s x := integral_nonneg fun _ => sq_nonneg _

variable {α β α' β' : ℝ} (a : KickSetting α) (b : KickSetting β)

/-- A rejected station records a miss. No event is removed. -/
def boostTable (i j : Click) : ℝ :=
  (S.block s (S.joint s) a b x i j +
    (if j = none then S.single s a x i else 0) +
    (if i = none then S.single (-s) b x j else 0) +
    (if i = none ∧ j = none then S.unseen s x else 0)) / ‖x‖ ^ 2

private lemma left_sum (i : Click) :
    ∑ j, S.boostTable s x a b i j =
      ((∑ j, S.block s (S.joint s) a b x i j) + S.single s a x i +
        (if i = none then pairedWeight (S.solo (-s)) x + S.unseen s x else 0)) / ‖x‖ ^ 2 := by
  by_cases hi : i = none <;>
    simp [boostTable, hi, ← Finset.sum_div, Finset.sum_add_distrib, (S.single_law (-s) b x).2,
      add_assoc]

private lemma right_sum (j : Click) :
    ∑ i, S.boostTable s x a b i j =
      ((∑ i, S.block s (S.joint s) a b x i j) + S.single (-s) b x j +
        (if j = none then pairedWeight (S.solo s) x + S.unseen s x else 0)) / ‖x‖ ^ 2 := by
  by_cases hj : j = none <;>
    simp [boostTable, hj, ← Finset.sum_div, Finset.sum_add_distrib, (S.single_law s a x).2,
      add_assoc, add_comm, add_left_comm]

/-- The nine probabilities are nonnegative and sum to one. -/
theorem boost_law (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    (∀ i j, 0 ≤ S.boostTable s x a b i j) ∧
      ∑ i, ∑ j, S.boostTable s x a b i j = 1 := by
  obtain ⟨hn, ht⟩ := S.block_law s (S.joint s) a b x
  obtain ⟨ha, hl⟩ := S.single_law s a x
  obtain ⟨hb, _⟩ := S.single_law (-s) b x
  constructor
  · intro i j
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hn i j)
      (ite_nonneg (ha i) le_rfl)) (ite_nonneg (hb j) le_rfl))
        (ite_nonneg (S.unseen_nonneg s x) le_rfl)) hx.le
  · simp_rw [left_sum]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ht, hl, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [div_eq_iff hx.ne', one_mul, ← S.partition s x h]
    unfold seen singleWeight
    ring

/-- Alice's marginal has no dependence on Bob's setting. -/
theorem boost_left (b' : KickSetting β') (i : Click) :
    ∑ j, S.boostTable s x a b i j = ∑ j, S.boostTable s x a b' i j := by
  rw [left_sum, left_sum, S.block_left s (S.joint s) a b x b' i]

/-- Bob's marginal has no dependence on Alice's setting. -/
theorem boost_right (a' : KickSetting α') (j : Click) :
    ∑ i, S.boostTable s x a b i j = ∑ i, S.boostTable s x a' b i j := by
  rw [right_sum, right_sum, S.block_right s (S.joint s) a b x a' j]

/-- All rejections on both sides contribute to the double miss. -/
theorem boost_miss (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
    1 - S.seen s x / ‖x‖ ^ 2 ≤ S.boostTable s x a b none none := by
  simp only [boostTable, ite_true, and_self]
  rw [sub_div' hx.ne', one_mul, div_le_div_iff_of_pos_right hx]
  linarith only [S.partition s x h, (S.block_law s (S.joint s) a b x).1 none none,
    (S.single_law s a x).1 none, (S.single_law (-s) b x).1 none]

/-- Single-atom detections on rung one are the only one-sided events
that change the correlation from +1. -/
theorem boost_product (h : S.Overlap s) :
    clickProduct (S.boostTable s x a b) =
      (clickProduct (S.block s (S.joint s) a b x) + (‖x‖ ^ 2 - pairedWeight (S.joint s) x) -
        2 * (S.single s a x (some 1) + S.single (-s) b x (some 1))) / ‖x‖ ^ 2 := by
  have hp := S.partition s x h
  unfold seen singleWeight at hp
  have ha := (S.single_law s a x).2
  have hb := (S.single_law (-s) b x).2
  simp only [clickProduct, boostTable, Fintype.sum_option, Fin.sum_univ_two, value,
    Option.some_ne_none, and_self, false_and, and_false, ite_false, ite_true,
    ← mul_div_assoc, ← add_div] at ha hb ⊢
  congr 1
  linarith only [ha, hb, hp]

/-- The stationary sector gives the original nine cells, even if
the incident packet has zero norm. -/
theorem boost_zero (i j : Click) :
    S.boostTable 0 x a b i j = S.table a b x i j := by
  have hl : S.localLabels 0 = S.labels := by ext; simp [localLabels]
  simp [boostTable, table, joint, solo, eitherSide, unseen, outside, single,
    block, counts, hl]

end

end PhyslibColdAtoms.Scattering.KickSelection
