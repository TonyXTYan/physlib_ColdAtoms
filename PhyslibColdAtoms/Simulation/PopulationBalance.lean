/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Changes of a score in two observations of a population

## Overview

A mean position can move even if every particle that can be followed stays
still. Match some entries in an earlier observation to some entries in a
later one. No entry may occur twice. Give each entry a scalar score, for
example the position of a vortex multiplied by its sign.

The change in total score is the sum of the changes along the matched pairs,
plus the scores of the unmatched later entries, minus the scores of the
unmatched earlier entries. This holds even for empty observations. For a
change of mean, centre the unmatched scores on the initial mean and divide
the combined change by the final count.

An unmatched entry may simply have been masked or difficult to follow.
The identity assigns no physical cause to an arrival or a departure.

## Key results

* `Matching.counts` and `Matching.total_change` account for every entry once.
* `Matching.mean_change` keeps the change of population size explicit.
* `Matching.mean_change_centred` separates motion from changes of membership.
* `Matching.fixed_cohort`, `complete_replacement` and `membership_only`
  illustrate the limits and the effect of losing one entry.
-/

noncomputable section

namespace PhyslibColdAtoms.Simulation.PopulationBalance

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}

/-- An injective partial correspondence. Both endpoints belong to their
respective observations. Two pairs agree at either end exactly when they
agree at the other. -/
structure Matching (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) : Prop where
  source : L.image Prod.fst ⊆ s
  target : L.image Prod.snd ⊆ t
  unique : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 ↔ p.2 = q.2

/-- Earlier entries with no later partner. -/
def departures (s : Finset ι) (L : Finset (ι × κ)) : Finset ι := s \ L.image Prod.fst

/-- Later entries with no earlier partner. -/
def arrivals (t : Finset κ) (L : Finset (ι × κ)) : Finset κ := t \ L.image Prod.snd

/-- Total change along the pairs, each counted once. -/
def movement (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  ∑ p ∈ L, (w p.2 - z p.1)

/-- Arithmetic mean, used only on nonempty observations. -/
def mean (s : Finset ι) (z : ι → ℝ) : ℝ := (∑ i ∈ s, z i) / #s

private theorem Matching.first (h : Matching s t L) : Set.InjOn Prod.fst (↑L : Set (ι × κ)) :=
  fun p hp q hq e => Prod.ext e ((h.unique p hp q hq).mp e)

private theorem Matching.second (h : Matching s t L) : Set.InjOn Prod.snd (↑L : Set (ι × κ)) :=
  fun p hp q hq e => Prod.ext ((h.unique p hp q hq).mpr e) e

/-- The matched population has the same size in both observations. -/
theorem Matching.counts (h : Matching s t L) :
    #(departures s L) + #L = #s ∧ #(arrivals t L) + #L = #t := by
  have a := card_sdiff_add_card_eq_card h.source
  have b := card_sdiff_add_card_eq_card h.target
  rw [card_image_of_injOn h.first] at a
  rw [card_image_of_injOn h.second] at b
  exact ⟨a, b⟩

/-- Change in total score, valid also when either observation or the
correspondence is empty. -/
theorem Matching.total_change (h : Matching s t L) (z : ι → ℝ) (w : κ → ℝ) :
    (∑ j ∈ t, w j) - (∑ i ∈ s, z i) =
      movement L z w + (∑ j ∈ arrivals t L, w j) - (∑ i ∈ departures s L, z i) := by
  rw [movement, sum_sub_distrib, arrivals, departures, sum_sdiff_eq_sub h.target,
    sum_sdiff_eq_sub h.source, sum_image h.second, sum_image h.first]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- A common shift of the scores does not change the motion of matched entries. -/
theorem movement_centred (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) (c : ℝ) :
    movement L (fun i => z i - c) (fun j => w j - c) = movement L z w := by
  simp [movement]

/-- Divide by the final count and correct for the change of denominator
using the initial mean. Both observations must be nonempty. -/
theorem Matching.mean_change (h : Matching s t L) (hs : s.Nonempty) (ht : t.Nonempty)
    (z : ι → ℝ) (w : κ → ℝ) :
    mean t w - mean s z =
      (movement L z w + (∑ j ∈ arrivals t L, w j) - (∑ i ∈ departures s L, z i)) / #t +
      ((#s : ℝ) - #t) * mean s z / #t := by
  have hs' : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hs)
  have ht' : (#t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ht)
  rw [← h.total_change, mean, mean]
  field_simp
  ring

/-- Changes of membership enter through the deviations from the initial
mean. No division by the number of matched entries is needed. -/
theorem Matching.mean_change_centred (h : Matching s t L) (hs : s.Nonempty) (ht : t.Nonempty)
    (z : ι → ℝ) (w : κ → ℝ) :
    mean t w - mean s z =
      (movement L z w + (∑ j ∈ arrivals t L, (w j - mean s z)) -
        (∑ i ∈ departures s L, (z i - mean s z))) / #t := by
  have he := h.total_change (fun i => z i - mean s z) (fun j => w j - mean s z)
  rw [movement_centred] at he
  have hs' : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hs)
  have ht' : (#t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ht)
  rw [← he, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mean, mean]
  field_simp
  ring

/-- If every entry in both observations has a partner, only motion remains. -/
theorem Matching.fixed_cohort (h : Matching s t L) (hs : s.Nonempty) (ht : t.Nonempty)
    (ho : departures s L = ∅) (hi : arrivals t L = ∅) (z : ι → ℝ) (w : κ → ℝ) :
    mean t w - mean s z = movement L z w / #t := by
  rw [h.mean_change_centred hs ht, ho, hi]
  simp

/-- A full correspondence within one set, with every entry keeping its label. -/
theorem same_labels (s : Finset ι) :
    Matching s s (s.image fun i => (i, i)) ∧
      departures s (s.image fun i => (i, i)) = ∅ ∧
      arrivals s (s.image fun i => (i, i)) = ∅ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [image_image, Function.comp_def]
  · simp [image_image, Function.comp_def]
  · intro p hp q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact Iff.rfl
  · simp [departures, image_image, Function.comp_def]
  · simp [arrivals, image_image, Function.comp_def]

/-- With no links, the earlier observation departs in full and the later
one arrives in full. This includes an empty observation. -/
theorem complete_replacement (s : Finset ι) (t : Finset κ) (z : ι → ℝ) (w : κ → ℝ) :
    Matching s t ∅ ∧ departures s (∅ : Finset (ι × κ)) = s ∧
      arrivals t (∅ : Finset (ι × κ)) = t ∧ movement ∅ z w = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [departures, arrivals, movement]

/-- A pair of scores zero and two loses the zero. The sole surviving entry
does not move, the total is unchanged, yet the mean rises by one. -/
theorem membership_only :
    let s : Finset ℕ := {0, 2}
    let t : Finset ℕ := {2}
    let L : Finset (ℕ × ℕ) := {(2, 2)}
    let z : ℕ → ℝ := fun i => i
    Matching s t L ∧ movement L z z = 0 ∧ (∑ i ∈ t, z i) = (∑ i ∈ s, z i) ∧
      mean t z - mean s z = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [movement, mean]

end PhyslibColdAtoms.Simulation.PopulationBalance
