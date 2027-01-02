/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.PopulationBalance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Motion and changes of membership with uncertain positions

## Overview

An observation gives each entry a scalar estimate and an absolute error
bound. A projected position is one example. Match some entries across
two observations, using each endpoint at most once. We bound the true
motion of those survivors and the remainder due to unmatched entries.
The two error budgets together charge each observation exactly once.

The confirmed links may leave genuine survivors unaccounted for. Given
a bound on each additional displacement, any extension of the confirmed
matching has its total motion in a computable interval. The bound assumes
that all confirmed links are correct and that the extension uses only
entries in the two observations. It says nothing about unseen entries.

## Key results

* `Matching.movement_bound` and `Matching.residual_bound` separate the
  position errors along confirmed paths from the other position errors.
* `Matching.error_split` accounts for the entire measurement budget.
  `movement_sharp` attains the motion bound.
* `Matching.selection_bound` includes the uncertainty of the initial
  mean when the size of the population changes.
* `Matching.extension_bound` treats unknown identities conservatively.
* `Matching.extension_mean` accounts for the unknown number of survivors.
* `opposite_extensions` exhibits two possible signs from exact readings.
-/

noncomputable section

namespace PhyslibColdAtoms.Simulation.PopulationBalance

open Finset

variable {ι κ : Type*}

/-- Sum the two endpoint radii along each confirmed link. -/
def movementError (L : Finset (ι × κ)) (e : ι → ℝ) (f : κ → ℝ) : ℝ :=
  ∑ p ∈ L, (e p.1 + f p.2)

/-- Errors add when a coordinate is subtracted from another coordinate. -/
theorem displacement_bound {a b A B u v : ℝ} (ha : |a - A| ≤ u) (hb : |b - B| ≤ v) :
    |(b - a) - (B - A)| ≤ u + v := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

private theorem sum_bound {s : Finset ι} {z Z e : ι → ℝ}
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) :
    |(∑ i ∈ s, z i) - ∑ i ∈ s, Z i| ≤ ∑ i ∈ s, e i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hz)

/-- The mean has error at most the mean of the individual radii. -/
theorem mean_bound {s : Finset ι} {z Z e : ι → ℝ}
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) : |mean s z - mean s Z| ≤ mean s e := by
  unfold mean
  rw [← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (sum_bound hz) (Nat.cast_nonneg _)

/-- The change of the observed population mean can be bounded without
inferring any identities. This uses the two original denominators. -/
theorem mean_change_bound {s : Finset ι} {t : Finset κ} {z Z e : ι → ℝ} {w W f : κ → ℝ}
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
    |(mean t w - mean s z) - (mean t W - mean s Z)| ≤ mean s e + mean t f :=
  displacement_bound (mean_bound hz) (mean_bound hw)

/-- The motion error cannot generally be reduced. Taking all earlier
scores at their lower ends and all later scores at their upper ends
attains the upper bound simultaneously. -/
theorem movement_sharp (L : Finset (ι × κ)) (Z e : ι → ℝ) (W f : κ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ j, 0 ≤ f j) :
    ∃ z w, (∀ i, |z i - Z i| ≤ e i) ∧ (∀ j, |w j - W j| ≤ f j) ∧
      movement L z w - movement L Z W = movementError L e f := by
  refine ⟨fun i => Z i - e i, fun j => W j + f j, ?_, ?_, ?_⟩
  · intro i
    simp [abs_of_nonneg (he i)]
  · intro j
    simp [abs_of_nonneg (hf j)]
  · unfold movement movementError
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring

/-- Unmatched scores in the later observation less those in the earlier one. -/
def residual [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  (∑ j ∈ arrivals t L, w j) - ∑ i ∈ departures s L, z i

/-- The sum of the error radii of all unmatched endpoints. -/
def residualError [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (e : ι → ℝ) (f : κ → ℝ) : ℝ :=
  (∑ j ∈ arrivals t L, f j) + ∑ i ∈ departures s L, e i

/-- Contribution of the unmatched entries to a change in mean. Their
scores are centred on the earlier mean and divided by the final count. -/
def selection [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  (residual s t L z w + ((#s : ℝ) - #t) * mean s z) / #t

variable [DecidableEq ι] [DecidableEq κ]
  {s : Finset ι} {t : Finset κ} {L M : Finset (ι × κ)}
  {z Z e : ι → ℝ} {w W f : κ → ℝ} {D : ℝ}

namespace Matching

/-- A motion interval for the fixed, partial matching. The radii may
vary from one endpoint to the next. -/
theorem movement_bound (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
    |movement L z w - movement L Z W| ≤ movementError L e f := by
  apply sum_bound
  intro p hp
  exact displacement_bound (hz _ (h.source (mem_image_of_mem _ hp)))
    (hw _ (h.target (mem_image_of_mem _ hp)))

/-- For a nonempty matched set, divide by the number of links for
the survivor mean displacement. Empty sums give a vacuous zero bound. -/
theorem survivor_bound (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
    |movement L z w / #L - movement L Z W / #L| ≤ movementError L e f / #L := by
  rw [← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h.movement_bound hz hw) (Nat.cast_nonneg _)

/-- The unmatched residual uses only the errors of the unmatched entries. -/
theorem residual_bound (_h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
    |residual s t L z w - residual s t L Z W| ≤ residualError s t L e f := by
  unfold residualError
  rw [add_comm]
  apply displacement_bound
  · exact sum_bound fun i hi => hz i (mem_sdiff.mp hi).1
  · exact sum_bound fun j hj => hw j (mem_sdiff.mp hj).1

/-- Each radius enters once. The equality uses injectivity at both ends. -/
theorem error_split (h : Matching s t L) (e : ι → ℝ) (f : κ → ℝ) :
    movementError L e f + residualError s t L e f = (∑ i ∈ s, e i) + ∑ j ∈ t, f j := by
  have eq := h.total_change (fun i => -e i) f
  simp only [movement, sum_neg_distrib, sub_neg_eq_add, add_comm (f _)] at eq
  unfold movementError residualError
  linarith

/-- Separate total matched motion divided by the final count from the
centred residual. This still applies when there are no confirmed links. -/
theorem mean_split (h : Matching s t L) (hs : s.Nonempty) (ht : t.Nonempty)
    (z : ι → ℝ) (w : κ → ℝ) :
    mean t w - mean s z = movement L z w / #t + selection s t L z w := by
  rw [h.mean_change hs ht]
  unfold selection residual
  ring

/-- The common centring error is multiplied by the absolute difference
of counts. It cancels exactly for equal counts. -/
theorem selection_bound (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
    |selection s t L z w - selection s t L Z W| ≤
      (residualError s t L e f + |(#s : ℝ) - #t| * mean s e) / #t := by
  unfold selection
  rw [← sub_div, abs_div, Nat.abs_cast, add_sub_add_comm, ← mul_sub]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (h.residual_bound hz hw)
    (mul_le_mul_of_nonneg_left (mean_bound hz) (abs_nonneg _))

/-- The number of further links cannot exceed the smaller of the two
unmatched counts. -/
theorem extra_count (h : Matching s t L) (more : Matching s t M) (sub : L ⊆ M) :
    #(M \ L) ≤ min #(departures s L) #(arrivals t L) := by
  have a := h.counts
  have b := more.counts
  have c := card_sdiff_add_card_eq_card sub
  omega

/-- Changing a matching reallocates a fixed total between motion and
the unmatched residual. In particular, altering which pairs are linked
cannot change total motion if the sets of unmatched entries are fixed. -/
theorem reallocate (h : Matching s t L) (other : Matching s t M) (z : ι → ℝ) (w : κ → ℝ) :
    movement M z w - movement L z w = residual s t L z w - residual s t M z w := by
  unfold residual
  linarith [h.total_change z w, other.total_change z w]

/-- A different pairing of the same survivors cannot change their total
displacement for a scalar score. -/
theorem same_survivors (h : Matching s t L) (other : Matching s t M)
    (left : departures s L = departures s M) (right : arrivals t L = arrivals t M)
    (z : ι → ℝ) (w : κ → ℝ) : movement M z w = movement L z w := by
  apply sub_eq_zero.mp
  rw [h.reallocate other]
  simp [residual, left, right]

/-- If the number of additional links is specified, charge one
displacement bound per additional link. -/
theorem extension_error (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
    (sub : L ⊆ M) (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
    |movement M z w - movement L Z W| ≤ movementError L e f + #(M \ L) * D := by
  have added : |movement M z w - movement L z w| ≤ #(M \ L) * D := by
    unfold movement
    rw [← sum_sdiff_eq_sub sub]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum limit).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  rw [← sub_add_sub_cancel (movement M z w) (movement L z w) (movement L Z W), add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h.movement_bound hz hw) added)

/-- All possible extensions of a confirmed matching are covered if each
additional link has displacement at most D in absolute value. -/
theorem extension_bound (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
    (more : Matching s t M) (sub : L ⊆ M) (hd : 0 ≤ D)
    (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
    |movement M z w - movement L Z W| ≤ movementError L e f +
      (min #(departures s L) #(arrivals t L) : ℕ) * D := by
  exact (h.extension_error hz hw sub limit).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.extra_count more sub)) hd))

/-- Strictly positive displacement survives every admissible extension
when the confirmed estimate exceeds both sources of uncertainty. -/
theorem positive_extension (h : Matching s t L)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
    (hd : 0 ≤ D)
    (margin : movementError L e f + (min #(departures s L) #(arrivals t L) : ℕ) * D <
      movement L Z W)
    (more : Matching s t M) (sub : L ⊆ M)
    (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) : 0 < movement M z w := by
  linarith [(abs_le.mp (h.extension_bound hz hw more sub hd limit)).1]

private theorem between_endpoints {x d m k l v : ℝ} (lo : 0 ≤ m) (hi : m ≤ k)
    (first : v*l ≤ x) (last : v*(l+k) ≤ x + k*d) : v*(l+m) ≤ x + m*d := by
  rcases le_total v d with h | h
  · linarith [mul_le_mul_of_nonneg_left h lo]
  · linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]

/-- Bound the mean displacement of any surviving cohort that extends
the confirmed links. The two endpoints correspond to no extra links and
as many extra links as possible. The actual cohort size is unknown.
At least one confirmed link is required. -/
theorem extension_mean (h : Matching s t L) (nonempty : L.Nonempty)
    (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
    (more : Matching s t M) (sub : L ⊆ M) (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
    let x := movement L Z W
    let E := movementError L e f
    let l : ℝ := #L
    let k : ℝ := min #(departures s L) #(arrivals t L)
    min ((x-E)/l) ((x-E-k*D)/(l+k)) ≤ movement M z w / #M ∧
      movement M z w / #M ≤ max ((x+E)/l) ((x+E+k*D)/(l+k)) := by
  intro x E l k
  let m : ℝ := #(M \ L)
  have pos : 0 < l := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have lo : 0 ≤ m := Nat.cast_nonneg _
  have hi : m ≤ k := by unfold m k; exact_mod_cast h.extra_count more sub
  have den : 0 < l + k := by linarith
  have size : (#M : ℝ) = l + m := by
    rw [show l + m = ((#(M \ L) + #L : ℕ) : ℝ) by simp [l,m,add_comm],
      card_sdiff_add_card_eq_card sub]
  have err : |movement M z w - x| ≤ E + m * D := h.extension_error hz hw sub limit
  rw [abs_le] at err
  rw [size, le_div_iff₀ (by linarith : 0 < l + m), div_le_iff₀ (by linarith : 0 < l + m)]
  constructor
  · let v := min ((x-E)/l) ((x-E-k*D)/(l+k))
    have first : v*l ≤ x-E := (le_div_iff₀ pos).mp (min_le_left _ _)
    have last : v*(l+k) ≤ x-E-k*D := (le_div_iff₀ den).mp (min_le_right _ _)
    have bound := between_endpoints (d := -D) lo hi first (by linarith)
    exact bound.trans (by linarith)
  · let v := max ((x+E)/l) ((x+E+k*D)/(l+k))
    have first : x+E ≤ v*l := (div_le_iff₀ pos).mp (le_max_left _ _)
    have last : x+E+k*D ≤ v*(l+k) := (div_le_iff₀ den).mp (le_max_right _ _)
    have bound := between_endpoints (d := -D) (x := -(x+E)) (l := l) (v := -v) lo hi
      (by linarith) (by linarith)
    change movement M z w ≤ v*(l+m)
    linarith

end Matching

/-- The confirmed displacement is one. The remaining source can link to
a score of two or minus two, so the two possible totals are three and
minus one. Each attains an endpoint of the uncertainty interval for
D = 2 with exact readings. -/
theorem opposite_extensions :
    let s : Finset ℕ := {0,1}
    let t : Finset ℕ := {0,1,2}
    let L : Finset (ℕ × ℕ) := {(0,0)}
    let A : Finset (ℕ × ℕ) := {(0,0),(1,1)}
    let B : Finset (ℕ × ℕ) := {(0,0),(1,2)}
    let z := fun _ : ℕ => (0 : ℝ)
    let w := fun j : ℕ => if j = 0 then (1 : ℝ) else if j = 1 then 2 else -2
    Matching s t L ∧ Matching s t A ∧ Matching s t B ∧ L ⊆ A ∧ L ⊆ B ∧
    min #(departures s L) #(arrivals t L) = 1 ∧
    (∀ p ∈ A \ L, |w p.2 - z p.1| ≤ 2) ∧ (∀ p ∈ B \ L, |w p.2 - z p.1| ≤ 2) ∧
    movement L z w = 1 ∧ movement A z w = 3 ∧ movement B z w = -1 := by
  refine ⟨⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [movement, departures, arrivals, Finset.subset_iff]
  grind

end PhyslibColdAtoms.Simulation.PopulationBalance
