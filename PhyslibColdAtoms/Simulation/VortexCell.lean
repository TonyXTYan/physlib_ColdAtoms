/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Vortex winding through a spacetime cell

## Overview

Sample a planar condensate at the four corners of a square at two successive times.
At each of the eight vertices supply a phase in turns (the phase in radians divided by
`2π`). This presupposes nonzero samples. Follow the shortest phase change along each edge,
excluding antipodal endpoints because their two shortest arcs are equally long.

A complete turn around a face counts as a signed crossing in this discrete model.
Orient the six faces outwards. An entrance has winding `-1`, an exit `+1`. A positive
vortex staying inside the square enters through the earlier time and exits through the
later one. A negative vortex reverses those signs.

Each edge is traversed once each way, so the six windings sum to zero.
This identity concerns the samples alone. It cannot distinguish
different ways of joining multiple crossings, recover turns missed between samples, or
establish that a physical vortex was created or destroyed.

## Key results

* `step_lt_iff` : a step is strictly smaller than half a turn in magnitude exactly when
  its endpoints are not antipodal.
* `winding_eq`, `winding_bounds` : the four principal increments give an integer in
  `{-1, 0, 1}` on a face with no antipodal edge.
* `outward_sum` : the six outward windings sum to zero.
* `balance`, `single_crossing` : equally many faces carry each sign. Exactly one entrance
  implies exactly one exit, and conversely.
* `stationary_crossing`, `six_crossings` : a regular cell can have just two or even all six
  of its faces carrying a winding.
-/

namespace PhyslibColdAtoms.Simulation.VortexCell

open Finset

/-- Principal increment from phase `a` to phase `b`, in turns. The tie convention gives
`-1/2` at an antipodal pair, which is excluded in a regular cell. -/
noncomputable def step (a b : ℝ) : ℝ := (b - a) - round (b - a)

/-- Wrapping selects a difference in the interval from minus half a turn inclusive
to plus half a turn exclusive. -/
theorem step_mem (a b : ℝ) : -(1/2) ≤ step a b ∧ step a b < 1/2 := by
  have h := Set.mem_Ico.mp (round_eq_iff.mp (rfl : round (b - a) = round (b - a)))
  unfold step
  constructor <;> linarith

/-- A step of magnitude half a turn occurs exactly at antipodal endpoints. -/
theorem step_lt_iff (a b : ℝ) :
    |step a b| < 1/2 ↔ ∀ n : ℤ, b - a ≠ (n : ℝ) + 1/2 := by
  obtain ⟨hl, hu⟩ := step_mem a b
  rw [abs_lt]
  constructor
  · rintro ⟨h, _⟩ n hn
    have he : round (b - a) = n + 1 := by
      rw [round_eq_iff, Set.mem_Ico, Int.cast_add, Int.cast_one]
      constructor <;> linarith
    unfold step at h
    rw [he, Int.cast_add, Int.cast_one] at h
    linarith
  · intro h
    refine ⟨hl.lt_of_ne ?_, hu⟩
    intro he
    apply h (round (b - a) - 1)
    rw [Int.cast_sub, Int.cast_one]
    unfold step at he
    linarith

/-- Whole turns added to individual samples do not affect an edge. -/
theorem step_add_int (a b : ℝ) (j k : ℤ) : step (a + j) (b + k) = step a b := by
  unfold step
  rw [show b + ↑k - (a + ↑j) = b - a + ↑(k - j) by push_cast; abel, round_add_intCast]
  push_cast
  abel

/-- Reversing an edge negates its integer branch correction away from a half-turn tie. -/
theorem reverse_round {a b : ℝ} (h : |step a b| < 1 / 2) :
    round (a - b) = -round (b - a) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  unfold step at hl hu
  rw [round_eq_iff, Set.mem_Ico, Int.cast_neg]
  constructor <;> linarith

/-- A face is regular when none of its four phase changes is a half turn. -/
def Regular (p : Fin 4 → ℝ) : Prop :=
  |step (p 0) (p 1)| < 1 / 2 ∧ |step (p 1) (p 2)| < 1 / 2 ∧
  |step (p 2) (p 3)| < 1 / 2 ∧ |step (p 3) (p 0)| < 1 / 2

/-- Signed number of turns round a face, computed from the integer branch corrections. -/
noncomputable def winding (p : Fin 4 → ℝ) : ℤ :=
  -(round (p 1 - p 0) + round (p 2 - p 1) + round (p 3 - p 2) + round (p 0 - p 3))

/-- The raw differences telescope. Summing the principal increments leaves the winding. -/
theorem winding_eq (p : Fin 4 → ℝ) :
    (winding p : ℝ) = step (p 0) (p 1) + step (p 1) (p 2) +
      step (p 2) (p 3) + step (p 3) (p 0) := by
  unfold winding step
  push_cast
  abel

/-- Changing each phase by an integer number of turns preserves the winding. -/
theorem winding_add_int (p : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    winding (fun i => p i + k i) = winding p := by
  apply Int.cast_injective (α := ℝ)
  simp only [winding_eq, step_add_int]

/-- Four changes strictly smaller than half a turn give at most one turn in either direction. -/
theorem winding_bounds {p : Fin 4 → ℝ} (h : Regular p) :
    -1 ≤ winding p ∧ winding p ≤ 1 := by
  obtain ⟨a, b, c, d⟩ := h
  have ht : (-2 : ℝ) < winding p ∧ (winding p : ℝ) < 2 := by
    rw [winding_eq]
    constructor <;> linarith [abs_lt.mp a, abs_lt.mp b, abs_lt.mp c, abs_lt.mp d]
  have hi : -2 < winding p ∧ winding p < 2 := by exact_mod_cast ht
  omega

/-- Vertices are numbered `x + 2y + 4t` with coordinates zero or one. Each row walks a
face by the right-hand rule about its outward normal, in order `-x,+x,-y,+y,-t,+t`. -/
def face : Fin 6 → Fin 4 → Fin 8 := ![
  ![0, 4, 6, 2], ![1, 3, 7, 5], ![0, 1, 5, 4],
  ![2, 6, 7, 3], ![0, 2, 3, 1], ![4, 5, 7, 6]]

/-- The six outward windings of the sampled phase. -/
noncomputable def outward (θ : Fin 8 → ℝ) (i : Fin 6) : ℤ := winding (θ ∘ face i)

variable {θ : Fin 8 → ℝ}

/-- The signed sum through a closed spacetime cell vanishes. Each branch correction
appears twice with opposite signs because the faces share their edges. -/
theorem outward_sum (h : ∀ i, Regular (θ ∘ face i)) : ∑ i, outward θ i = 0 := by
  -- The two x faces cover eight edges. The y faces supply the four parallel to x.
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [Regular, face, -one_div] at h0 h1 h2 h3
  simp [Fin.sum_univ_succ, outward, face, winding]
  rw [reverse_round h0.1, reverse_round h0.2.1, reverse_round h0.2.2.1, reverse_round h0.2.2.2,
      reverse_round h1.1, reverse_round h1.2.1, reverse_round h1.2.2.1, reverse_round h1.2.2.2,
      reverse_round h2.1, reverse_round h2.2.2.1, reverse_round h3.2.1, reverse_round h3.2.2.2]
  abel

/-- Every incoming crossing has a balancing outgoing crossing in the count. -/
theorem balance (h : ∀ i, Regular (θ ∘ face i)) :
    #{i | outward θ i = -1} = #{i | outward θ i = 1} := by
  have eq (i : Fin 6) : outward θ i =
      (if outward θ i = 1 then 1 else 0) - (if outward θ i = -1 then 1 else 0) := by
    have hb : -1 ≤ outward θ i ∧ outward θ i ≤ 1 := winding_bounds (h i)
    split_ifs <;> omega
  have hs := outward_sum h
  rw [sum_congr rfl (fun i _ => eq i), sum_sub_distrib, sum_boole, sum_boole] at hs
  exact_mod_cast (sub_eq_zero.mp hs).symm

/-- A unique incoming crossing forces a unique outgoing crossing, and conversely. -/
theorem single_crossing (h : ∀ i, Regular (θ ∘ face i)) :
    (∃! i, outward θ i = -1) ↔ ∃! i, outward θ i = 1 := by
  simpa [card_eq_one_iff_existsUnique] using
    (show #{i | outward θ i = -1} = 1 ↔ #{i | outward θ i = 1} = 1 by rw [balance h])

/-- A stationary unit crossing. The phases make a quarter turn along each edge of the
spatial square and stay fixed in time. This regular cell has one entrance and one exit. -/
theorem stationary_crossing :
    let p : Fin 8 → ℝ := ![0, 1/4, -1/4, 1/2, 0, 1/4, -1/4, 1/2]
    (∀ i, Regular (p ∘ face i)) ∧ outward p = ![0, 0, 0, 0, -1, 1] := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> norm_num [Regular, face, step, round_eq]
  · funext i
    fin_cases i <;> norm_num [outward, face, winding, round_eq]

/-- A regular cell with all six faces crossed. The three entrances and three exits
are balanced, but the signs do not specify which entrance goes with which exit. -/
theorem six_crossings :
    let p : Fin 8 → ℝ := ![0, 0, 1/5, 3/5, 3/5, 2/5, 1/5, 4/5]
    (∀ i, Regular (p ∘ face i)) ∧ outward p = ![-1, -1, 1, -1, 1, 1] := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> norm_num [Regular, face, step, round_eq]
  · funext i
    fin_cases i <;> norm_num [outward, face, winding, round_eq]

end PhyslibColdAtoms.Simulation.VortexCell
