/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CubeRemainder

/-!
# Cost of the remainder for one incident pair

## Overview

Let d count the allowed transfers, including zero once. For a single incoming
mode the state remainder estimate uses one factor of the interaction acting
on that mode. This divides the estimate based on the full interaction norm
by √d and its squared contribution to the collision coefficient by d.

For a cube covering transfers through Q, the count d grows as (LQ/π)³.
Dividing the squared contribution by d removes the volume factor L³ and
reduces the power of the cut-off from twelve to nine.

## Key results

* `incomingCost_eq` compares the two costs for any finite set of transfers.
* `incomingCost_factor` separates the scale ε²t³Q⁹ from the density of labels.
* `incomingCost_le_of_subset` and `incomingCube_le` give finite bounds.
* `incomingCubeBound_grow` gives quadratic decay when ε scales as 1/r⁷.
* `tendsto_incomingCost` evaluates the limit for cubes.
* `tendsto_incomingCost_zero_iff` characterises when the cost tends to zero.

## Hypotheses

The finite upper bound assumes positive L, t and Q and applies to any subset
of the cube. For the full cube limit these parameters are eventually positive
and LQ tends to infinity. The reference coupling g is fixed and
the incident labels may vary. The equivalence requires g ≠ 0 and applies to
the squared remainder bound alone. It gives no lower bound on the actual
error in the collision coefficient.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real
open scoped Topology

/-- **Reduction by the number of labels.** For any finite set, the squared
remainder cost for one incident pair is the full norm cost divided by the
number of transfer labels, including zero. -/
theorem incomingCost_eq (L g t ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    perturbationCost L t ε (incomingRemainder L g t p i S) =
      perturbationCost L t ε (pairRemainder L g t p i S) / (insert (0 : Fin 3 → ℤ) S).card := by
  unfold perturbationCost incomingRemainder
  rw [← mul_div_assoc, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_div_assoc]

/-- **Exact dependence on the transfer count.** For a positive comparison
scale Q the cost factors into ε²t³Q⁹ times a constant times the cube of the
number of labels per (LQ)³. -/
theorem incomingCost_factor {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    perturbationCost L t ε (incomingRemainder L g t p i S) =
      ε ^ 2 * t ^ 3 * Q ^ 9 * (g ^ 4 *
        (((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3) ^ 3 / (4 * ℏ ^ 4)) := by
  have hd : 0 < ((insert (0 : Fin 3 → ℤ) S).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  have := ℏ_pos
  have hg : |g / L ^ 3| ^ 4 = (g / L ^ 3) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
  rw [incomingCost_eq, perturbationCost_factor _ _ _ ht hQ, norm_onPair_transfers hL,
    div_pow _ _ 4, mul_pow _ |g / L ^ 3|, hg]
  field_simp

/-- Upper bound for the squared remainder cost, allowing for the rounding
of the cube endpoints to integer labels. -/
noncomputable def incomingCubeBound (L t Q g ε : ℝ) : ℝ :=
  ε ^ 2 * t ^ 3 * Q ^ 9 * (g ^ 4 * (1 / π + 3 / (L * Q)) ^ 9 / (4 * ℏ ^ 4))

/-- **Finite transfer sets inside a cube.** The full cube bounds the cost
even if the retained set omits some transfers or excludes the origin. -/
theorem incomingCost_le_of_subset {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g ε : ℝ) (p i : Fin 3 → ℤ) {S : Finset (Fin 3 → ℤ)}
    (hS : S ⊆ cutoffCube (2 * π / L) Q) :
    perturbationCost L t ε (incomingRemainder L g t p i S) ≤ incomingCubeBound L t Q g ε := by
  have hc := Finset.card_le_card (Finset.insert_subset (zero_mem_cutoffCube _ _) hS)
  have hd : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤
      (1 / π + 3 / (L * Q)) ^ 3 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (cutoffCube_density_bounds hL hQ).2
  rw [incomingCost_factor hL ht hQ, incomingCubeBound]
  grw [hd]
  rw [← pow_mul]

/-- The bound for a full cube is independent of the two incident labels. -/
theorem incomingCube_le {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g ε : ℝ) (p i : Fin 3 → ℤ) :
    perturbationCost L t ε (incomingRemainder L g t p i (cutoffCube (2 * π / L) Q)) ≤
      incomingCubeBound L t Q g ε :=
  incomingCost_le_of_subset hL ht hQ g ε p i (Finset.Subset.refl _)

/-- Increasing time and cut-off by r and the side length by r³ while
dividing the coupling by r⁷ gives at least quadratic decay of the bound. -/
theorem incomingCubeBound_grow {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    incomingCubeBound (r ^ 3 * L) (r * t) (r * Q) g (c / r ^ 7) ≤
      incomingCubeBound L t Q g c / r ^ 2 := by
  have hr' := zero_lt_one.trans_le hr
  have h : L * Q ≤ r ^ 3 * L * (r * Q) :=
    mul_le_mul (le_mul_of_one_le_left hL.le (one_le_pow₀ hr))
      (le_mul_of_one_le_left hQ.le hr) hQ.le (by positivity)
  unfold incomingCubeBound
  grw [← h]
  apply le_of_eq
  field_simp

variable {L Q t ε : ℕ → ℝ} {g : ℝ}

private lemma tendsto_incoming_factor (g : ℝ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => g ^ 4 * (((cutoffCube (2 * π / L n) (Q n)).card : ℝ) /
      (L n * Q n) ^ 3) ^ 3 / (4 * ℏ ^ 4)) atTop (𝓝 (g ^ 4 * (1 / π) ^ 9 / (4 * ℏ ^ 4))) := by
  rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul]
  exact (((tendsto_cutoffCube_density hpos h).pow 3).const_mul (g ^ 4)).div_const _

/-- **Limit for a cube of transfers.** When ε²t³Q⁹ tends to b, the squared
remainder cost tends to b times a constant independent of the incident modes. -/
theorem tendsto_incomingCost (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) {b : ℝ}
    (hb : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) atTop (𝓝 b)) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (incomingRemainder (L n) g (t n) (p n) (i n) (cutoffCube (2 * π / L n) (Q n))))
        atTop (𝓝 (b * (g ^ 4 * (1 / π) ^ 9 / (4 * ℏ ^ 4)))) := by
  have hf := tendsto_incoming_factor g (hpos.mono fun _ hn => ⟨hn.1, hn.2.2⟩) h
  refine (hb.mul hf).congr' ?_
  filter_upwards [hpos] with n hn
  rw [incomingCost_factor hn.1 hn.2.1 hn.2.2,
    Finset.card_insert_of_mem (zero_mem_cutoffCube _ _)]

/-- At nonzero reference coupling, ε²t³Q⁹ tending to zero is necessary
and sufficient for the squared remainder cost to vanish. -/
theorem tendsto_incomingCost_zero_iff (hg : g ≠ 0) (p i : ℕ → Fin 3 → ℤ)
    (hpos : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
    (h : Tendsto (fun n => L n * Q n) atTop atTop) :
    Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (incomingRemainder (L n) g (t n) (p n) (i n) (cutoffCube (2 * π / L n) (Q n))))
        atTop (𝓝 0) ↔
    Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) atTop (𝓝 0) := by
  constructor
  · intro hc
    have hf := tendsto_incoming_factor g (hpos.mono fun _ hn => ⟨hn.1, hn.2.2⟩) h
    have := ℏ_pos
    have hnz : g ^ 4 * (1 / π) ^ 9 / (4 * ℏ ^ 4) ≠ (0 : ℝ) := by positivity
    have hd := hc.div hf hnz
    rw [zero_div] at hd
    refine hd.congr' ?_
    filter_upwards [hpos, hf.eventually_ne hnz] with n hn hf'
    rw [Pi.div_apply, incomingCost_factor hn.1 hn.2.1 hn.2.2,
      Finset.card_insert_of_mem (zero_mem_cutoffCube _ _), mul_div_cancel_right₀ _ hf']
  · intro hb
    simpa only [zero_mul] using tendsto_incomingCost g p i hpos h hb

end PhyslibColdAtoms.Mixtures.Contact
