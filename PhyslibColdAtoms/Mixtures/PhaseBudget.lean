/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferTail

/-!
# Cost of the phase estimate for a growing box

## Overview

For transfers through a fixed radius R the first phase integral up
to time s has norm at most s. Averaging this estimate over 0 ≤ s ≤ t
gives t/2. Outside this radius the energy gap grows quadratically with
the transfer length. The integral divided by ħ is then bounded by 8μ/ħ²
times the inverse squared length, where μ is the reduced mass.

At most 26m² lattice sites lie on the boundary of the cube of integer
radius m ≥ 1. Summing the inverse squares to the cut-off Q therefore
costs a term linear in Q after division by volume. Sites beyond the
cut-off also cost at most a linear term when their count is controlled.
Squaring the combined state bound leaves two scales to check, ε²t³Q³
and ε²tQ⁵.

## Key results

* `phaseSumBound` combines the near and distant contributions.
* `phaseCostBound_grow` gives quadratic decay when time and cut-off grow
  by r, the box side by r³ and the coupling shrinks by r⁴.
* `tendsto_phaseCostBound` gives sufficient conditions for the cost to vanish.
* `tendsto_phaseCostBound_zero_iff` shows when both conditions are necessary
  for this scalar bound.

## Hypotheses

In the application take R at least four times the incident relative wave
number and D an upper bound on the number of transfer labels, including
zero, divided by (LQ)³. The limit takes L, t and Q to infinity. The
equivalence assumes positive μ, R and D and nonzero reference coupling g.
It gives no lower bound on the actual error of the evolution.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Filter Real
open scoped Topology

noncomputable section

/-- Bound per unit volume on the average sum of phase integral norms divided by ħ.
The terms proportional to t and Q treat transfers through R and beyond R,
respectively. The term D accounts for sites beyond Q. -/
def phaseSumBound (μ L t Q R D : ℝ) : ℝ :=
  t * ((R / π + 3 / L) ^ 3 / (2 * ℏ)) +
    Q * (8 * μ / ℏ ^ 2 * (26 * (1 + 2 * π / (L * Q)) / (2 * π) ^ 3 + D))

/-- Upper bound on the squared state error after scaling the rate
by the volume and dividing by the squared coupling scale ε². -/
def phaseCostBound (μ L t Q R D g ε : ℝ) : ℝ :=
  ε ^ 2 * t * Q ^ 3 * (g ^ 4 / ℏ ^ 2 * D * phaseSumBound μ L t Q R D ^ 2)

/-- **Finite bound for simultaneous growth.** Both contributions to the
phase sum increase by at most r. Scaling the coupling by 1/r⁴ then makes
the squared cost at most its initial value divided by r². -/
theorem phaseCostBound_grow {μ L t Q R D : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (ht : 0 < t) (hQ : 0 < Q) (hR : 0 < R) (hD : 0 < D) (g c : ℝ)
    {r : ℝ} (hr : 1 ≤ r) :
    phaseCostBound μ (r ^ 3 * L) (r * t) (r * Q) R D g (c / r ^ 4) ≤
      phaseCostBound μ L t Q R D g c / r ^ 2 := by
  have := ℏ_pos
  have hr' := zero_lt_one.trans_le hr
  have hl : L ≤ r ^ 3 * L := le_mul_of_one_le_left hL.le (one_le_pow₀ hr)
  have hlq : L * Q ≤ r ^ 3 * L * (r * Q) :=
    mul_le_mul hl (le_mul_of_one_le_left hQ.le hr) hQ.le (by positivity)
  have hs : phaseSumBound μ (r ^ 3 * L) (r * t) (r * Q) R D ≤
      r * phaseSumBound μ L t Q R D := by
    unfold phaseSumBound
    grw [← hlq, ← hl]
    exact le_of_eq (by ring)
  have hpos : 0 ≤ phaseSumBound μ (r ^ 3 * L) (r * t) (r * Q) R D := by
    unfold phaseSumBound
    positivity
  unfold phaseCostBound
  grw [hs]
  apply le_of_eq
  field_simp

private lemma split_cost {ε t Q : ℝ} (ht : 0 < t) (hQ : 0 < Q) (A B C : ℝ) :
    C * (√(ε ^ 2 * t ^ 3 * Q ^ 3) * A + √(ε ^ 2 * t * Q ^ 5) * B) ^ 2 =
      ε ^ 2 * t * Q ^ 3 * (C * (t * A + Q * B) ^ 2) := by
  have h : 0 ≤ ε ^ 2 * t * Q ^ 3 := by positivity
  rw [show ε ^ 2 * t ^ 3 * Q ^ 3 = ε ^ 2 * t * Q ^ 3 * t ^ 2 by ring,
    show ε ^ 2 * t * Q ^ 5 = ε ^ 2 * t * Q ^ 3 * Q ^ 2 by ring,
    Real.sqrt_mul h, Real.sqrt_mul h, Real.sqrt_sq ht.le, Real.sqrt_sq hQ.le,
    mul_assoc _ t, mul_assoc _ Q, ← mul_add, mul_pow, Real.sq_sqrt h]
  ring

variable {L t Q ε : ℕ → ℝ}

/-- **Vanishing cost for independent time and cut-off scales.** The terms
near and far from resonance need only satisfy their respective conditions.
No fixed relation between time and cut-off is assumed. -/
theorem tendsto_phaseCostBound (μ R D g : ℝ) (hL : Tendsto L atTop atTop)
    (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hnear : Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) atTop (𝓝 0))
    (hfar : Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0)) :
    Tendsto (fun n => phaseCostBound μ (L n) (t n) (Q n) R D g (ε n)) atTop (𝓝 0) := by
  have ha := ((((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hL).const_add
    (R / π)).pow 3).div_const (2 * (ℏ : ℝ))
  have hh := (tendsto_const_nhds (x := 2 * π)).div_atTop (hL.atTop_mul_atTop₀ hQ)
  have hb := (((((hh.const_add 1).const_mul 26).div_const ((2 * π) ^ 3)).add_const D).const_mul
    (8 * μ / ℏ ^ 2))
  have h := (((hnear.sqrt.mul ha).add (hfar.sqrt.mul hb)).pow 2).const_mul (g ^ 4 / ℏ ^ 2 * D)
  simp only [Real.sqrt_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hQ.eventually (eventually_gt_atTop 0)] with n htn hqn
  exact split_cost htn hqn _ _ _

/-- **Sharpness for the scalar estimate.** With all coefficients positive
and g nonzero, the cost tends to zero exactly when both ε²t³Q³ and ε²tQ⁵
tend to zero. The error in the collision rate may vanish more generally. -/
theorem tendsto_phaseCostBound_zero_iff {μ R D g : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hD : 0 < D) (hg : g ≠ 0) (hL : Tendsto L atTop atTop)
    (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun n => phaseCostBound μ (L n) (t n) (Q n) R D g (ε n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => tendsto_phaseCostBound μ R D g hL ht hQ h.1 h.2⟩
  have := ℏ_pos
  let A := (R / π) ^ 3 / (2 * ℏ)
  let B := 8 * μ / ℏ ^ 2 * D
  let C := g ^ 4 / ℏ ^ 2 * D
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hp := (hL.eventually (eventually_gt_atTop 0)).and
    ((ht.eventually (eventually_gt_atTop 0)).and (hQ.eventually (eventually_gt_atTop 0)))
  have lower (n : ℕ) (hn : 0 < L n ∧ 0 < t n ∧ 0 < Q n) :
      t n * A + Q n * B ≤ phaseSumBound μ (L n) (t n) (Q n) R D := by
    obtain ⟨hl, htn, hqn⟩ := hn
    unfold A B phaseSumBound
    gcongr
    · apply le_add_of_nonneg_right; positivity
    · apply le_add_of_nonneg_left; positivity
  constructor
  · have hu := h.div_const (C * A ^ 2)
    rw [zero_div] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hp] with n hn
      obtain ⟨_, htn, hqn⟩ := hn
      positivity
    filter_upwards [hp] with n hn
    have hl := (le_add_of_nonneg_right (mul_nonneg hn.2.2.le hB.le)).trans (lower n hn)
    obtain ⟨_, htn, hqn⟩ := hn
    rw [le_div_iff₀ (by positivity), phaseCostBound]
    calc
      _ = ε n ^ 2 * t n * Q n ^ 3 * (C * (t n * A) ^ 2) := by ring
      _ ≤ _ := by gcongr
  · have hu := h.div_const (C * B ^ 2)
    rw [zero_div] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hp] with n hn
      obtain ⟨_, htn, hqn⟩ := hn
      positivity
    filter_upwards [hp] with n hn
    have hl := (le_add_of_nonneg_left (mul_nonneg hn.2.1.le hA.le)).trans (lower n hn)
    obtain ⟨_, htn, hqn⟩ := hn
    rw [le_div_iff₀ (by positivity), phaseCostBound]
    calc
      _ = ε n ^ 2 * t n * Q n ^ 3 * (C * (Q n * B) ^ 2) := by ring
      _ ≤ _ := by gcongr

end

end PhyslibColdAtoms.Mixtures.Contact
