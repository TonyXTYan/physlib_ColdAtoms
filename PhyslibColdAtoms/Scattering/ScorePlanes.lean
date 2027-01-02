/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.YoungBounds

/-!
# Two supporting planes for the retuned score

## Overview

Use p and q for the square roots of the relative mismatch and one-sided
allowances. To compare a trial rate with a fixed target, first bound
the product of the available excess and a linear function of p and q.
The square of this bound is controlled by the second moment expression.
All constants are rational. The proofs use nonnegative squares about
a common reference point.

## Key results

* `StripDesign.Tuned.room_target` bounds the product by an affine function.
* `StripDesign.Tuned.tangent_sq` bounds the square of that function.
* `StripDesign.Tuned.weight_target` translates a proposed trial count
  into a necessary bound on the joint weight.
* `StripDesign.Tuned.excess_target` performs the same comparison for
  the proposed excess on all incident pairs.

## Hypotheses

The supporting inequalities hold for nonnegative p and q. Their use as trial
bounds requires the corresponding scan and second moment estimates.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign.Tuned

noncomputable section

/-- Available excess after the mismatch and one-sided penalties,
before division by the relative seen weight. -/
def room (p q : ℝ) : ℝ :=
  0.08632 - 0.130036937060206 * p - 2.04355 * p ^ 2 - 1.734 * q ^ 2

/-- Affine function of the two relative error amplitudes used
to test the required joint weight. -/
def target (p q : ℝ) : ℝ :=
  0.86480688242795 + 3.75731356336292 * p + 5.68915074924896 * q

/-- Common affine bound linking the scan and second moment estimates. -/
def tangent (p q : ℝ) : ℝ :=
  0.098251930524893 + 0.018362904284036 * p + 0.021263105962064 * q

local notation "p₀" => (0.013287565012193 : ℝ)
local notation "q₀" => (0.08185253177176 : ℝ)

/-- The loss of scan excess pays for the increase of the affine target. -/
theorem room_target {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    room p q * target p q ≤ tangent p q := by
  unfold room target tangent
  -- The first four squares remove the cubics. The small displacements
  -- of the last two absorb the rounding of the slopes.
  linarith only [mul_nonneg hp (sq_nonneg (p - p₀)), mul_nonneg hq (sq_nonneg (q - q₀)),
    mul_nonneg hq (sq_nonneg (p - p₀)), mul_nonneg hp (sq_nonneg (q - q₀)),
    sq_nonneg ((p - p₀) + (q - q₀)), sq_nonneg (p - p₀), sq_nonneg (q - q₀),
    sq_nonneg (p - p₀ - 0.000000001), sq_nonneg (q - q₀ - 0.000000001)]

/-- The square of the affine bound fits under the scaled second moment
polynomial on the whole nonnegative quadrant. -/
theorem tangent_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    tangent p q ^ 2 ≤ 0.02674164742763972 *
      (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) - room p q / 8) * (1 + q ^ 2)) := by
  unfold tangent room
  -- The first three squares reduce the terms of degrees six and four.
  linarith only [sq_nonneg (p * q ^ 2 - p₀ * q₀ ^ 2), sq_nonneg (p * q - p₀ * q₀),
    sq_nonneg (q ^ 2 - q₀ ^ 2), mul_nonneg hp (sq_nonneg (q - q₀)),
    sq_nonneg ((p - p₀) - (q - q₀)), sq_nonneg (p - p₀), sq_nonneg (q - q₀), hp, hq]

variable {D : StripDesign} {J : D.Allowance} (E : Tuned D J)

private lemma scaled (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2) :
    0.02674164742763972 * E.v ≤ D.share * E.T * E.z ^ 2 := by
  unfold fraction at hn
  ring_nf at hn
  linarith only [hn, E.moment_le]

private lemma margin_lower (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2) :
    0.07 < E.z := by
  have hr : √E.T ≤ 1.383 := by
    linarith only [E.relax.1, Real.sqrt_nonneg (J.cost)]
  have hw := pow_le_pow_left₀ (Real.sqrt_nonneg E.T) hr 2
  rw [Real.sq_sqrt E.T_pos.le] at hw
  by_contra! hz
  have h := mul_le_mul (mul_le_mul D.share_le hw E.T_pos.le (by norm_num))
    (pow_le_pow_left₀ E.margin hz 2) (sq_nonneg _) (by norm_num)
  linarith only [E.moment_le, E.scaled hn, h]

/-- The scan bounds the available margin even at the best choice of
comparison parameter. -/
lemma scan_le :
    E.z * (1 + (√E.ρ) ^ 2) ≤ room (√E.δ) (√E.ρ) := by
  unfold room
  rw [Real.sq_sqrt E.defect, Real.sq_sqrt E.single]
  linarith only [E.relax.2.2.2]

/-- Compare a proposed count with any squared affine bound of the same
form. The scale k is a lower bound on the required squared score per
unit of second moment. -/
theorem weight_target_of_sq {k : ℝ} {P : ℝ → ℝ → ℝ}
    (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2)
    (hk : 0 ≤ k) (h : k * E.v ≤ D.share * E.T * E.z ^ 2)
    (hP : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ room p q →
      (room p q * P p q) ^ 2 ≤
        k * (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) - room p q / 8) * (1 + q ^ 2))) :
    P (√E.δ) (√E.ρ) ≤ √D.share * √E.T := by
  let p := √E.δ
  let q := √E.ρ
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hz : 0.07 < E.z := E.margin_lower hn
  have hd : 0.379 + 4.25 * p ^ 2 ≤ E.v + E.z / 8 := by
    rw [show p ^ 2 = E.δ from Real.sq_sqrt E.defect]
    have h := mul_nonneg (by linarith only [hz] : 0 ≤ 1.734 + E.z) E.single
    refine le_trans (le_min ?_ le_rfl) E.moment
    linarith only [E.relax.2.2.2, h, hp, hz]
  have hs : E.z * (1 + q ^ 2) ≤ room p q := E.scan_le
  have hu : 0 ≤ 1 + q ^ 2 := by positivity
  have hz' : 0 < E.z := lt_trans (by norm_num) hz
  have hr : 0 < room p q := lt_of_lt_of_le (by positivity) hs
  have hv : (0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) - room p q / 8 ≤ E.v * (1 + q ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right hd hu, hs]
  have hw := D.share_pos
  have ht' := E.T_pos
  apply le_of_mul_le_mul_left _ hr
  apply le_of_sq_le_sq _ (by positivity)
  refine (hP hp hq hr.le).trans ?_
  calc
    _ ≤ k * (E.v * (1 + q ^ 2) * (1 + q ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hu) hk
    _ = k * E.v * (1 + q ^ 2) ^ 2 := by ring
    _ ≤ D.share * E.T * E.z ^ 2 * (1 + q ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (D.share * E.T) * (E.z * (1 + q ^ 2)) ^ 2 := by ring
    _ ≤ (D.share * E.T) * room p q ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
    _ = (room p q * (√D.share * √E.T)) ^ 2 := by
      rw [mul_pow (room p q), mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt ht'.le, mul_comm]

/-- At the proposed count, the required square root of the joint weight
must lie above the affine target. The first step selects the active
second moment bound by ruling out a large mismatch. -/
theorem weight_target (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2) :
    target (√E.δ) (√E.ρ) ≤ √D.share * √E.T := by
  refine E.weight_target_of_sq hn (by norm_num) (E.scaled hn) ?_
  intro p q hp hq hr
  have ht : 0 ≤ target p q := by unfold target; positivity
  exact (pow_le_pow_left₀ (mul_nonneg hr ht) (room_target hp hq) 2).trans (tangent_sq hp hq)

/-- Affine target for the second objective, the CHSH excess
on all pairs. -/
def excessTarget (p q : ℝ) : ℝ :=
  1.12740022799298 + 1.76662600029831 * p + 2.80490437060684 * q

private def cap (p q : ℝ) : ℝ :=
  0.117282367262787 - 0.12825740885691 * p - 0.18737401575733 * q

local notation "p₁" => (0.0136443968729 : ℝ)
local notation "q₁" => (0.081667572183166 : ℝ)

private lemma room_excess {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    room p q * excessTarget p q ≤ cap p q := by
  unfold room excessTarget cap
  linarith only [mul_nonneg hp (sq_nonneg (p - p₁)), mul_nonneg hq (sq_nonneg (q - q₁)),
    mul_nonneg hq (sq_nonneg (p - p₁)), mul_nonneg hp (sq_nonneg (q - q₁)),
    sq_nonneg ((p - p₁) + (q - q₁)), sq_nonneg (p - p₁), sq_nonneg (q - q₁),
    sq_nonneg (p - p₁ - 0.000000001), sq_nonneg (q - q₁ - 0.000000001), hp, hq]

private lemma cap_le (p q : ℝ) :
    cap p q * excessTarget p q ≤ 0.1374581805620052 * (1 + q ^ 2) := by
  unfold cap excessTarget
  linarith only [sq_nonneg ((p - p₁) + 1.6 * (q - q₁)), sq_nonneg (p - p₁),
    sq_nonneg (q - q₁), sq_nonneg (p - p₁ - 0.000000001),
    sq_nonneg (q - q₁ - 0.000000001)]

/-- A lower bound on the excess forces a lower bound on the joint
amplitude from any matching squared affine estimate. -/
theorem excess_target_of_sq {k : ℝ} {P : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hl : k ≤ D.share * E.T * E.z)
    (hP : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → room p q * P p q ^ 2 ≤ k * (1 + q ^ 2)) :
    P (√E.δ) (√E.ρ) ≤ √D.share * √E.T := by
  let p := √E.δ
  let q := √E.ρ
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hu := D.share_pos
  have ht := E.T_pos
  have hz : 0 < E.z := by
    by_contra! h
    linarith only [hk, hl, mul_nonpos_of_nonneg_of_nonpos (mul_pos hu ht).le h]
  have hr : 0 < room p q := lt_of_lt_of_le
    (show 0 < E.z * (1 + q ^ 2) by positivity) E.scan_le
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hr
  rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt ht.le]
  refine (hP hp hq).trans ?_
  have hs : E.z * (1 + q ^ 2) ≤ room p q := E.scan_le
  linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hu ht).le,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 + q ^ 2 by positivity)]

/-- A proposed all-pair excess at the stated level would also require
the joint weight to reach a particular affine target. -/
theorem excess_target (hx : 0.00000001009237742746 ≤ E.fraction * E.z) :
    excessTarget (√E.δ) (√E.ρ) ≤ √D.share * √E.T := by
  unfold fraction at hx
  ring_nf at hx
  have hl : 0.1374581805620052 ≤ D.share * E.T * E.z := by linarith only [hx]
  refine E.excess_target_of_sq (by norm_num) hl ?_
  intro p q hp hq
  have hm : 0 ≤ excessTarget p q := by unfold excessTarget; positivity
  rw [sq (excessTarget _ _), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (room_excess hp hq) hm).trans (cap_le p q)

end

end PhyslibColdAtoms.Scattering.StripDesign.Tuned
