/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Limits on retuning the error inequalities

## Overview

Allow a separate positive parameter in each use of Young's inequality.
Completing the square eliminates all four parameters. Rounding the
resulting square roots outwards gives necessary conditions for any
choice in this family.

## Key results

* `StripDesign.Tuned` describes the coefficients available for a design.
* `StripDesign.Tuned.relax` gives bounds independent of the four parameters.

## Hypotheses

The algebra uses the local flight cost and the same shell, overlap and
pulse estimates as the short experiment. The bounds constrain this
family of estimates. They do not give an obstruction for other methods.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

/-- Coefficients obtained by independently tuning four positive parameters
for one strip design. The volume used for T is the nominal first-input volume. -/
structure Tuned (D : StripDesign) where
  /-- Joint weight floor per unit volume. -/
  T : ℝ
  /-- Squared amplitude mismatch allowance relative to joint weight. -/
  δ : ℝ
  /-- One-sided allowance relative to joint weight. -/
  ρ : ℝ
  /-- CHSH excess floor per pair seen by either filter. -/
  z : ℝ
  /-- Second moment allowance per seen pair for the product test. -/
  v : ℝ
  /-- Joint weight is bounded away from zero. -/
  T_pos : 0 < T
  /-- The squared mismatch allowance is nonnegative. -/
  defect : 0 ≤ δ
  /-- The one-sided allowance is nonnegative. -/
  single : 0 ≤ ρ
  /-- The excess floor is nonnegative. -/
  margin : 0 ≤ z
  /-- Either estimate for the fourth correlation may be used. -/
  moment : min 0.425 (0.379 + 4.25 * δ) ≤ v + z / 8
  /-- The lower weight estimate permits a positive trade parameter. -/
  weight : ∃ a : ℝ, 0 < a ∧
    T ≤ 2 * (a / (a + 1)) * 0.959 * 0.997 - a * flightCost D.width D.share
  /-- The mismatch estimate balances flight and reference discrepancies. -/
  mismatch : ∃ b : ℝ, 0 < b ∧
    2 * (1 + b) * flightCost D.width D.share +
      (1 + 1 / b) * (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2) ≤ δ * T
  /-- The one-sided estimate balances boundary volume and flight error. -/
  solo : ∃ c : ℝ, 0 < c ∧
    0.012 * (1 + 1 / c) + 2 * (c + 1) * flightCost D.width D.share ≤ ρ * T
  /-- The scan allows a positive parameter for the interference term. -/
  scan : ∃ τ : ℝ, 0 < τ ∧
    z + (1.734 + z) * ρ ≤ 0.08632 - 0.09195 * τ - (2.04355 + 0.09195 / (2 * τ)) * δ

-- The same completion of the square applies to three separate estimates.
private lemma weighted_square {a x y A B : ℝ} (ha : 0 < a)
    (hx : x ^ 2 ≤ A) (hy : y ^ 2 ≤ B) :
    (x + y) ^ 2 ≤ (1 + 1 / a) * A + (1 + a) * B := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1 + 1 / a))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1 + a)))
  field_simp
  linarith only [sq_nonneg (x - a * y)]


/-- A lower bound on the required root discrepancy allowance from
any lower estimate on the root mean square reference error. -/
theorem Tuned.mismatch_lower {D : StripDesign} (E : Tuned D) {r : ℝ}
    (hr : r ^ 2 ≤ D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2) :
    r + 1.414213562373095 * √(flightCost D.width D.share) ≤ √E.δ * √E.T := by
  have hu := D.share_pos
  have hw := D.positive
  have hf : 0 ≤ flightCost D.width D.share := by unfold flightCost; positivity
  have hy : (1.414213562373095 * √(flightCost D.width D.share)) ^ 2 ≤
      2 * flightCost D.width D.share := by
    rw [mul_pow, Real.sq_sqrt hf]
    linarith only [hf]
  obtain ⟨b, hb, h⟩ := E.mismatch
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt E.defect, Real.sq_sqrt E.T_pos.le]
  exact (weighted_square hb hr hy).trans (by linarith only [h])

/-- Eliminating the four tuning parameters gives necessary bounds on joint
weight, mismatch, one-sided weight and CHSH excess. The numerical constants
are rounded in directions that preserve every feasible choice. -/
theorem Tuned.relax {D : StripDesign} (E : Tuned D) :
    let y := Real.sqrt (flightCost D.width D.share)
    let w := Real.sqrt E.T
    w + y ≤ 1.382839831650796 ∧
      0.577347017245277 * D.width + 0.00008676986970408 + 1.414213562373095 * y ≤ Real.sqrt E.δ * w ∧
      0.109544511501033 + 1.414213562373095 * y ≤ Real.sqrt E.ρ * w ∧
      E.z + (1.734 + E.z) * E.ρ + 2.04355 * E.δ + 0.130036937060206 * Real.sqrt E.δ ≤ 0.08632 := by
  have hw := D.positive
  have hu := D.share_pos
  have hf : 0 ≤ flightCost D.width D.share := by unfold flightCost; positivity
  have hy : (1.414213562373095 * √(flightCost D.width D.share)) ^ 2 ≤ 2 * flightCost D.width D.share := by
    rw [mul_pow, Real.sq_sqrt hf]
    linarith only [hf]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := E.weight
    apply le_of_sq_le_sq _ (by norm_num)
    refine (weighted_square ha (Real.sq_sqrt E.T_pos.le).le (Real.sq_sqrt hf).le).trans ?_
    have h' := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp h)
      (by positivity : 0 ≤ 1 + 1 / a)
    rw [show (1 + 1 / a) * (2 * (a / (a + 1)) * 0.959 * 0.997) = 2 * 0.959 * 0.997 by
      field_simp] at h'
    field_simp at h' ⊢
    linarith only [h', ha]
  · have hx : (0.577347017245277 * D.width + 0.00008676986970408) ^ 2 ≤
        D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2 := by
      linarith only [sq_nonneg (D.width - 0.025652508), sq_nonneg (D.width - 0.025652509)]
    exact E.mismatch_lower hx
  · obtain ⟨c, hc, h⟩ := E.solo
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt E.single, Real.sq_sqrt E.T_pos.le]
    refine (weighted_square hc (by norm_num : (0.109544511501033 : ℝ) ^ 2 ≤ 0.012) hy).trans ?_
    linarith only [h]
  · obtain ⟨τ, hτ, h⟩ := E.scan
    have h' : 0.130036937060206 * √E.δ ≤ 0.09195 * τ + 0.09195 / (2 * τ) * E.δ := by
      field_simp
      linarith only [sq_nonneg (1.414213562373095 * τ - √E.δ), Real.sq_sqrt E.defect, sq_nonneg τ,
        mul_nonneg hτ.le (Real.sqrt_nonneg E.δ)]
    linarith only [h, h']

namespace Tuned

variable {D : StripDesign} (E : Tuned D)

/-- Joint admission floor obtained before rounding the weight ratio. -/
def fraction : ℝ := (5 / 10 ^ 9) * D.share * E.T / 0.0681

/-- Product multiplier at the chosen margin and second moment allowance. -/
def bet : ℝ := E.z / (16 * E.v)

/-- The fully coherent scan sets an upper limit on the margin. -/
lemma z_le : E.z ≤ 0.08632 := by
  have h := mul_nonneg (by linarith only [E.margin] : 0 ≤ 1.734 + E.z) E.single
  linarith only [E.relax.2.2.2, h, E.defect, Real.sqrt_nonneg E.δ]

/-- Both ways of estimating the fourth correlation give a positive
second moment allowance. -/
lemma moment_le : 0.3682 ≤ E.v := by
  have h : 0.379 ≤ min 0.425 (0.379 + 4.25 * E.δ) :=
    le_min (by norm_num) (by linarith only [E.defect])
  linarith only [h.trans E.moment, E.z_le]

end Tuned

end

end PhyslibColdAtoms.Scattering.StripDesign
