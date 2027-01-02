/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripDesign

/-!
# Quantities to optimise in a moving-source Bell test

## Overview

The same two positive functions of residual phase half-width enter
every design. The excess per seen pair is bounded below by a quadratic
and the second moment per seen pair is bounded above by another. The
incident fraction supplies the dependence on flight time and count.

The fixed-count product test needs n times the information bound to be
at least 1536. This is a sufficient condition for a particular test.
Maximising the certified excess instead gives a different design.

## Key results

* `StripDesign.admission` measures the guaranteed fraction on both arms.
* `StripDesign.excess` is the guaranteed CHSH excess per incident pair.
* `StripDesign.rate` determines the sufficient sample size.
* `StripDesign.tolerance` bounds the shear of total momentum.

## Hypotheses

These definitions are algebraic. Their statistical interpretation uses
the moving-source model and requires nominal first-input volume at
least 10⁻¹¹ and flight time at least 10⁸. The optimisation compares these
bounds, with no assumption on the time required to prepare a pair.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

/-- Lower bound on the CHSH excess per pair seen by either filter. -/
def margin (h : ℝ) : ℝ := 0.074 - 0.055 * h - 0.36 * h ^ 2

/-- Upper bound on the second moment of the change in wins per seen pair. -/
def moment (h : ℝ) : ℝ := 0.37 + 0.007 * h + 0.8 * h ^ 2

/-- Even the widest strips in the comparison have a positive margin. -/
theorem margin_pos {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 0.3) : 0 < margin h := by
  unfold margin
  linarith only [hu, pow_le_pow_left₀ hl hu 2]

/-- The second moment allowance is strictly positive. -/
theorem moment_pos {h : ℝ} (hh : 0 ≤ h) : 0 < moment h := by
  unfold moment
  positivity

variable (D : StripDesign)

/-- The number of turns per unit flight time. -/
def density : ℝ := (2 * (D.radius : ℝ) + 1) / D.time

/-- Maximum allowed absolute difference between the first two
components of the **total** momentum of the incident pair. -/
def tolerance : ℝ := 0.004 * D.width / D.time

/-- The long-flight estimate applies and the first-input volume is large
enough to absorb the absolute preparation and finite-flight errors. -/
def Eligible : Prop := 100000000 ≤ D.time ∧ 1 / 10 ^ 11 ≤ volume.real D.selection.labels

/-- Guaranteed joint admission probability, including both input rungs. -/
def admission : ℝ := 0.0448 * D.width * D.density

/-- Lower bound on S − 2 with the four phases fixed in advance. -/
def excess : ℝ := D.admission * margin D.width

/-- The product test succeeds at n times this bound at least 1536.
This quantity is dimensionless and does not count events per second. -/
def rate : ℝ := D.admission * (margin D.width ^ 2 / moment D.width)

/-- Bet fixed before any records are collected. -/
def bet : ℝ := margin D.width / (16 * moment D.width)

/-- This form of the volume condition is convenient for numerical designs. -/
theorem eligible_iff : D.Eligible ↔
    100000000 ≤ D.time ∧ D.time ≤ 160000000 * D.width * (2 * (D.radius : ℝ) + 1) := by
  rw [Eligible, D.volume_eq, le_div_iff₀ D.time_pos]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> linarith only [h]

/-- The admission floor is 28 times the nominal label volume. -/
theorem admission_eq : D.admission = 28 * volume.real D.selection.labels := by
  rw [admission, density, D.volume_eq]
  ring

/-- The rational coefficient accounts for two branches, pulse-independent
filter losses and the normalisation of the incident state. -/
lemma admission_pos : 0 < D.admission := by
  have ht := D.time_pos
  have hw := D.positive
  unfold admission density
  positivity

/-- The two positive factors give a strictly positive trial bound. -/
lemma rate_pos : 0 < D.rate :=
  mul_pos D.admission_pos (div_pos (pow_pos (margin_pos D.positive.le D.narrow) 2)
    (moment_pos D.positive.le))

/-- The bet is in the allowed open interval for the product test. -/
theorem bet_mem : D.bet ∈ Ioo (0 : ℝ) 1 := by
  have hv := moment_pos D.positive.le
  refine ⟨div_pos (margin_pos D.positive.le D.narrow) (by positivity), ?_⟩
  rw [bet, div_lt_iff₀ (by positivity), one_mul]
  unfold moment margin
  linarith only [D.positive, sq_nonneg D.width]

/-- The trial bound uses the largest bet allowed by these two
quadratic estimates. -/
theorem bet_eq : 16 * D.bet * moment D.width = margin D.width := by
  have hv := moment_pos D.positive.le
  rw [bet]
  field_simp

/-- The stated sufficient count is the product test's exponent condition
after substituting the bet and the joint fraction floor. -/
theorem count_iff (n : ℕ) :
    1536 ≤ (n : ℝ) * D.rate ↔
      6 ≤ (n : ℝ) * D.bet ^ 2 * (moment D.width * D.admission) := by
  have hv := moment_pos D.positive.le
  have he : (n : ℝ) * D.bet ^ 2 * (moment D.width * D.admission) =
      n * D.rate / 256 := by
    rw [bet, rate]
    field_simp
    ring
  rw [he]
  constructor <;> intro h <;> linarith only [h]

end
end PhyslibColdAtoms.Scattering.StripDesign
