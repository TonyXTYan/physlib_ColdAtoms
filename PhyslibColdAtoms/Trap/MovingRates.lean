/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.DopplerRange
import PhyslibColdAtoms.Trap.DopplerLimit

/-!
# Scattering and recoil heating at nonzero axial velocity

## Overview

In six equal plane waves, put `u = kv/Γ` and `d = Δ/Γ`. The two axial
rates have equal and opposite first-order shifts. Each of the other
four beams has no Doppler shift, but its saturation changes because
the two axial beams are now off its line. Consequently the total rate
and the local contribution of the kicks to the growth of mean squared
momentum both differ from their stationary values at order at most
`u²`. Here stationary values mean the rates at zero speed.

## Key results

* `moving_moment` splits the change at momentum p into work by the
  radiation force and a heating rate that depends on the velocity.
* `moving_cap` caps the total event intensity at every speed.
* `rate_freeze` and `diffusion_freeze` bound the errors made by
  replacing the moving rates by the rates at rest.

## Hypotheses

Use the same shared-saturation approximation as `Doppler` with a
vanishing magnetic field and a velocity along one beam. The rates
follow the instantaneous velocity, with no internal relaxation delay.
Emission is isotropic in the second-moment calculation. The error
bounds compare two calculations within this rate model.
-/

namespace PhyslibColdAtoms.Doppler
noncomputable section

/-- Mean of the rates from the two axial beams at zero magnetic field. -/
def axialMean (Γ Δ s u : ℝ) : ℝ :=
  (axialRate Γ Δ s u 0 + axialRate Γ Δ s (-u) 0) / 2

/-- Rate of each transverse beam. All four are on the same line.
The two axial contributions are displaced by ±u. -/
def transverseRate (Γ Δ s u : ℝ) : ℝ :=
  Γ / 2 * s / line (Δ / Γ) 0 (4 * s + 2 * part s s u)

/-- Total number of cycles per unit time at the specified Doppler shift. -/
def movingRate (Γ Δ s u : ℝ) : ℝ :=
  2 * axialMean Γ Δ s u + 4 * transverseRate Γ Δ s u

/-- Instantaneous increase of squared axial momentum per unit time
from random recoils, excluding the term linear in momentum. -/
def movingDiffusion (ħ k Γ Δ s u : ℝ) : ℝ :=
  (ħ * k) ^ 2 * (2 * axialMean Γ Δ s u + movingRate Γ Δ s u / 3)

/-- Second-moment equation at velocity v. Use p = m v for momentum. -/
theorem moving_moment (ħ k Γ Δ s v p : ℝ) :
    let u := k * v / Γ
    axialRate Γ Δ s u 0 * kick (ħ * k) 1 p +
      axialRate Γ Δ s (-u) 0 * kick (ħ * k) (-1) p +
      4 * transverseRate Γ Δ s u * kick (ħ * k) 0 p =
      2 * p * force ħ k Γ Δ s v + movingDiffusion ħ k Γ Δ s u := by
  intro u
  rw [moment_change, force, axial_eq, neg_zero, movingDiffusion, movingRate, axialMean]
  unfold u
  ring

/-- Both the cycle rate and the random heating reduce to the previous
values at rest. -/
theorem moving_zero (ħ k Γ Δ s : ℝ) :
    movingRate Γ Δ s 0 = 6 * restRate Γ Δ s ∧
    movingDiffusion ħ k Γ Δ s 0 = diffusion ħ k Γ Δ s := by
  have h : transverseRate Γ Δ s 0 = restRate Γ Δ s := by
    rw [transverseRate, ← axialRate_zero, axialRate, shared_zero]
    simp [part, show 4 * s + 2 * s = 6 * s by ring]
  simp only [movingDiffusion, movingRate, axialMean, neg_zero, axialRate_zero, h, diffusion_eq]
  constructor <;> ring

variable {Γ s : ℝ}

private theorem axial_bounds (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    0 ≤ axialRate Γ Δ s u 0 ∧ axialRate Γ Δ s u 0 ≤ Γ / 2 * s / (1 + s) := by
  have h : s ≤ shared s u 0 := by
    unfold shared part
    exact le_add_of_nonneg_right (by positivity) |>.trans
      ((le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  unfold axialRate
  have := line_pos (shared_nonneg hs u 0) (Δ / Γ) u
  refine ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (by positivity) ?_⟩
  unfold line
  linarith [sq_nonneg (Δ / Γ - u)]

private theorem transverse_bounds (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    0 ≤ transverseRate Γ Δ s u ∧ transverseRate Γ Δ s u ≤ Γ / 2 * s / (1 + 4 * s) := by
  unfold transverseRate line
  have h : 0 ≤ part s s u := by unfold part; positivity
  refine ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (by positivity) ?_⟩
  linarith [sq_nonneg (Δ / Γ - 0)]

/-- Every axial beam saturates at least itself. A transverse beam
shares the entire transverse power, regardless of the axial speed. -/
theorem moving_cap (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    0 ≤ movingRate Γ Δ s u ∧
      movingRate Γ Δ s u ≤ Γ * (s / (1 + s) + 2 * s / (1 + 4 * s)) := by
  have h₁ := axial_bounds hΓ hs Δ u
  have h₂ := axial_bounds hΓ hs Δ (-u)
  have h₃ := transverse_bounds hΓ hs Δ u
  rw [movingRate, axialMean]
  constructor
  · linarith
  · rw [show Γ * (s / (1 + s) + 2 * s / (1 + 4 * s)) =
        2 * (Γ / 2 * s / (1 + s)) + 4 * (Γ / 2 * s / (1 + 4 * s)) by ring]
    linarith

/-- A symmetric pair has a common product of denominators. -/
theorem axialMean_eq (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    let d := Δ / Γ
    let S := shared s u 0
    axialMean Γ Δ s u =
      Γ / 2 * s * (1 + S + 4 * d ^ 2 + 4 * u ^ 2) / pair d u S := by
  intro d S
  have hp : 0 < line d u S := line_pos (shared_nonneg hs u 0) d u
  have hm : 0 < line d (-u) S := line_pos (shared_nonneg hs u 0) d (-u)
  have he : shared s (-u) 0 = shared s u 0 := by simpa using shared_neg s u 0
  rw [axialMean, axialRate, axialRate, he, pair]
  change (Γ / 2 * s / line d u S + Γ / 2 * s / line d (-u) S) / 2 = _
  field_simp [hp.ne', hm.ne']
  simp only [line]
  ring

private theorem pair_error (hs : 0 ≤ s) (d u : ℝ) :
    let A := 1 + 6 * s + 4 * d ^ 2
    let B := 1 + shared s u 0 + 4 * d ^ 2 + 4 * u ^ 2
    |A * B - pair d u (shared s u 0)| ≤ 68 / 3 * u ^ 2 * B := by
  intro A B
  have h₁ : -(4 * u ^ 2) ≤ A - B := by unfold A B; linarith [saturation_loss hs u]
  have h₂ : A - B ≤ 20 / 3 * u ^ 2 := by unfold A B; linarith [saturation_loss hs u]
  have h₃ : 4 * d ^ 2 ≤ B := by unfold B; linarith [shared_nonneg hs u 0, sq_nonneg u]
  have hb : 0 ≤ B := le_trans (by positivity) h₃
  rw [pair_eq, abs_le]
  change _ ≤ A * B - (B ^ 2 - 64 * d ^ 2 * u ^ 2) ∧
    A * B - (B ^ 2 - 64 * d ^ 2 * u ^ 2) ≤ _
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hb, mul_nonneg (sq_nonneg u) hb,
      mul_nonneg (sq_nonneg u) (sq_nonneg d)]
  · linarith [mul_le_mul_of_nonneg_right h₂ hb, mul_le_mul_of_nonneg_left h₃ (sq_nonneg u)]

/-- Relative error for the sum of the two axial rates. The denominator
is the value at the moving atom's speed. -/
theorem axial_freeze (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    (1 + 6 * s + 4 * (Δ / Γ) ^ 2) * |axialMean Γ Δ s u - restRate Γ Δ s| ≤
      68 / 3 * u ^ 2 * axialMean Γ Δ s u := by
  let d := Δ / Γ
  let A := 1 + 6 * s + 4 * d ^ 2
  let B := 1 + shared s u 0 + 4 * d ^ 2 + 4 * u ^ 2
  let P := pair d u (shared s u 0)
  let R := axialMean Γ Δ s u
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by have := shared_nonneg hs u 0; unfold B; positivity
  have hP : 0 < P := pair_pos (shared_nonneg hs u 0) d u
  have hr : 0 ≤ R := by rw [show R = Γ / 2 * s * B / P from axialMean_eq hΓ hs Δ u]; positivity
  have hrp : R * P = Γ / 2 * s * B := by
    rw [show R = Γ / 2 * s * B / P from axialMean_eq hΓ hs Δ u, div_mul_cancel₀ _ hP.ne']
  have h0 : A * restRate Γ Δ s = Γ / 2 * s := by
    change A * (Γ / 2 * (6 * s) / A / 6) = _
    field_simp
  have he : A * (R - restRate Γ Δ s) * B = (A * B - P) * R := by
    rw [mul_sub, h0, sub_mul, ← hrp]
    ring
  apply le_of_mul_le_mul_right _ hB
  calc
    _ = |A * (R - restRate Γ Δ s) * B| := by
      rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB]
    _ = |A * B - P| * R := by rw [he, abs_mul, abs_of_nonneg hr]
    _ ≤ _ := by
      rw [mul_right_comm (68 / 3 * u ^ 2) _ B]
      exact mul_le_mul_of_nonneg_right (pair_error hs d u) hr

/-- Leaving resonance with the axial beams weakens the saturation of
the transverse beams. Their rate cannot fall below the rate at rest. -/
theorem transverse_freeze (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    let A := 1 + 6 * s + 4 * (Δ / Γ) ^ 2
    restRate Γ Δ s ≤ transverseRate Γ Δ s u ∧
      A * |transverseRate Γ Δ s u - restRate Γ Δ s| ≤
      8 / 3 * u ^ 2 * transverseRate Γ Δ s u := by
  intro A
  let R := transverseRate Γ Δ s u
  let B := line (Δ / Γ) 0 (4 * s + 2 * part s s u)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B line part; positivity
  have hr : 0 ≤ R := (transverse_bounds hΓ hs Δ u).1
  have he : A * (R - restRate Γ Δ s) = (2 * (s - part s s u)) * R := by
    have h0 : A * restRate Γ Δ s = Γ / 2 * s := by
      change A * (Γ / 2 * (6 * s) / A / 6) = _
      field_simp
    have h1 : B * R = Γ / 2 * s := mul_div_cancel₀ _ hB.ne'
    rw [mul_sub, h0, ← h1, ← sub_mul]
    unfold A B line
    ring
  have hh := part_loss hs u
  have hx : restRate Γ Δ s ≤ R := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hA
    rw [he]
    exact mul_nonneg (by linarith) hr
  refine ⟨hx, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx), he]
  exact mul_le_mul_of_nonneg_right (by linarith) hr

private theorem weighted_freeze {A D x y z a b : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : A * |x - z| ≤ D * x) (hy : A * |y - z| ≤ D * y) :
    A * |a * x + b * y - (a + b) * z| ≤ D * (a * x + b * y) := by
  rw [show a * x + b * y - (a + b) * z = a * (x - z) + b * (y - z) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hA).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private theorem transverse_coarse (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    (1 + 6 * s + 4 * (Δ / Γ) ^ 2) * |transverseRate Γ Δ s u - restRate Γ Δ s| ≤
      68 / 3 * u ^ 2 * transverseRate Γ Δ s u := by
  have h := (transverse_freeze hΓ hs Δ u).2
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg u])
    (transverse_bounds hΓ hs Δ u).1)

/-- Error in the total photon rate when the atom is treated as at rest. -/
theorem rate_freeze (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
    (1 + 6 * s + 4 * (Δ / Γ) ^ 2) * |movingRate Γ Δ s u - 6 * restRate Γ Δ s| ≤
      68 / 3 * u ^ 2 * movingRate Γ Δ s u := by
  rw [movingRate, show 6 * restRate Γ Δ s = (2 + 4) * restRate Γ Δ s by norm_num]
  exact weighted_freeze (by positivity) (by norm_num) (by norm_num)
    (axial_freeze hΓ hs Δ u) (transverse_coarse hΓ hs Δ u)

/-- Error in the recoil contribution to the growth of mean squared momentum
when the transverse and axial rates are frozen at zero velocity. -/
theorem diffusion_freeze (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ u : ℝ) :
    (1 + 6 * s + 4 * (Δ / Γ) ^ 2) *
        |movingDiffusion ħ k Γ Δ s u - diffusion ħ k Γ Δ s| ≤
      68 / 3 * u ^ 2 * movingDiffusion ħ k Γ Δ s u := by
  have h := weighted_freeze (by positivity : 0 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2)
    (by positivity : 0 ≤ (ħ * k) ^ 2 * (8 / 3))
    (by positivity : 0 ≤ (ħ * k) ^ 2 * (4 / 3))
    (axial_freeze hΓ hs Δ u) (transverse_coarse hΓ hs Δ u)
  rw [diffusion_eq, movingDiffusion, movingRate]
  convert h using 3 <;> ring

end
end PhyslibColdAtoms.Doppler
