/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.Doppler

/-!
# A speed range for linear friction

## Overview

How much of a six-beam force does the term linear in velocity get
right? The line shifts by `u = kv/Γ`. The difference of the two rates
is odd in `u` and the common saturation falls quadratically. Factoring
the exact difference leaves only the product of the line denominators
to compare with its value at zero.

## Key results

* `saturation_loss` bounds the light lost from the common saturation.
* `linear_error` bounds the absolute force error by
  `30 u² / (1 + 6s + 4(Δ/Γ)²)` times the magnitude of the nonlinear force.
* `one_percent` gives a sufficient speed interval for one per cent error.

## Hypotheses

Use six equal plane waves, the shared saturation of `Doppler` and motion
along one beam at the centre, with positive linewidth and nonnegative
saturation. The comparison is between two forces in that same rate
model. It does not bound the error of the rate model itself.
-/

namespace PhyslibColdAtoms.Doppler

/-- A relative shift x reduces a beam’s contribution to shared saturation
by at most 4x²/3, uniformly in the per-beam saturation. -/
theorem part_loss {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ s - part s s x ∧ s - part s s x ≤ 4 / 3 * x ^ 2 := by
  have he : s - part s s x = s * 4 * x ^ 2 / (1 + 3 * s + 4 * x ^ 2) := by
    unfold part
    field_simp
    ring
  rw [he]
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

/-- At every speed, only a quadratic amount of saturation can be lost. -/
theorem saturation_loss {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    0 ≤ 6 * s - shared s u 0 ∧ 6 * s - shared s u 0 ≤ 32 / 3 * u ^ 2 := by
  have he : part s (2 * s) u = 2 * part s s u := by unfold part; ring
  simp only [shared, he, sub_zero, add_zero]
  constructor <;> linarith [part_loss hs (2 * u), part_loss hs u]

/-- The product of the two denominators has no linear term in the shift. -/
theorem pair_eq (d u B : ℝ) :
    pair d u B = (1 + B + 4 * d ^ 2 + 4 * u ^ 2) ^ 2 - 64 * d ^ 2 * u ^ 2 := by
  unfold pair line
  ring

private theorem denominator_error {s : ℝ} (hs : 0 ≤ s) (d u : ℝ)
    (hu : u ^ 2 ≤ 1 + 6 * s + 4 * d ^ 2) :
    let A := 1 + 6 * s + 4 * d ^ 2
    |A ^ 2 - pair d u (shared s u 0)| ≤ 30 * A * u ^ 2 := by
  intro A
  let B := 1 + shared s u 0 + 4 * d ^ 2 + 4 * u ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by have := shared_nonneg hs u 0; unfold B; positivity
  have h₁ : A - 20 / 3 * u ^ 2 ≤ B := by unfold A B; linarith [saturation_loss hs u]
  have h₂ : B ≤ A + 4 * u ^ 2 := by unfold A B; linarith [saturation_loss hs u]
  have h₃ : 4 * d ^ 2 ≤ A := by unfold A; linarith
  rw [pair_eq, abs_le]
  change -(30 * A * u ^ 2) ≤ A ^ 2 - (B ^ 2 - 64 * d ^ 2 * u ^ 2) ∧
    A ^ 2 - (B ^ 2 - 64 * d ^ 2 * u ^ 2) ≤ 30 * A * u ^ 2
  have hA' := mul_nonneg hA.le (sq_nonneg u)
  constructor
  · have hB' := pow_le_pow_left₀ hB.le h₂ 2
    have hU := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    change u ^ 2 * u ^ 2 ≤ A * u ^ 2 at hU
    linarith [mul_nonneg (sq_nonneg d) (sq_nonneg u)]
  · linarith [mul_le_mul_of_nonneg_left h₁ hA.le, sq_nonneg (A - B),
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg u)]

/-- Finite-velocity error of the friction approximation, relative to the
full model force. Multiplication keeps the statement valid at zero force. -/
theorem linear_error {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ)
    (hv : (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2) :
    (1 + 6 * s + 4 * (Δ / Γ) ^ 2) * |force ħ k Γ Δ s v + damping ħ k Γ Δ s * v| ≤
      30 * (k * v / Γ) ^ 2 * |force ħ k Γ Δ s v| := by
  let A := 1 + 6 * s + 4 * (Δ / Γ) ^ 2
  let u := k * v / Γ
  let P := pair (Δ / Γ) u (shared s u 0)
  let F := force ħ k Γ Δ s v
  have hA : 0 < A := by unfold A; positivity
  have hP : 0 < P := pair_pos (shared_nonneg hs _ _) _ _
  have hf : F * P = 8 * ħ * k ^ 2 * s * (Δ / Γ) * v := by
    unfold F
    rw [force_eq hΓ hs]
    exact div_mul_cancel₀ _ hP.ne'
  have ha : A ^ 2 * (damping ħ k Γ Δ s * v) = -(F * P) := by
    rw [hf, damping]
    change A ^ 2 * (-8 * ħ * k ^ 2 * s * (Δ / Γ) / A ^ 2 * v) = _
    field_simp
  have he : A ^ 2 * (F + damping ħ k Γ Δ s * v) = (A ^ 2 - P) * F := by
    rw [mul_add, ha]
    ring
  apply le_of_mul_le_mul_left _ hA
  calc
    _ = |A ^ 2 * (F + damping ħ k Γ Δ s * v)| := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hA), sq A, mul_assoc]
    _ = |A ^ 2 - P| * |F| := by rw [he, abs_mul]
    _ ≤ 30 * A * u ^ 2 * |F| :=
      mul_le_mul_of_nonneg_right (denominator_error hs _ _ hv) (abs_nonneg _)
    _ = A * (30 * u ^ 2 * |F|) := by ring

/-- A detuning- and intensity-dependent window where linear friction
agrees with the full force to within one per cent of that force. -/
theorem one_percent {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ v : ℝ)
    (hv : 3000 * (k * v / Γ) ^ 2 ≤ 1 + 6 * s + 4 * (Δ / Γ) ^ 2) :
    100 * |force ħ k Γ Δ s v + damping ħ k Γ Δ s * v| ≤ |force ħ k Γ Δ s v| := by
  have h := linear_error hΓ hs ħ k Δ v (by linarith [sq_nonneg (k * v / Γ)])
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 6 * s + 4 * (Δ / Γ) ^ 2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hv (abs_nonneg (force ħ k Γ Δ s v))]

end PhyslibColdAtoms.Doppler
