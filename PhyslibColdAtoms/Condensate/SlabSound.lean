/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.Bogoliubov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sound in a flat condensate

## Overview

For an axial wave `χ` in a slab of thickness `H`, put `ρ = |χ|²` and normalise its
integral to one. Projecting a contact interaction of strength `g` onto this single
mode gives the planar coupling `g₂ = g ∫ ρ²`. At fixed number of atoms per area
`n`, the energy entering the Bogoliubov dispersion is `g₂ n`.

## Key results

* `coupling_uniform` gives `g/H` for a uniform periodic slab.
* `coupling_sine` gives `3g/(2H)` for a frozen hard-wall sine profile.
* `scale_uniform` shows that scaling thickness and interaction together preserves
  both the speed of sound and the whole planar spectrum.

## What is assumed

The calculation starts from the single-mode projection and the planar Bogoliubov
dispersion. It compares fixed slabs. It does not model moving walls or prove that
an interacting cloud retains the non-interacting hard-wall profile.
-/

namespace PhyslibColdAtoms.SlabSound

open Real Bogoliubov

/-- Planar coupling in the single-mode approximation, with axial probability density `ρ`. -/
noncomputable def coupling (H g : ℝ) (ρ : ℝ → ℝ) : ℝ := g * ∫ z in (0 : ℝ)..H, ρ z ^ 2

/-- Density of the lowest hard-wall mode on `[0,H]`. -/
noncomputable def sineDensity (H z : ℝ) : ℝ := (2 / H) * sin (π / H * z) ^ 2

variable {H : ℝ}

theorem integral_uniform (hH : 0 < H) : (∫ _ in (0 : ℝ)..H, 1 / H) = 1 := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- A uniform axial mode dilutes the interaction in inverse proportion to the thickness. -/
theorem coupling_uniform (hH : 0 < H) (g : ℝ) :
    coupling H g (fun _ => 1 / H) = g / H := by
  rw [coupling, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

private theorem sin_rescale (hH : 0 < H) (n : ℕ) :
    (∫ z in (0 : ℝ)..H, sin (π / H * z) ^ n) =
      (π / H)⁻¹ * ∫ z in (0 : ℝ)..π, sin z ^ n := by
  have h : π / H ≠ 0 := (div_pos pi_pos hH).ne'
  simpa only [mul_zero, div_mul_cancel₀ _ hH.ne', smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := H) (fun z => sin z ^ n) h

/-- The frozen sine has the same integrated density as the uniform slab. -/
theorem integral_sineDensity (hH : 0 < H) :
    (∫ z in (0 : ℝ)..H, sineDensity H z) = 1 := by
  unfold sineDensity
  rw [intervalIntegral.integral_const_mul, sin_rescale hH 2, integral_sin_sq, sin_zero,
    sin_pi, zero_mul, zero_mul, sub_zero, zero_add, sub_zero]
  have hp := pi_pos
  field_simp

/-- Concentrating the same atoms near the centre increases the projected coupling
by a factor of three halves. -/
theorem coupling_sine (hH : 0 < H) (g : ℝ) :
    coupling H g (sineDensity H) = 3 * g / (2 * H) := by
  have h4 : (∫ z in (0 : ℝ)..π, sin z ^ 4) = 3 * π / 8 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, integral_sin_pow 2, integral_sin_sq]
    norm_num [sin_pi] <;> ring
  unfold coupling sineDensity
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [intervalIntegral.integral_const_mul, sin_rescale hH 4, h4]
  have hp := pi_pos
  field_simp <;> ring

/-- At fixed areal density `n`, scaling `H` and `g` together keeps the projected
interaction energy, the sound speed and the excitation energy at every wave number. -/
theorem scale_uniform (hH : 0 < H) {s : ℝ} (hs : 0 < s) (g n m : ℝ) :
    let G := coupling H g (fun _ => 1 / H) * n
    let G' := coupling (s * H) (s * g) (fun _ => 1 / (s * H)) * n
    G' = G ∧ soundSpeed m G' = soundSpeed m G ∧ ∀ k, energy m G' k = energy m G k := by
  have e : (s * g) / (s * H) = g / H := by field_simp
  dsimp only
  rw [coupling_uniform (mul_pos hs hH), coupling_uniform hH, e]
  exact ⟨rfl, rfl, fun _ => rfl⟩

end PhyslibColdAtoms.SlabSound
