/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Directions
import PhyslibColdAtoms.Scattering.LowEnergy

/-!
# Identical and different atoms

## Overview

Exchange of two atoms of the same mass turns the relative position `x` into `-x` and leaves the
centre of mass alone. So the relative wave of two identical bosons is even and that of two identical
fermions (in the same spin state) is odd. For different atoms there is no such rule.

An atom found in the direction `n` can then have come from a scattering by `n` or by `-n`, and the
amplitudes add: `f(n) ± f(-n)`. Each pair is counted once, so the total cross-section is half of the
integral over all directions.

## Key results

* `exchange_iff` : exchange symmetry of the pair is the parity of the relative wave.
* `eq_zero_of_radial_of_odd`, `integral_odd_wave` : **an odd wave has no s-wave part**.
* `symmetrised_wave` : where `f(n) ± f(-n)` comes from.
* `identicalCrossSection_const`, `ShortRange.identical_sWave` : **s-wave scattering has
  `σ = 4π|f|²` for different atoms, `8π|f|²` for identical bosons and `0` for identical
  fermions**, at every energy.
* `identicalCrossSection_add` : for any amplitude the two add up to twice that of different atoms.
* `exchanged_right_angle` : at a right angle to the beam bosons have twice the amplitude and
  fermions none.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Metric

/-! ## A. Exchange and parity -/

/-- **Exchange is parity of the relative wave**: for equal masses the wave `χ(X)ψ(x₁ - x₂)` is
multiplied by `s` under exchange of the atoms exactly when `ψ(-x) = sψ(x)`. Bosons have `s = 1`,
fermions `s = -1`. -/
theorem exchange_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {χ ψ : E → ℂ}
    (hχ : ∀ X, χ X ≠ 0) (m : ℝ) (s : ℂ) :
    (∀ x₁ x₂, χ (centre m m x₂ x₁) * ψ (x₂ - x₁) = s * (χ (centre m m x₁ x₂) * ψ (x₁ - x₂))) ↔
      ∀ x, ψ (-x) = s * ψ x := by
  constructor
  · intro h x
    have := h x 0
    rw [centre_swap, zero_sub, sub_zero] at this
    refine mul_left_cancel₀ (hχ (centre m m x 0)) ?_
    linear_combination this
  · intro h x₁ x₂
    rw [centre_swap, ← neg_sub x₁ x₂, h]
    ring

/-- **No s-wave for identical fermions**: an odd wave that depends only on the distance is zero. -/
theorem eq_zero_of_radial_of_odd {E : Type*} [NormedAddCommGroup E] {u : ℝ → ℂ} {ψ : E → ℂ}
    (hu : ∀ x, ψ x = u ‖x‖) (hψ : ∀ x, ψ (-x) = -ψ x) (x : E) : ψ x = 0 := by
  have h := hψ x
  rw [hu, hu x, norm_neg] at h
  rw [hu]
  exact self_eq_neg.1 h

/-- An odd wave has no s-wave part: its mean over all directions is zero at every distance. -/
theorem integral_odd_wave {ψ : Space3 → ℂ} (hψ : ∀ x, ψ (-x) = -ψ x) (r : ℝ) :
    ∫ n : Direction, ψ (r • (n : Space3)) ∂solidAngle = 0 :=
  integral_of_odd fun n => by rw [← hψ]; simp

/-! ## B. Amplitude and cross-section of identical atoms -/

/-- The amplitude `f(n) + s f(-n)` of two identical atoms: `s = 1` for bosons, `s = -1` for fermions
in the same spin state. -/
noncomputable def exchanged (s : ℝ) (f : Direction → ℂ) (n : Direction) : ℂ := f n + s * f (-n)

/-- Where it comes from: if `ψ(rn) = e^{ik·x} + f(n)e^{ikr}/r`, then `ψ(x) + sψ(-x)` is the incoming
wave with the same symmetry plus the scattered wave with the amplitude `f(n) + s f(-n)`. -/
theorem symmetrised_wave (s : ℝ) (f : Direction → ℂ) (k : Space3) (r κ : ℝ) (n : Direction)
    {ψ : ℝ → Direction → ℂ} (hψ : ∀ n : Direction, ψ r n =
      Complex.exp (Complex.I * (inner ℝ k (r • (n : Space3)) : ℝ)) +
        f n * Complex.exp (Complex.I * (κ * r : ℝ)) / r) :
    ψ r n + s * ψ r (-n) =
      (Complex.exp (Complex.I * (inner ℝ k (r • (n : Space3)) : ℝ)) +
        s * Complex.exp (-(Complex.I * (inner ℝ k (r • (n : Space3)) : ℝ)))) +
        exchanged s f n * Complex.exp (Complex.I * (κ * r : ℝ)) / r := by
  rw [hψ, hψ, exchanged]
  have : (inner ℝ k (r • ((-n : Direction) : Space3)) : ℝ) = -inner ℝ k (r • (n : Space3)) := by
    simp
  rw [this]
  push_cast
  rw [mul_neg]
  ring

/-- Total cross-section of two identical atoms, `½∫|f(n) + s f(-n)|² dΩ`: one of the two is found in
the direction `n` and the other in `-n`, so all directions together count each pair twice. -/
noncomputable def identicalCrossSection (s : ℝ) (f : Direction → ℂ) : ℝ :=
  1 / 2 * ∫ n, ‖exchanged s f n‖ ^ 2 ∂solidAngle

/-- **S-wave scattering of identical atoms**: `8π|f|²` for bosons, twice the value of different
atoms, and nothing for fermions. -/
theorem identicalCrossSection_const (c : ℂ) :
    identicalCrossSection 1 (fun _ => c) = 2 * totalCrossSection (fun _ => c) ∧
      identicalCrossSection (-1) (fun _ => c) = 0 := by
  constructor
  · rw [totalCrossSection_const, identicalCrossSection]
    simp only [exchanged, Complex.ofReal_one, one_mul, ← two_mul, norm_mul, mul_pow]
    rw [integral_const, solidAngle_univ]
    simp only [Complex.norm_ofNat, smul_eq_mul]
    ring
  · simp [identicalCrossSection, exchanged]

/-- An even amplitude gives no scattering of identical fermions, an odd one none of bosons. -/
theorem identicalCrossSection_parity {s : ℝ} {f : Direction → ℂ} (hf : ∀ n, f (-n) = -s * f n)
    (hs : s ^ 2 = 1) : identicalCrossSection s f = 0 := by
  have h : ∀ n, exchanged s f n = 0 := fun n => by
    have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    rw [exchanged, hf]
    linear_combination (-f n) * hs'
  simp [identicalCrossSection, h]

/-- An amplitude of the right parity counts double: `σ = 2∫|f|² dΩ`. -/
theorem identicalCrossSection_of_parity {s : ℝ} {f : Direction → ℂ} (hf : ∀ n, f (-n) = s * f n)
    (hs : s ^ 2 = 1) : identicalCrossSection s f = 2 * totalCrossSection f := by
  have h : ∀ n, exchanged s f n = 2 * f n := fun n => by
    have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    rw [exchanged, hf]
    linear_combination f n * hs'
  simp only [identicalCrossSection, h, totalCrossSection, norm_mul, mul_pow, Complex.norm_ofNat]
  rw [integral_const_mul]
  ring

/-- **For every amplitude** the cross-sections of bosons and of fermions with that amplitude add up
to twice the one of different atoms: exchange moves scattering from one to the other. -/
theorem identicalCrossSection_add {f : Direction → ℂ} (hf : Continuous f) :
    identicalCrossSection 1 f + identicalCrossSection (-1) f = 2 * totalCrossSection f := by
  have cn : Continuous fun n : Direction => f (-n) := hf.comp continuous_neg
  have i1 : Integrable (fun n => ‖f n‖ ^ 2) solidAngle := integrable_direction (hf.norm.pow 2)
  have i2 : Integrable (fun n => ‖f (-n)‖ ^ 2) solidAngle := integrable_direction (cn.norm.pow 2)
  have h : ∀ n, ‖exchanged 1 f n‖ ^ 2 + ‖exchanged (-1) f n‖ ^ 2 =
      2 * (‖f n‖ ^ 2 + ‖f (-n)‖ ^ 2) := fun n => by
    have := parallelogram_law_with_norm ℝ (f n) (f (-n))
    simp only [exchanged, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
      ← sub_eq_add_neg]
    nlinarith [this]
  have i3 : ∀ s : ℝ, Integrable (fun n => ‖exchanged s f n‖ ^ 2) solidAngle := fun s =>
    integrable_direction ((hf.add (continuous_const.mul cn)).norm.pow 2)
  rw [identicalCrossSection, identicalCrossSection, ← mul_add, ← integral_add (i3 1) (i3 (-1))]
  simp only [h]
  rw [integral_const_mul, integral_add i1 i2, integral_neg_direction fun n => ‖f n‖ ^ 2,
    totalCrossSection]
  ring

/-- **At a right angle to the beam**, for an amplitude that depends only on the angle with the beam
axis `e`, bosons have twice the amplitude of different atoms and fermions never appear. -/
theorem exchanged_right_angle (F : ℝ → ℂ) (e : Space3) {n : Direction}
    (hn : inner ℝ (n : Space3) e = 0) :
    exchanged 1 (fun n => F (inner ℝ (n : Space3) e)) n = 2 * F 0 ∧
      exchanged (-1) (fun n => F (inner ℝ (n : Space3) e)) n = 0 := by
  constructor <;> simp [exchanged, hn, two_mul]

namespace ShortRange

variable (S : ShortRange)

/-- **The s-wave of any short-range potential**, at every energy: `σ` for different atoms, `2σ` for
identical bosons, `0` for identical fermions, with `σ = 4π|f|²`. -/
theorem identical_sWave (k : ℝ) :
    totalCrossSection (fun _ => S.amplitude k) = S.crossSection k ∧
      identicalCrossSection 1 (fun _ => S.amplitude k) = S.crossSectionBosons k ∧
      identicalCrossSection (-1) (fun _ => S.amplitude k) = 0 := by
  have h : totalCrossSection (fun _ => S.amplitude k) = S.crossSection k :=
    totalCrossSection_const _
  refine ⟨h, ?_, (identicalCrossSection_const _).2⟩
  rw [(identicalCrossSection_const _).1, h, crossSectionBosons_eq]

end ShortRange

end PhyslibColdAtoms.Scattering
