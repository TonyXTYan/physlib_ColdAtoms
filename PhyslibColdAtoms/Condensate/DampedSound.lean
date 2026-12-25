/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PhyslibColdAtoms.Condensate.Bogoliubov

/-!
# Sound in a condensate with phenomenological damping

## Overview

The Gross-Pitaevskii equation is often damped by hand, `iħ∂ₜψ = (1 - iγ)(H - μ)ψ` with a small number
`γ > 0`; it then runs to the ground state. This file finds what that does to the sound of a uniform
gas. A weak wave `φ` on the uniform state obeys, with `G = g n`,

  `iħ∂ₜφ = (1 - iγ)(-(ħ²/2m)φ'' + G(φ + φ*))`.

With `ε = ħ²k²/2m` and the Bogoliubov energy `E = √(ε(ε + 2G))`, waves `e^{-λt/ħ}` have

  `(λ - γ(ε + G))² = γ²G² - E²`.

* **`E > γG`, all but the longest waves:** the amplitude decays at the rate `γ(ε + G)/ħ`, which tends to
  `γG/ħ` for long waves, and the wave oscillates at `√(E² - γ²G²)/ħ`, below the Bogoliubov frequency.
* **`E < γG`, the longest waves:** they do not oscillate. The density settles fast, and what is left,
  a slow change of the phase, decays at a rate proportional to `k²`: it diffuses.

## Key results

* `isDampedWave_iff` : the equation for a standing wave `(a + ib) cos kx` is a pair of ordinary equations.
* `isRate_iff` : the rates.
* `rate_of_oscillating`, `rate_of_overdamped` : the two cases.
* `slow_rate_le` : the slow rate is at most `(1 + γ²)E²/(γ(ε + G))`.

## What is assumed

The damped equation itself, which is phenomenological, and that the wave is weak.

## References

* S. Choi, S. A. Morgan, K. Burnett, *Phenomenological damping in trapped atomic Bose-Einstein
  condensates*, Phys. Rev. A 57, 4057 (1998).
* L. P. Pitaevskii, *Phenomenological theory of superfluidity near the λ point*, Sov. Phys. JETP 8, 282
  (1959).
-/

namespace PhyslibColdAtoms.DampedSound

open Constants Bogoliubov Real
open Complex (I)

variable {m G γ k : ℝ}

/-- A standing wave with the amplitude `a` of the density part and `b` of the phase part. -/
noncomputable def standing (k : ℝ) (a b : ℝ → ℝ) (t x : ℝ) : ℂ := (a t + b t * I) * cos (k * x)

/-- The linear equation of a damped condensate, `iħ∂ₜφ = (1 - iγ)(-(ħ²/2m)φ'' + G(φ + φ*))`. -/
def IsDampedWave (m G γ : ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x, I * ℏ * deriv (fun t => φ t x) t = (1 - γ * I) *
    (-((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv (φ t)) x + G * (φ t x + star (φ t x)))

theorem deriv_deriv_standing (k : ℝ) (a b : ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (standing k a b t)) x = -(k ^ 2 : ℝ) * standing k a b t x := by
  have h1 : ∀ x, HasDerivAt (standing k a b t) ((a t + b t * I) * (-(k * sin (k * x)) : ℝ)) x :=
    fun x => by
      have := (((hasDerivAt_id x).const_mul k).cos).ofReal_comp.const_mul ((a t : ℂ) + b t * I)
      refine this.congr_deriv ?_
      simp only [id]
      push_cast
      ring
  have h2 : HasDerivAt (fun x => ((a t : ℂ) + b t * I) * (-(k * sin (k * x)) : ℝ))
      ((a t + b t * I) * (-(k * (k * cos (k * x))) : ℝ)) x := by
    have := (((((hasDerivAt_id x).const_mul k).sin).const_mul k).neg).ofReal_comp.const_mul
      ((a t : ℂ) + b t * I)
    refine this.congr_deriv ?_
    simp only [id]
    push_cast
    ring
  rw [funext fun x => (h1 x).deriv, h2.deriv, standing]
  push_cast
  ring

/-- **The equation of the wave is a pair of ordinary equations** for its density and phase parts. -/
theorem isDampedWave_iff {a b a' b' : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t)
    (hb : ∀ t, HasDerivAt b (b' t) t) :
    IsDampedWave m G γ (standing k a b) ↔ ∀ t,
      ℏ * a' t = kinetic m k * b t - γ * (kinetic m k + 2 * G) * a t ∧
        ℏ * b' t = -((kinetic m k + 2 * G) * a t) - γ * kinetic m k * b t := by
  have h1 : ∀ t x, deriv (fun t => standing k a b t x) t = (a' t + b' t * I) * cos (k * x) :=
    fun t x => by
      have := (((ha t).ofReal_comp).add (((hb t).ofReal_comp).mul_const I)).mul_const
        ((cos (k * x) : ℝ) : ℂ)
      exact this.deriv
  have e : (ℏ : ℝ) ^ 2 / (2 * m) * k ^ 2 = kinetic m k := by rw [kinetic]; ring
  have key : ∀ t x, (I * ℏ * deriv (fun t => standing k a b t x) t = (1 - γ * I) *
      (-((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv (standing k a b t)) x +
        G * (standing k a b t x + star (standing k a b t x)))) ↔
      -(ℏ * b' t) * cos (k * x) = ((kinetic m k + 2 * G) * a t + γ * kinetic m k * b t) * cos (k * x) ∧
        ℏ * a' t * cos (k * x) =
          (kinetic m k * b t - γ * (kinetic m k + 2 * G) * a t) * cos (k * x) := fun t x => by
    rw [h1, deriv_deriv_standing, ← e, Complex.ext_iff]
    simp only [standing, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, Complex.conj_im]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  constructor
  · intro h t
    have := (key t 0).1 (h t 0)
    simp only [mul_zero, cos_zero, mul_one] at this
    constructor <;> linarith [this.1, this.2]
  · intro h t x
    refine (key t x).2 ⟨?_, ?_⟩
    · rw [show -(ℏ * b' t) = (kinetic m k + 2 * G) * a t + γ * kinetic m k * b t by
        rw [(h t).2]; ring]
    · rw [(h t).1]

/-- `λ/ħ` is a rate of decay: some amplitudes `A`, `B`, not both zero, solve the pair of equations as
`A e^{-λt/ħ}`, `B e^{-λt/ħ}`. -/
def IsRate (m G γ k : ℝ) (l : ℂ) : Prop :=
  ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ -l * A = kinetic m k * B - γ * (kinetic m k + 2 * G) * A ∧
    -l * B = -((kinetic m k + 2 * G) * A) - γ * kinetic m k * B

/-- **The rates of a damped wave.** -/
theorem isRate_iff (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) {l : ℂ} : IsRate m G γ k l ↔
    (l - (γ * (kinetic m k + G) : ℝ)) ^ 2 = ((γ * G) ^ 2 - energy m G k ^ 2 : ℝ) := by
  have hε := kinetic_pos hm hk
  have hε' : (kinetic m k : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [energy_sq hm hG, IsRate]
  generalize kinetic m k = ε at *
  constructor
  · rintro ⟨A, B, h0, h1, h2⟩
    have hA : A ≠ 0 := by
      rintro rfl
      simp only [mul_zero, sub_zero, zero_eq_mul, hε', false_or] at h1
      simp [h1] at h0
    have h3 : ((l - (γ * (ε + G) : ℝ)) ^ 2 - ((γ * G) ^ 2 - ε * (ε + 2 * G) : ℝ)) * A = 0 := by
      have h4 : (ε : ℂ) * B = (γ * (ε + 2 * G) - l) * A := by linear_combination -h1
      have h5 : (ε : ℂ) * (γ * ε - l) * B = -(ε * (ε + 2 * G)) * A := by linear_combination ε * h2
      push_cast
      linear_combination h5 - (γ * ε - l) * h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hA)
  · intro h
    refine ⟨ε, γ * (ε + 2 * G) - l, Or.inl hε', by ring, ?_⟩
    push_cast at h
    linear_combination h

/-- **Waves that oscillate** (`γG < E`): every rate has the real part `γ(ε + G)`, and the frequency is
`√(E² - γ²G²)/ħ`. -/
theorem rate_of_oscillating (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) (h : (γ * G) ^ 2 < energy m G k ^ 2)
    {l : ℂ} (hl : IsRate m G γ k l) :
    l.re = γ * (kinetic m k + G) ∧ |l.im| = √(energy m G k ^ 2 - (γ * G) ^ 2) := by
  have h1 := (isRate_iff hm hG hk).1 hl
  rw [Complex.ext_iff] at h1
  simp only [sq (l - _), Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 : l.im ≠ 0 := by
    intro h0
    rw [h0] at h2
    nlinarith [sq_nonneg (l.re - γ * (kinetic m k + G))]
  have h5 : l.re - γ * (kinetic m k + G) = 0 := by
    have : (l.re - γ * (kinetic m k + G)) * l.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h4
  refine ⟨by linarith, ?_⟩
  rw [h5] at h2
  rw [← sqrt_sq_eq_abs]
  congr 1
  linarith

/-- **The longest waves do not oscillate** (`E < γG`): they have two real rates. -/
theorem rate_of_overdamped (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0)
    (h : energy m G k ^ 2 ≤ (γ * G) ^ 2) {l : ℂ} : IsRate m G γ k l ↔
      l = (γ * (kinetic m k + G) + √((γ * G) ^ 2 - energy m G k ^ 2) : ℝ) ∨
        l = (γ * (kinetic m k + G) - √((γ * G) ^ 2 - energy m G k ^ 2) : ℝ) := by
  rw [isRate_iff hm hG hk]
  have h1 : (((γ * G) ^ 2 - energy m G k ^ 2 : ℝ) : ℂ) =
      ((√((γ * G) ^ 2 - energy m G k ^ 2) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_sqrt (sub_nonneg.2 h)]
  rw [h1, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h2 | h2)
    · left; push_cast at h2 ⊢; linear_combination h2
    · right; push_cast at h2 ⊢; linear_combination h2
  · rintro (h2 | h2)
    · left; push_cast at h2 ⊢; linear_combination h2
    · right; push_cast at h2 ⊢; linear_combination h2

/-- **The slow rate of a long wave** lies between zero and `(1 + γ²)E²/(γ(ε + G))`, which vanishes like
`k²`. -/
theorem slow_rate_le (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) (hγ : 0 < γ)
    (h : energy m G k ^ 2 ≤ (γ * G) ^ 2) :
    0 < γ * (kinetic m k + G) - √((γ * G) ^ 2 - energy m G k ^ 2) ∧
      γ * (kinetic m k + G) - √((γ * G) ^ 2 - energy m G k ^ 2) ≤
        (1 + γ ^ 2) * energy m G k ^ 2 / (γ * (kinetic m k + G)) := by
  have hε := kinetic_pos hm hk
  have hE := energy_sq hm hG k
  set ε := kinetic m k
  set r := √((γ * G) ^ 2 - energy m G k ^ 2) with hr
  have r0 : 0 ≤ r := sqrt_nonneg _
  have r1 : r ^ 2 = (γ * G) ^ 2 - energy m G k ^ 2 := sq_sqrt (sub_nonneg.2 h)
  have p : 0 < γ * (ε + G) := by positivity
  have e : (γ * (ε + G) - r) * (γ * (ε + G) + r) = (1 + γ ^ 2) * energy m G k ^ 2 := by
    rw [hE] at r1 ⊢
    linear_combination -r1
  have e0 : 0 < (1 + γ ^ 2) * energy m G k ^ 2 := by rw [hE]; positivity
  have h1 : 0 < γ * (ε + G) - r := by
    by_contra h2
    push Not at h2
    nlinarith
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ p, ← e]
  exact mul_le_mul_of_nonneg_left (by linarith) h1.le

end PhyslibColdAtoms.DampedSound
