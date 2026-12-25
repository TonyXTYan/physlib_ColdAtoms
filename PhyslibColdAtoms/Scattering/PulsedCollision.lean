/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedPair
import PhyslibColdAtoms.Scattering.PairBell

/-!
# Two colliding atoms and Bragg pulses of any shape

## Overview

After the collision the two atoms fly apart. A mirror pulse swaps the momenta `p` and `p'` of the first atom, and `-p` and `-p'` of
the second. After the same time of flight a splitting pulse mixes them. The lasers are on resonance for the mean total momentum
`P₀` and the centres of the selections. Every other pair is detuned by its Doppler shift.

## Key results

* `doppler_eq_energy₁`, `doppler_eq_energy₂` : the detunings from the kinetic energies.
* `doppler₁_eq`, `doppler₂_eq` : **the motion of the centre of mass gives the two atoms opposite detunings of the same size**, for any masses.
* `flightTurn_eq` : **two late splitting pulses turn the phase by the difference of their delays times the shift of the centre of mass.**
* `turn_ge`, `pulses_point_delay` : what this costs one pair.
* `BraggLasers` : the shapes of the four pulses, with any areas. `BraggLasers.square` and `BraggLasers.gaussian` are examples, and
  `BraggLasers.scale` has wrong strengths.
* `BraggLasers.cost` : **what the pulses cost in `S`**, from their areas and the size of the Doppler shift.
* `BraggLasers.cost_le_durations` : **only the errors of the areas and the mean square durations of the pulses count**, for every shape.
* `BraggLasers.exists_cheap` : good enough pulses cost as little as one likes.
* `pulsedCHSH` : `S` for the whole sequence of real pulses.
* `LongTail.pulsed_chsh_ge` : the bound at each time after the collision.
* `LongTail.pulsed_pair_chsh` : **the bound long after the collision**, for any correlation of total and relative momentum.

## Hypotheses

Pulses of any shape and area, two splitting pulses of the same duration, and mirror pulses that are the same forwards and backwards
in time. One pair in each trial, and the same time of flight before and after the mirror pulse. A laser couples each momentum of
an atom to one other momentum. The pair is found only in the two selected pairs of momenta.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ENNReal ComplexConjugate

/-! ## A. The Doppler shifts -/

/-- Two atoms with their masses, and the value of `ħ`. -/
structure TwoMasses where
  ħ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  ħ_pos : 0 < ħ
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂

namespace TwoMasses

variable (M : TwoMasses)

/-- The total mass. -/
noncomputable def total : ℝ := M.m₁ + M.m₂
/-- The first atom's fraction of the mass. -/
noncomputable def μ₁ : ℝ := M.m₁ / M.total
/-- The second atom's fraction of the mass. -/
noncomputable def μ₂ : ℝ := M.m₂ / M.total
/-- `ħ/2m_r` with the reduced mass `m_r = m₁m₂/(m₁ + m₂)`. The relative wave obeys `i∂ψ/∂t = -c∇²ψ` with this `c`. -/
noncomputable def c : ℝ := M.ħ * M.total / (2 * (M.m₁ * M.m₂))

lemma total_pos : 0 < M.total := add_pos M.m₁_pos M.m₂_pos
lemma c_pos : 0 < M.c := by
  have := M.ħ_pos; have := M.total_pos; have := M.m₁_pos; have := M.m₂_pos
  unfold c; positivity
lemma μ_add : M.μ₁ + M.μ₂ = 1 := by
  rw [μ₁, μ₂, ← add_div]; exact div_self M.total_pos.ne'

/-- The detuning of the first atom, `-ħq·y/m₁` for the offset `y = μ₁(P - P₀) + x` of its momentum. The laser takes it from `p + y`
to `p + q + y`. -/
noncomputable def doppler₁ (P₀ q P x : Space3) : ℝ := -(M.ħ / M.m₁ * inner ℝ q (M.μ₁ • (P - P₀) + x))

/-- The detuning of the second atom, which gets the opposite momentum, with the offset `μ₂(P - P₀) - x`. -/
noncomputable def doppler₂ (P₀ q P x : Space3) : ℝ := M.ħ / M.m₂ * inner ℝ q (M.μ₂ • (P - P₀) - x)

/-- The Doppler shift `ħq·(P - P₀)/(m₁ + m₂)` from the motion of the centre of mass. -/
noncomputable def centreShift (P₀ q P : Space3) : ℝ := M.ħ / M.total * inner ℝ q (P - P₀)

/-- The first atom's detuning from its kinetic energies: the step of `ħk²/2m₁` from `k₁` to `k₁ + q` for the atom at hand, against
the one for the centre. -/
theorem doppler_eq_energy₁ (P₀ p p' P x : Space3) :
    (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p' + x)‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p + x)‖ ^ 2) -
      (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p'‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p‖ ^ 2) = -M.doppler₁ P₀ (p' - p) P x := by
  have h := M.m₁_pos.ne'
  have e1 : ∀ a b y : Space3, ‖a + (b + y)‖ ^ 2 = ‖a + y‖ ^ 2 + 2 * inner ℝ b (a + y) + ‖b‖ ^ 2 := fun a b y => by
    rw [show a + (b + y) = (a + y) + b by abel, norm_add_sq_real, real_inner_comm]
  have e2 : ∀ a b : Space3, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ b a + ‖b‖ ^ 2 := fun a b => by
    rw [norm_add_sq_real, real_inner_comm]
  have e3 : M.μ₁ • (P - P₀) + x = (M.μ₁ • P + x) - M.μ₁ • P₀ := by rw [smul_sub]; abel
  rw [doppler₁, e1 (M.μ₁ • P) p' x, e1 (M.μ₁ • P) p x, e2 (M.μ₁ • P₀) p', e2 (M.μ₁ • P₀) p, e3,
    inner_sub_left p' p (M.μ₁ • P + x - M.μ₁ • P₀), inner_sub_right p', inner_sub_right p]
  field_simp
  ring

/-- The same for the second atom, which goes from `-p` to `-p'`. -/
theorem doppler_eq_energy₂ (P₀ p p' P x : Space3) :
    (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p' + x)‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p + x)‖ ^ 2) -
      (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p'‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p‖ ^ 2) = -M.doppler₂ P₀ (p' - p) P x := by
  have h := M.m₂_pos.ne'
  have e1 : ∀ a b y : Space3, ‖a - (b + y)‖ ^ 2 = ‖a - y‖ ^ 2 - 2 * inner ℝ b (a - y) + ‖b‖ ^ 2 := fun a b y => by
    rw [show a - (b + y) = (a - y) - b by abel, norm_sub_sq_real, real_inner_comm]
  have e2 : ∀ a b : Space3, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ b a + ‖b‖ ^ 2 := fun a b => by
    rw [norm_sub_sq_real, real_inner_comm]
  have e3 : M.μ₂ • (P - P₀) - x = (M.μ₂ • P - x) - M.μ₂ • P₀ := by rw [smul_sub]; abel
  rw [doppler₂, e1 (M.μ₂ • P) p' x, e1 (M.μ₂ • P) p x, e2 (M.μ₂ • P₀) p', e2 (M.μ₂ • P₀) p, e3,
    inner_sub_left p' p (M.μ₂ • P - x - M.μ₂ • P₀), inner_sub_right p' (M.μ₂ • P - x), inner_sub_right p (M.μ₂ • P - x)]
  field_simp
  ring

/-- **The motion of the centre of mass detunes the first atom by `-ħq·(P - P₀)/(m₁ + m₂)`**, whatever its mass ... -/
theorem doppler₁_eq (P₀ q P x : Space3) :
    M.doppler₁ P₀ q P x = -M.centreShift P₀ q P - M.ħ / M.m₁ * inner ℝ q x := by
  have h := M.m₁_pos.ne'
  have h' := M.total_pos.ne'
  rw [doppler₁, centreShift, inner_add_right, real_inner_smul_right, μ₁]
  field_simp
  ring

/-- **... and the second by the opposite of that.** -/
theorem doppler₂_eq (P₀ q P x : Space3) :
    M.doppler₂ P₀ q P x = M.centreShift P₀ q P - M.ħ / M.m₂ * inner ℝ q x := by
  have h := M.m₂_pos.ne'
  have h' := M.total_pos.ne'
  rw [doppler₂, centreShift, inner_sub_right, real_inner_smul_right, μ₂]
  field_simp

/-- The phases of the two atoms in free flight are those of the total and of the relative momentum. -/
lemma energyPhase_mul (t : ℝ) (P K : Space3) :
    energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + K‖ * energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - K‖ =
      energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * energyPhase M.c t ‖K‖ := by
  have h1 := M.m₁_pos.ne'
  have h2 := M.m₂_pos.ne'
  have h3 := M.total_pos.ne'
  simp only [energyPhase]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e : M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + K‖ ^ 2 * t + M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - K‖ ^ 2 * t =
      M.ħ / (2 * M.total) * ‖P‖ ^ 2 * t + M.c * ‖K‖ ^ 2 * t := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, μ₁, μ₂, c]
    have h4 : M.m₂ = M.total - M.m₁ := by rw [total]; ring
    field_simp
    rw [h4]
    ring
  have e' : ((M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + K‖ ^ 2 * t : ℝ) : ℂ) + ((M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - K‖ ^ 2 * t : ℝ) : ℂ) =
      ((M.ħ / (2 * M.total) * ‖P‖ ^ 2 * t : ℝ) : ℂ) + ((M.c * ‖K‖ ^ 2 * t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, e]
  linear_combination (-Complex.I) * e'

/-- The phase between the two paths that all pairs get when the splitting pulses come `T₁` and `T₂` too late. -/
noncomputable def flightPhase (T₁ T₂ : ℝ) (P₀ p p' : Space3) : ℝ :=
  T₁ * (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p'‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p‖ ^ 2) +
    T₂ * (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p'‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p‖ ^ 2)

/-- The rest of this phase, which depends on the pair through its two Doppler shifts. -/
noncomputable def flightTurn (T₁ T₂ : ℝ) (P₀ q P x : Space3) : ℝ := -(T₁ * M.doppler₁ P₀ q P x + T₂ * M.doppler₂ P₀ q P x)

/-- **Only the difference of the two delays meets the motion of the centre of mass.** A common delay leaves the offset `x` alone. -/
theorem flightTurn_eq (T₁ T₂ : ℝ) (P₀ q P x : Space3) : M.flightTurn T₁ T₂ P₀ q P x =
    (T₁ - T₂) * M.centreShift P₀ q P + (T₁ * (M.ħ / M.m₁) + T₂ * (M.ħ / M.m₂)) * inner ℝ q x := by
  rw [flightTurn, doppler₁_eq, doppler₂_eq]; ring

end TwoMasses

/-- A flight that takes `T` longer. -/
lemma energyPhase_add (c t T k : ℝ) : energyPhase c (t + T) k = energyPhase c t k * ph (-(T * (c * k ^ 2))) := by
  rw [energyPhase, energyPhase, ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma conj_ph (θ : ℝ) : conj (ph θ) = ph (-θ) := by
  rw [ph, ph, ← Complex.exp_conj]
  congr 1
  simp

/-- **The phase from two delays of the splitting pulses.** -/
theorem energyPhase_delay (M : TwoMasses) (t T₁ T₂ : ℝ) (P₀ p p' P x : Space3) :
    conj (energyPhase (M.ħ / (2 * M.m₁)) (t + T₁) ‖M.μ₁ • P + (p' + x)‖) * energyPhase (M.ħ / (2 * M.m₁)) (t + T₁) ‖M.μ₁ • P + (p + x)‖ *
        (conj (energyPhase (M.ħ / (2 * M.m₂)) (t + T₂) ‖M.μ₂ • P - (p' + x)‖) *
          energyPhase (M.ħ / (2 * M.m₂)) (t + T₂) ‖M.μ₂ • P - (p + x)‖) =
      ph (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) *
        (conj (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) * energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖ *
          (conj (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) * energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖)) := by
  have h1 := M.doppler_eq_energy₁ P₀ p p' P x
  have h2 := M.doppler_eq_energy₂ P₀ p p' P x
  have e : M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x =
      T₁ * (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p' + x)‖ ^ 2) + -(T₁ * (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p + x)‖ ^ 2)) +
        (T₂ * (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p' + x)‖ ^ 2) + -(T₂ * (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p + x)‖ ^ 2))) := by
    rw [TwoMasses.flightPhase, TwoMasses.flightTurn]
    linear_combination (-T₁) * h1 - T₂ * h2
  simp only [energyPhase_add, map_mul, conj_ph, neg_neg]
  rw [e, ph_add, ph_add, ph_add]
  ring

/-- **What a turn of the phase costs**: the second order of the angle, for a small part `σ` of the contrast that is missing already. -/
theorem turn_ge {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {z : ℂ} {N : ℝ} (hz : 2 * ‖z‖ ≤ N) :
    (1 + σ) * (2 * z.re) - σ * N - (1 + 1 / σ) * (θ ^ 2 / 2) * N ≤ 2 * (ph θ * z).re := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - Real.cos θ := ⟨_, rfl⟩
  have hs : Real.sin θ ^ 2 = 2 * c - c ^ 2 := by have := Real.sin_sq_add_cos_sq θ; rw [hc]; linear_combination this
  have c0 : 0 ≤ c := by rw [hc]; linarith [Real.cos_le_one θ]
  have c1 : c ≤ θ ^ 2 / 2 := by rw [hc]; linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have N0 : 0 ≤ N := (by positivity : 0 ≤ 2 * ‖z‖).trans hz
  have hre : (ph θ * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
    rw [Complex.mul_re, ph_re, ph, Complex.exp_ofReal_mul_I_im]
  have hn : z.re ^ 2 + z.im ^ 2 ≤ (N / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ N / 2 by linarith) 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have key : |(σ + c) * z.re + Real.sin θ * z.im| ≤ (σ + (1 + 1 / σ) * c) * (N / 2) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have a1 : ((σ + c) * z.re + Real.sin θ * z.im) ^ 2 ≤ ((σ + c) ^ 2 + Real.sin θ ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
      linarith [sq_nonneg ((σ + c) * z.im - Real.sin θ * z.re)]
    have a2 : (σ + c) ^ 2 + Real.sin θ ^ 2 ≤ (σ + (1 + 1 / σ) * c) ^ 2 := by
      have e : (σ + (1 + 1 / σ) * c) ^ 2 = σ ^ 2 + 2 * (σ + 1) * c + ((1 + 1 / σ) * c) ^ 2 := by field_simp; ring
      rw [e, hs]
      linarith [sq_nonneg ((1 + 1 / σ) * c)]
    rw [mul_pow]
    exact a1.trans (mul_le_mul a2 hn (by positivity) (sq_nonneg _))
  have h3 := (abs_le.1 key).2
  have h4 : (1 + 1 / σ) * c * N ≤ (1 + 1 / σ) * (θ ^ 2 / 2) * N := by gcongr
  have h5 : Real.cos θ = 1 - c := by rw [hc]; ring
  rw [hre, h5]
  linarith

/-! ## B. The sequence of pulses -/

/-- **The four pulses**, with their shapes, and the laser phases of the two mirror pulses. The areas may have any value, and the two splitting pulses
may differ. A mirror pulse is the same forwards and backwards in time. -/
structure BraggLasers where
  split₁ : PulseShape
  split₂ : PulseShape
  mirror₁ : PulseShape
  mirror₂ : PulseShape
  phase₁ : ℝ
  phase₂ : ℝ
  split_duration : split₁.duration = split₂.duration
  mirror₁_symm : mirror₁.IsSymmetric
  mirror₂_symm : mirror₂.IsSymmetric

namespace BraggLasers

/-- Four square pulses with the Rabi frequencies `Ω` (both splitting pulses), `Ω₁` and `Ω₂`, and the exact areas `π/2` and `π`. -/
noncomputable def square {Ω Ω₁ Ω₂ : ℝ} (h : 0 < Ω) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (χ₁ χ₂ : ℝ) : BraggLasers where
  split₁ := PulseShape.square h.le (T := Real.pi / (2 * Ω)) (by positivity)
  split₂ := PulseShape.square h.le (T := Real.pi / (2 * Ω)) (by positivity)
  mirror₁ := PulseShape.square h₁.le (T := Real.pi / Ω₁) (by positivity)
  mirror₂ := PulseShape.square h₂.le (T := Real.pi / Ω₂) (by positivity)
  phase₁ := χ₁
  phase₂ := χ₂
  split_duration := rfl
  mirror₁_symm := fun _ _ => rfl
  mirror₂_symm := fun _ _ => rfl

/-- **Four Gaussian pulses** of the widths `w` (both splitting pulses), `w₁` and `w₂`, each cut off after the time `T`, `T₁` or `T₂`, with the
exact areas `π/2` and `π`. -/
noncomputable def gaussian (w w₁ w₂ : ℝ) {T T₁ T₂ : ℝ} (h : 0 < T) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (χ₁ χ₂ : ℝ) : BraggLasers where
  split₁ := PulseShape.gaussian w (A := Real.pi / 2) (by positivity) h
  split₂ := PulseShape.gaussian w (A := Real.pi / 2) (by positivity) h
  mirror₁ := PulseShape.gaussian w₁ Real.pi_pos.le h₁
  mirror₂ := PulseShape.gaussian w₂ Real.pi_pos.le h₂
  phase₁ := χ₁
  phase₂ := χ₂
  split_duration := rfl
  mirror₁_symm := PulseShape.isSymmetric_gaussian _ _ _
  mirror₂_symm := PulseShape.isSymmetric_gaussian _ _ _

/-- The mean square durations of Gaussian pulses are at most the squares of their widths. -/
lemma gaussian_durations {w w₁ w₂ : ℝ} (hw : 0 < w) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {T T₁ T₂ : ℝ} (h : 0 < T) (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (χ₁ χ₂ : ℝ) : (gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).split₁.meanSquare ≤ w ^ 2 ∧ (gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).split₂.meanSquare ≤ w ^ 2 ∧
      (gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).mirror₁.meanSquare ≤ w₁ ^ 2 ∧ (gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).mirror₂.meanSquare ≤ w₂ ^ 2 :=
  ⟨PulseShape.meanSquare_gaussian_le w (by positivity) h hw (by positivity), PulseShape.meanSquare_gaussian_le w (by positivity) h hw (by positivity),
    PulseShape.meanSquare_gaussian_le w₁ Real.pi_pos.le h₁ hw₁ Real.pi_pos, PulseShape.meanSquare_gaussian_le w₂ Real.pi_pos.le h₂ hw₂ Real.pi_pos⟩

/-- **The same lasers with the wrong strengths**: each pulse has its strength multiplied by its own factor, as when the power is off or the two kinds
of atoms couple to the light differently. -/
def scale (B : BraggLasers) {r₁ r₂ r₁' r₂' : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₁' : 0 ≤ r₁') (h₂' : 0 ≤ r₂') : BraggLasers where
  split₁ := B.split₁.scale h₁
  split₂ := B.split₂.scale h₂
  mirror₁ := B.mirror₁.scale h₁'
  mirror₂ := B.mirror₂.scale h₂'
  phase₁ := B.phase₁
  phase₂ := B.phase₂
  split_duration := B.split_duration
  mirror₁_symm := B.mirror₁.isSymmetric_scale h₁' B.mirror₁_symm
  mirror₂_symm := B.mirror₂.isSymmetric_scale h₂' B.mirror₂_symm

variable (B : BraggLasers)

/-- **What the four pulses cost in `S`** for the size `D` of the Doppler shift: `18` times the squares of the amplitudes that the mirror pulses miss,
and `22` times the squares of the biases of the splitting pulses. A wrong area and the Doppler shift add up in each of them. -/
noncomputable def cost (D : ℝ) : ℝ := 18 * (mirrorMiss B.mirror₁ D ^ 2 + mirrorMiss B.mirror₂ D ^ 2) +
  22 * (splitBias B.split₁ D ^ 2 + splitBias B.split₂ D ^ 2)

lemma cost_nonneg (D : ℝ) : 0 ≤ B.cost D := by unfold cost; positivity

/-- How much the two splitting pulses differ. -/
noncomputable def mismatch : ℝ := B.split₁.mismatch B.split₂

lemma mismatch_nonneg : 0 ≤ B.mismatch := PulseShape.mismatch_nonneg _ _

/-- **Exact areas**: only the Doppler shift costs something, the second order at the mirror pulses and the fourth at the splitting pulses. -/
lemma cost_of_exact (h₁ : B.split₁.area = Real.pi / 2) (h₂ : B.split₂.area = Real.pi / 2) (h₁' : B.mirror₁.area = Real.pi)
    (h₂' : B.mirror₂.area = Real.pi) (D : ℝ) : B.cost D = 18 * D ^ 2 * (B.mirror₁.missTime ^ 2 + B.mirror₂.missTime ^ 2) +
      22 * D ^ 4 * (B.split₁.tipArea ^ 2 + B.split₂.tipArea ^ 2) := by
  simp only [cost, mirrorMiss, splitBias, h₁, h₂, h₁', h₂', Real.cos_pi_div_two, abs_zero, zero_add, mul_pow, sq_abs]
  ring

/-- The cost of four square pulses with the exact areas. -/
lemma cost_square {Ω Ω₁ Ω₂ : ℝ} (h : 0 < Ω) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (χ₁ χ₂ D : ℝ) : (square h h₁ h₂ χ₁ χ₂).cost D =
    18 * D ^ 2 * (1 / Ω₁ ^ 2 + 1 / Ω₂ ^ 2) + 44 * (1 - Real.pi / 4) ^ 2 * (D / Ω) ^ 4 := by
  have a : (square h h₁ h₂ χ₁ χ₂).split₁.area = Real.pi / 2 := (PulseShape.area_square h _).trans (by field_simp)
  have b₁ : (square h h₁ h₂ χ₁ χ₂).mirror₁.area = Real.pi := (PulseShape.area_square h₁ _).trans (by field_simp)
  have b₂ : (square h h₁ h₂ χ₁ χ₂).mirror₂.area = Real.pi := (PulseShape.area_square h₂ _).trans (by field_simp)
  have j : (square h h₁ h₂ χ₁ χ₂).split₁.tipArea = (1 - Real.pi / 4) / Ω ^ 2 := PulseShape.tipArea_square h _ (by field_simp)
  have t₁ : (square h h₁ h₂ χ₁ χ₂).mirror₁.missTime = 1 / Ω₁ := PulseShape.missTime_square h₁ _ (by field_simp)
  have t₂ : (square h h₁ h₂ χ₁ χ₂).mirror₂.missTime = 1 / Ω₂ := PulseShape.missTime_square h₂ _ (by field_simp)
  rw [cost_of_exact _ a a b₁ b₂, show (square h h₁ h₂ χ₁ χ₂).split₂ = (square h h₁ h₂ χ₁ χ₂).split₁ from rfl, j, t₁, t₂]
  field_simp; ring

/-- A mirror pulse with an area close to `π`: the missed amplitude from the error of the area and the rms duration. -/
lemma mirrorMiss_le_duration {S : PulseShape} (h : |S.area - Real.pi| ≤ 3 / 10) (D : ℝ) :
    mirrorMiss S D ≤ |S.area - Real.pi| / 2 + 5 / 4 * |D| * Real.sqrt S.meanSquare := by
  have h1 := abs_le.1 h
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have v := S.meanSquare_nonneg
  have k := S.missTime_sq_le (by linarith) (by linarith)
  have c : S.area * (S.area + Real.sin S.area) / 8 ≤ (5 / 4) ^ 2 := by
    have h2 : S.area + Real.sin S.area ≤ 3.45 := by
      rcases le_total S.area Real.pi with h3 | h3
      · have := Real.sin_le (x := Real.pi - S.area) (by linarith)
        rw [Real.sin_pi_sub] at this; linarith
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := S.area - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
    have h3 : S.area ≤ 3.45 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ S.area)
    linarith
  have t : S.missTime ≤ 5 / 4 * Real.sqrt S.meanSquare := by
    refine (sq_le_sq₀ S.missTime_nonneg (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt v]
    exact k.trans (mul_le_mul_of_nonneg_right c v)
  have := mul_le_mul_of_nonneg_left t (abs_nonneg D)
  rw [mirrorMiss]
  linarith [S.abs_cos_area_le.1]

/-- A splitting pulse with an area close to `π/2`: the bias from the error of the area and the mean square duration. -/
lemma splitBias_le_duration {S : PulseShape} (h : |S.area - Real.pi / 2| ≤ 3 / 20) (D : ℝ) :
    splitBias S D ≤ |S.area - Real.pi / 2| + 3 / 2 * D ^ 2 * S.meanSquare := by
  have h1 := abs_le.1 h
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have k := S.tipArea_le (by linarith)
  have c : S.area ^ 2 / 2 ≤ 3 / 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right c S.meanSquare_nonneg)) (sq_nonneg D)
  rw [splitBias]
  linarith [S.abs_cos_area_le.2]

/-- **The cost of the pulses from the errors of their areas and their mean square durations alone**, for every shape, if each area is right within
a tenth. -/
theorem cost_le_durations (h₁ : |B.split₁.area - Real.pi / 2| ≤ 3 / 20) (h₂ : |B.split₂.area - Real.pi / 2| ≤ 3 / 20)
    (h₁' : |B.mirror₁.area - Real.pi| ≤ 3 / 10) (h₂' : |B.mirror₂.area - Real.pi| ≤ 3 / 10) (D : ℝ) : B.cost D ≤
      18 * ((|B.mirror₁.area - Real.pi| / 2 + 5 / 4 * |D| * Real.sqrt B.mirror₁.meanSquare) ^ 2 +
        (|B.mirror₂.area - Real.pi| / 2 + 5 / 4 * |D| * Real.sqrt B.mirror₂.meanSquare) ^ 2) +
      22 * ((|B.split₁.area - Real.pi / 2| + 3 / 2 * D ^ 2 * B.split₁.meanSquare) ^ 2 +
        (|B.split₂.area - Real.pi / 2| + 3 / 2 * D ^ 2 * B.split₂.meanSquare) ^ 2) := by
  have a₁ := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (mirrorMiss_le_duration h₁' D) 2
  have a₂ := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (mirrorMiss_le_duration h₂' D) 2
  have b₁ := pow_le_pow_left₀ (splitBias_nonneg _ _) (splitBias_le_duration h₁ D) 2
  have b₂ := pow_le_pow_left₀ (splitBias_nonneg _ _) (splitBias_le_duration h₂ D) 2
  rw [cost]
  linarith

/-- **Good enough pulses**: the mean square durations, the errors of the four areas and the mismatch of the two splitting pulses are all below `ε`. -/
structure Within (ε : ℝ) : Prop where
  split₁_short : B.split₁.meanSquare < ε
  split₂_short : B.split₂.meanSquare < ε
  mirror₁_short : B.mirror₁.meanSquare < ε
  mirror₂_short : B.mirror₂.meanSquare < ε
  split₁_area : |B.split₁.area - Real.pi / 2| < ε
  split₂_area : |B.split₂.area - Real.pi / 2| < ε
  mirror₁_area : |B.mirror₁.area - Real.pi| < ε
  mirror₂_area : |B.mirror₂.area - Real.pi| < ε
  match_split : B.mismatch < ε

/-- **Lasers that are right up to wrong strengths**: pulses with the exact areas and equal splitting pulses, each with a strength that is off by at
most the part `e`. -/
theorem within_scale {ε e : ℝ} (h : B.split₁ = B.split₂) (h₁ : B.split₁.area = Real.pi / 2) (h₁' : B.mirror₁.area = Real.pi)
    (h₂' : B.mirror₂.area = Real.pi) (v : B.split₁.meanSquare < ε) (v₁ : B.mirror₁.meanSquare < ε) (v₂ : B.mirror₂.meanSquare < ε)
    {r₁ r₂ r₁' r₂' : ℝ} (p₁ : 0 < r₁) (p₂ : 0 < r₂) (p₁' : 0 < r₁') (p₂' : 0 < r₂') (e₁ : |r₁ - 1| ≤ e) (e₂ : |r₂ - 1| ≤ e) (e₁' : |r₁' - 1| ≤ e)
    (e₂' : |r₂' - 1| ≤ e) (he : 4 * e < ε) : (B.scale p₁.le p₂.le p₁'.le p₂'.le).Within ε := by
  have p3 := Real.pi_pos
  have p4 := Real.pi_lt_four
  have e0 : 0 ≤ e := (abs_nonneg _).trans e₁
  have m : ∀ {x y : ℝ}, 0 ≤ y → y ≤ 4 → |x| ≤ e → |x| * y < ε := fun {x y} hy hy' hx =>
    lt_of_le_of_lt (by nlinarith [mul_le_mul hx hy' hy e0]) he
  have err : ∀ {r y : ℝ}, 0 ≤ y → y ≤ 4 → |r - 1| ≤ e → |r * y - y| < ε := fun {r y} hy hy' hr => by
    rw [show r * y - y = (r - 1) * y by ring, abs_mul, abs_of_nonneg hy]; exact m hy hy' hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (B.split₁.meanSquare_scale p₁).trans_lt v
  · exact (B.split₂.meanSquare_scale p₂).trans_lt (h ▸ v)
  · exact (B.mirror₁.meanSquare_scale p₁').trans_lt v₁
  · exact (B.mirror₂.meanSquare_scale p₂').trans_lt v₂
  · simp only [scale, PulseShape.area_scale, h₁]; exact err (by positivity) (by linarith) e₁
  · simp only [scale, PulseShape.area_scale, ← h, h₁]; exact err (by positivity) (by linarith) e₂
  · simp only [scale, PulseShape.area_scale, h₁']; exact err p3.le p4.le e₁'
  · simp only [scale, PulseShape.area_scale, h₂']; exact err p3.le p4.le e₂'
  · simp only [mismatch, scale, ← h, PulseShape.mismatch_scale, h₁]
    have h3 : |r₁ - r₂| ≤ 2 * e := by
      rw [show r₁ - r₂ = (r₁ - 1) - (r₂ - 1) by ring]; exact (abs_sub _ _).trans (by linarith)
    calc _ ≤ 2 * e * (Real.pi / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ 2 * e * 2 := by gcongr; linarith
      _ < ε := by linarith

/-- **Good enough pulses are cheap**, whatever their shapes. -/
theorem exists_cheap {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F) (D0 : 0 ≤ D) :
    ∃ V₀ > (0 : ℝ), ∀ B : BraggLasers, B.Within V₀ → F * B.cost D ≤ ε ∧ B.mismatch ^ 2 ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = 36 * (1 + 2 * D) ^ 2 + 44 * (1 + 2 * D ^ 2) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = min (1 / 10) (ε / (F * C + 1)) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : V ≤ 1 / 10 := by rw [hV]; exact min_le_left _ _
  have V2 : V * (F * C + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity), hV]; exact min_le_right _ _
  have FC : 0 ≤ V * (F * C) := by positivity
  refine ⟨V, V0, fun B h => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt V := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have r2 : r ^ 2 = V := by rw [hr, Real.sq_sqrt V0.le]
  have Vr : V ≤ r := by nlinarith
  have mir : ∀ S : PulseShape, S.meanSquare < V → |S.area - Real.pi| < V → mirrorMiss S D ^ 2 ≤ V * (1 + 2 * D) ^ 2 := fun S h1 h2 => by
    have h3 := mirrorMiss_le_duration (S := S) (by linarith) D
    rw [abs_of_nonneg D0] at h3
    have h4 : Real.sqrt S.meanSquare ≤ r := by rw [hr]; exact Real.sqrt_le_sqrt h1.le
    have h5 : mirrorMiss S D ≤ r * (1 + 2 * D) := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 5 / 4 * D)
      linarith [mul_nonneg r0 D0]
    refine (pow_le_pow_left₀ (mirrorMiss_nonneg _ _) h5 2).trans (le_of_eq ?_)
    rw [mul_pow, r2]
  have spl : ∀ S : PulseShape, S.meanSquare < V → |S.area - Real.pi / 2| < V → splitBias S D ^ 2 ≤ V * (1 + 2 * D ^ 2) ^ 2 := fun S h1 h2 => by
    have h3 := splitBias_le_duration (S := S) (by linarith) D
    have h5 : splitBias S D ≤ r * (1 + 2 * D ^ 2) := by
      have := mul_le_mul_of_nonneg_left (h1.le.trans Vr) (by positivity : 0 ≤ 3 / 2 * D ^ 2)
      linarith [mul_nonneg r0 (sq_nonneg D)]
    refine (pow_le_pow_left₀ (splitBias_nonneg _ _) h5 2).trans (le_of_eq ?_)
    rw [mul_pow, r2]
  constructor
  · have h1 : B.cost D ≤ V * C := by
      rw [cost, hC]
      linarith [mir _ h.mirror₁_short h.mirror₁_area, mir _ h.mirror₂_short h.mirror₂_area, spl _ h.split₁_short h.split₁_area,
        spl _ h.split₂_short h.split₂_area]
    have := mul_le_mul_of_nonneg_left h1 F0
    linarith
  · have h1 := h.match_split
    have h2 := pow_le_pow_left₀ B.mismatch_nonneg h1.le 2
    nlinarith

end BraggLasers

/-- What one atom goes through: a mirror pulse `S'`, the flight with the phases `d₀`, `d₁`, and a splitting pulse `S` with the phase `φ`. -/
noncomputable def atomPulses (S S' : PulseShape) (χ Δ : ℝ) (d₀ d₁ : ℂ) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  wholePulse S Δ φ * (!![d₀, 0; 0, d₁] * wholePulse S' Δ χ)

variable (M : TwoMasses) (B : BraggLasers)

/-- The pulses of the first atom, for the total momentum `P` and the offset `x`. -/
noncomputable def pulses₁ (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  atomPulses B.split₁ B.mirror₁ B.phase₁ (M.doppler₁ P₀ (p' - p) P x) (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖)
    (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) φ

/-- The pulses of the second atom. -/
noncomputable def pulses₂ (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  atomPulses B.split₂ B.mirror₂ B.phase₂ (M.doppler₂ P₀ (p' - p) P x) (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖)
    (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) φ

/-- **The CHSH value with real pulses.** The pairs have the relative wave `Ψ P` when the mirror pulse comes, a time `t` after the
collision, and the splitting pulse comes after the same time again. The selections are `p + V` and `p' + V`. -/
noncomputable def pulsedCHSH (ρ : Measure Space3) (P₀ : Space3) (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => labelPulseCorr ρ (volume.restrict V) (pulses₁ M B P₀ p p' t φ₁) (pulses₂ M B P₀ p p' t φ₂)
    (fun P x => momenta (Ψ P) (p + x)) fun P x => momenta (Ψ P) (p' + x)) a₀ a₁ b₀ b₁

/-- What the pulses cost for one total momentum `P` and one offset `x`. -/
noncomputable def pairPrice (κ : ℝ) (P₀ q P x : Space3) : ℝ :=
  pulsePrice κ (|M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * B.split₁.duration + B.mismatch) (splitBias B.split₁ (M.doppler₁ P₀ q P x))
    (splitBias B.split₂ (M.doppler₂ P₀ q P x)) (mirrorMiss B.mirror₁ (M.doppler₁ P₀ q P x)) (mirrorMiss B.mirror₂ (M.doppler₂ P₀ q P x))

section Pulses

lemma continuous_doppler {α : Type*} [TopologicalSpace α] {f g : α → Space3} (hf : Continuous f) (hg : Continuous g) (P₀ q : Space3) :
    Continuous (fun a => M.doppler₁ P₀ q (f a) (g a)) ∧ Continuous fun a => M.doppler₂ P₀ q (f a) (g a) := by
  constructor
  · unfold TwoMasses.doppler₁; fun_prop
  · unfold TwoMasses.doppler₂; fun_prop

lemma flight_mirror_mem (S' : PulseShape) (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) :
    !![d₀, 0; 0, d₁] * wholePulse S' Δ χ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine mul_mem ?_ (wholePulse_mem S' Δ χ)
  have e : ∀ d : ℂ, ‖d‖ = 1 → d * conj d = 1 := fun d h => by rw [Complex.mul_conj']; rw [h]; simp
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, e _ h₀, e _ h₁]

lemma atomPulses_mem (S S' : PulseShape) (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) (φ : ℝ) :
    atomPulses S S' χ Δ d₀ d₁ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := mul_mem (wholePulse_mem S Δ φ) (flight_mirror_mem S' χ Δ h₀ h₁)

lemma continuous_atomPulses {α : Type*} [TopologicalSpace α] {Δ : α → ℝ} (hΔ : Continuous Δ) {d₀ d₁ : α → ℂ} (h₀ : Continuous d₀)
    (h₁ : Continuous d₁) (S S' : PulseShape) (χ φ : ℝ) (i j : Fin 2) :
    Continuous fun a => atomPulses S S' χ (Δ a) (d₀ a) (d₁ a) φ i j := by
  have c1 := fun i j => continuous_wholePulse S hΔ φ i j
  have c2 := fun i j => continuous_wholePulse S' hΔ χ i j
  have e : ∀ a k, (!![d₀ a, 0; 0, d₁ a] * wholePulse S' (Δ a) χ) k j = ![d₀ a, d₁ a] k * wholePulse S' (Δ a) χ k j :=
    fun a k => by fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [atomPulses, Matrix.mul_apply (M := wholePulse _ _ _), Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ((c1 i 0).mul (h₀.mul (c2 0 j))).add ((c1 i 1).mul (h₁.mul (c2 1 j)))

variable (P₀ p p' : Space3) (t φ : ℝ)

lemma pulses_mem (P x : Space3) : pulses₁ M B P₀ p p' t φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    pulses₂ M B P₀ p p' t φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨atomPulses_mem B.split₁ B.mirror₁ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _,
    atomPulses_mem B.split₂ B.mirror₂ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _⟩

lemma continuous_pulses {α : Type*} [TopologicalSpace α] {f g : α → Space3} (hf : Continuous f) (hg : Continuous g) (i j : Fin 2) :
    Continuous (fun a => pulses₁ M B P₀ p p' t φ (f a) (g a) i j) ∧ Continuous fun a => pulses₂ M B P₀ p p' t φ (f a) (g a) i j := by
  obtain ⟨c1, c2⟩ := continuous_doppler M hf hg P₀ (p' - p)
  constructor
  · refine continuous_atomPulses c1 ?_ ?_ B.split₁ B.mirror₁ _ _ i j <;>
      exact (continuous_energyPhase _ _).comp (by fun_prop)
  · refine continuous_atomPulses c2 ?_ ?_ B.split₂ B.mirror₂ _ _ i j <;>
      exact (continuous_energyPhase _ _).comp (by fun_prop)

/-- The phase of a pair on the way through both mirrors. -/
lemma pair_phase (P x : Space3) (u w : ℂ) :
    conj (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) * energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖ *
        ph (-(2 * B.phase₁)) * (conj (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) *
          energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖ * ph (-(2 * B.phase₂))) * (conj u * w) =
      ph (-(2 * (B.phase₁ + B.phase₂))) * (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)) := by
  have h1 := M.energyPhase_mul t P (p + x)
  have h2 := congrArg conj (M.energyPhase_mul t P (p' + x))
  have h3 := conj_energyPhase_mul (M.ħ / (2 * M.total)) t ‖P‖
  have h4 : ph (-(2 * (B.phase₁ + B.phase₂))) = ph (-(2 * B.phase₁)) * ph (-(2 * B.phase₂)) := by rw [← ph_add]; congr 1; ring
  simp only [map_mul, Complex.conj_conj] at h2 ⊢
  rw [h4]
  generalize energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖ = A at *
  generalize energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖ = A' at *
  generalize conj (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) = C at *
  generalize conj (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) = C' at *
  linear_combination (ph (-(2 * B.phase₁)) * ph (-(2 * B.phase₂)) * (conj u * w)) * (C * C' * h1 +
    energyPhase (M.ħ / (2 * M.total)) t ‖P‖ * energyPhase M.c t ‖p + x‖ * h2 +
      energyPhase M.c t ‖p + x‖ * conj (energyPhase M.c t ‖p' + x‖) * h3)

/-- The same with two delays. -/
lemma pair_phase_delay (T₁ T₂ : ℝ) (P x : Space3) (u w : ℂ) :
    conj (energyPhase (M.ħ / (2 * M.m₁)) (t + T₁) ‖M.μ₁ • P + (p' + x)‖) *
        energyPhase (M.ħ / (2 * M.m₁)) (t + T₁) ‖M.μ₁ • P + (p + x)‖ * ph (-(2 * B.phase₁)) *
          (conj (energyPhase (M.ħ / (2 * M.m₂)) (t + T₂) ‖M.μ₂ • P - (p' + x)‖) *
            energyPhase (M.ħ / (2 * M.m₂)) (t + T₂) ‖M.μ₂ • P - (p + x)‖ * ph (-(2 * B.phase₂))) * (conj u * w) =
      ph (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) * (ph (-(2 * (B.phase₁ + B.phase₂))) *
        (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w))) := by
  have d := energyPhase_delay M t T₁ T₂ P₀ p p' P x
  rw [← pair_phase]
  linear_combination (ph (-(2 * B.phase₁)) * ph (-(2 * B.phase₂)) * (conj u * w)) * d

/-- One pair, with the phases of two free flights of any length. -/
lemma pulses_point_times (t₁ t₂ : ℝ) {κ : ℝ} (hκ : 0 < κ) (P x : Space3) (u w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (conj (energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p' + x)‖) *
        energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p + x)‖ * ph (-(2 * B.phase₁)) *
          (conj (energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p' + x)‖) *
            energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p + x)‖ * ph (-(2 * B.phase₂))) * (conj u * w))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => pointCorr (pulses₁ M B P₀ p p' t₁ φ₁ P x) (pulses₂ M B P₀ p p' t₂ φ₂ P x) u w) α (α + Real.pi / 2)
        (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ζA, zA, mA⟩ := mirror_facts B.mirror₁_symm (M.doppler₁ P₀ (p' - p) P x) B.phase₁
    (norm_energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p + x)‖) (norm_energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p' + x)‖)
  obtain ⟨ζB, zB, mB⟩ := mirror_facts B.mirror₂_symm (M.doppler₂ P₀ (p' - p) P x) B.phase₂
    (norm_energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p + x)‖) (norm_energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p' + x)‖)
  have n : ∀ (c c' t k k' χ : ℝ), ‖conj (energyPhase c t k) * energyPhase c' t k' * ph (-(2 * χ))‖ = 1 := fun c c' t k k' χ => by
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_energyPhase, norm_energyPhase, norm_ph]; norm_num
  exact chsh_point_ge B.split_duration (ΔA := M.doppler₁ P₀ (p' - p) P x) (ΔB := M.doppler₂ P₀ (p' - p) P x) hκ
    (flight_mirror_mem _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _)) mA mB (n _ _ _ _ _ _) (n _ _ _ _ _ _) zA zB u w α

/-- **One pair and two delays**: the CHSH sum with real pulses when the splitting pulses come `T₁` and `T₂` too late. -/
theorem pulses_point_delay (T₁ T₂ : ℝ) {κ : ℝ} (hκ : 0 < κ) (P x : Space3) (u w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (ph (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) *
        (ph (-(2 * (B.phase₁ + B.phase₂))) *
          (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w))))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => pointCorr (pulses₁ M B P₀ p p' (t + T₁) φ₁ P x) (pulses₂ M B P₀ p p' (t + T₂) φ₂ P x) u w) α (α + Real.pi / 2)
        (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have key := pulses_point_times M B P₀ p p' (t + T₁) (t + T₂) hκ P x u w α
  rwa [pair_phase_delay] at key

/-- **One pair**: the CHSH sum with real pulses, in the momenta without the phase of the free flight. -/
theorem pulses_point_ge {κ : ℝ} (hκ : 0 < κ) (P x : Space3) (u w : ℂ) (α : ℝ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (ph (-(2 * (B.phase₁ + B.phase₂))) *
        (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => pointCorr (pulses₁ M B P₀ p p' t φ₁ P x) (pulses₂ M B P₀ p p' t φ₂ P x) u w) α (α + Real.pi / 2)
        (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have h := pulses_point_delay M B P₀ p p' t 0 0 hκ P x u w α
  have e : M.flightPhase 0 0 P₀ p p' + M.flightTurn 0 0 P₀ (p' - p) P x = 0 := by
    rw [TwoMasses.flightPhase, TwoMasses.flightTurn]; ring
  rwa [e, ph_zero, one_mul, add_zero] at h

end Pulses

/-! ## C. After the collision -/

namespace LongTail

variable {L : LongTail} {D R : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (M : TwoMasses) (B : BraggLasers)
  {ρ : Measure Space3}

include hR hD

/-- The momenta in a selection change continuously, in the mean square, with the wave. -/
lemma tendsto_momenta_sub {F : Space3 → SquareIntegrable} (hF : Continuous F) {c : ℝ} (hc : 0 < c) (t : ℝ) (V : Set Space3)
    (r P₁ : Space3) : Tendsto (fun P => ∫ x in V, ‖momenta (flight hR hD hc t (F P)) (r + x) -
      momenta (flight hR hD hc t (F P₁)) (r + x)‖ ^ 2) (𝓝 P₁) (𝓝 0) := by
  have mm : ∀ P, MemLp (momenta (flight hR hD hc t (F P))) 2 := fun P => memLp_momenta (Lp.memLp _)
  have h1 : Tendsto (fun P => ‖F P - F P₁‖ ^ 2) (𝓝 P₁) (𝓝 0) := by
    have : Continuous fun P => ‖F P - F P₁‖ ^ 2 := by fun_prop
    simpa using this.tendsto P₁
  refine squeeze_zero (fun P => integral_nonneg fun x => sq_nonneg _) (fun P => ?_) h1
  refine (integral_sel_le V ((mm P).sub (mm P₁)) r).trans (le_of_eq ?_)
  rw [← norm_settled_sub hR hD hc t, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (settled hR hD hc t (F P)) (settled hR hD hc t (F P₁)),
    (memLp_settled hR hD hc t (F P)).coeFn_toLp, (memLp_settled hR hD hc t (F P₁)).coeFn_toLp] with K a1 a2 a3
  rw [a1, Pi.sub_apply, Pi.sub_apply, settled, settled, a2, a3, ← mul_sub, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]

section Time

variable {F : Space3 → SquareIntegrable} (hF : Continuous F) (hF2 : Integrable (fun P => ‖F P‖ ^ 2) ρ) (P₀ p p' : Space3)
  {V : Set Space3} (hV : MeasurableSet V)
include hF hF2 hV

/-- **The bound at the time `t` of the mirror pulse**, for any correlation of total and relative momentum. The price of the pulses
is at most `q P` for each total momentum. -/
theorem pulsed_chsh_ge {κ : ℝ} (hκ : 0 < κ) {q : Space3 → ℝ} (cq : Continuous q) (q0 : ∀ P, 0 ≤ q P)
    (hq2 : Integrable (fun P => q P * ‖F P‖ ^ 2) ρ) (hq : ∀ P, ∀ x ∈ V, pairPrice M B κ P₀ (p' - p) P x ≤ q P) (t α : ℝ)
    (h0 : 0 < ∫ P, selWeight p p' V (settled hR hD M.c_pos t (F P)) ∂ρ) :
    2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (ph (-(2 * (B.phase₁ + B.phase₂))) *
        ∫ P, selOverlap p p' V (settled hR hD M.c_pos t (F P)) ∂ρ)).re / ∫ P, selWeight p p' V (settled hR hD M.c_pos t (F P)) ∂ρ) - κ) -
        (∫ P, q P * selWeight p p' V (settled hR hD M.c_pos t (F P)) ∂ρ) / (∫ P, selWeight p p' V (settled hR hD M.c_pos t (F P)) ∂ρ) ≤
      pulsedCHSH M B ρ P₀ t (fun P => flight hR hD M.c_pos t (F P)) p p' V α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨c1, c2⟩ := continuous_sel p p' V
  have cG : Continuous fun P => settled hR hD M.c_pos t (F P) := (continuous_settled hR hD M.c_pos t).comp hF
  obtain ⟨m, hm⟩ : ∃ m : Space3 → Space3 → ℂ, m = fun P => momenta (flight hR hD M.c_pos t (F P)) := ⟨_, rfl⟩
  have mm : ∀ P, MemLp (m P) 2 := fun P => by rw [hm]; exact memLp_momenta (Lp.memLp _)
  have mu : ∀ (r : Space3) P, MemLp (fun x => m P (r + x)) 2 (volume.restrict V) := fun r P => memLp_sel V (mm P) r
  -- the weight and the overlap in the settled momenta
  have eS := fun P => sel_congr p p' V (memLp_settled hR hD M.c_pos t (F P)).coeFn_toLp
  have eW : ∀ P, branchWeight (volume.restrict V) (fun x => m P (p + x)) (fun x => m P (p' + x)) =
      selWeight p p' V (settled hR hD M.c_pos t (F P)) := fun P => by
    rw [settled, (eS P).2, selWeight, hm]
    simp only [branchWeight, norm_mul, RCLike.norm_conj, norm_energyPhase, one_mul]
  have eO : ∀ P, ∫ x in V, ph (-(2 * (B.phase₁ + B.phase₂))) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))) =
        ph (-(2 * (B.phase₁ + B.phase₂))) * selOverlap p p' V (settled hR hD M.c_pos t (F P)) := fun P => by
    rw [settled, (eS P).1, selOverlap, hm, integral_const_mul]; rfl
  have near : ∀ (r P₁ : Space3), Tendsto (fun P => ∫ x in V, ‖m P (r + x) - m P₁ (r + x)‖ ^ 2) (𝓝 P₁) (𝓝 0) := fun r P₁ => by
    rw [hm]; exact tendsto_momenta_sub hR hD hF M.c_pos t V r P₁
  have U1 := fun φ P x => (pulses_mem M B P₀ p p' t φ P x).1
  have U2 := fun φ P x => (pulses_mem M B P₀ p p' t φ P x).2
  have M1 : ∀ φ P i j, AEStronglyMeasurable (fun x => pulses₁ M B P₀ p p' t φ P x i j) (volume.restrict V) := fun φ P i j =>
    (continuous_pulses M B P₀ p p' t φ continuous_const continuous_id i j).1.aestronglyMeasurable
  have M2 : ∀ φ P i j, AEStronglyMeasurable (fun x => pulses₂ M B P₀ p p' t φ P x i j) (volume.restrict V) := fun φ P i j =>
    (continuous_pulses M B P₀ p p' t φ continuous_const continuous_id i j).2.aestronglyMeasurable
  have iW : Integrable (fun P => selWeight p p' V (settled hR hD M.c_pos t (F P))) ρ :=
    (integrable_sel cG (by simpa only [norm_settled] using hF2) p p' V).2
  have iO : Integrable (fun P => selOverlap p p' V (settled hR hD M.c_pos t (F P))) ρ :=
    (integrable_sel cG (by simpa only [norm_settled] using hF2) p p' V).1
  have iq : Integrable (fun P => q P * selWeight p p' V (settled hR hD M.c_pos t (F P))) ρ := by
    refine (hq2.const_mul 2).mono' (cq.mul (c2.comp cG)).aestronglyMeasurable (ae_of_all _ fun P => ?_)
    have h1 := selWeight_le p p' V (settled hR hD M.c_pos t (F P))
    rw [norm_settled] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (q0 P) (selWeight_nonneg _ _ _ _))]
    linarith [mul_le_mul_of_nonneg_left h1 (q0 P)]
  have hJ : ∀ φ₁ φ₂, Integrable (fun P => ∫ x in V, pointCorr (pulses₁ M B P₀ p p' t φ₁ P x) (pulses₂ M B P₀ p p' t φ₂ P x)
      (m P (p + x)) (m P (p' + x))) ρ := fun φ₁ φ₂ => by
    have c0 := continuous_pointCorr (ν := volume.restrict V) (U1 φ₁) (U2 φ₂) (M1 φ₁) (M2 φ₂)
      (fun x i j => (continuous_pulses M B P₀ p p' t φ₁ continuous_id continuous_const i j).1) (fun x i j => (continuous_pulses M B P₀ p p' t φ₂ continuous_id continuous_const i j).2)
      (mu p) (mu p') (near p) (near p')
    refine (iW.const_mul 2).mono' c0.aestronglyMeasurable (ae_of_all _ fun P => ?_)
    rw [← eW, branchWeight, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_weight (mu p P) (mu p' P)).const_mul 2)
      (ae_of_all _ fun x => abs_pointCorr_le (U1 φ₁ P x) (U2 φ₂ P x) _ _)
  have mE : ∀ (r : Space3) P, MemLp (fun x => conj (energyPhase M.c t ‖r + x‖) * m P (r + x)) 2 (volume.restrict V) := fun r P => by
    have h1 := memLp_sel V (memLp_settled hR hD M.c_pos t (F P)) r
    rw [hm]; exact h1
  have key := label_chsh_ge (ρ := ρ) (ν := volume.restrict V) (U := pulses₁ M B P₀ p p' t) (V := pulses₂ M B P₀ p p' t)
    (u := fun P x => m P (p + x)) (w := fun P x => m P (p' + x)) U1 U2 M1 M2 (mu p) (mu p') hJ
    (o := fun P x => ph (-(2 * (B.phase₁ + B.phase₂))) *
      (conj (conj (energyPhase M.c t ‖p + x‖) * m P (p + x)) * (conj (energyPhase M.c t ‖p' + x‖) * m P (p' + x))))
    (fun P => (integrable_overlap (mE p P) (mE p' P)).const_mul _) (by simp only [eO]; exact iO.const_mul _) (by simp only [eW]; exact iW)
    (q := q) (by simp only [eW]; exact iq) (κ := κ) (z := ph α) (a₀ := α) (a₁ := α + Real.pi / 2) (b₀ := 3 * Real.pi / 4)
    (b₁ := 5 * Real.pi / 4) (fun P => by
      filter_upwards [ae_restrict_mem hV] with x hx
      refine le_trans ?_ (pulses_point_ge M B P₀ p p' t hκ P x (m P (p + x)) (m P (p' + x)) α)
      have := mul_le_mul_of_nonneg_right (hq P x hx) (by positivity : 0 ≤ ‖m P (p + x)‖ ^ 2 + ‖m P (p' + x)‖ ^ 2)
      linarith) (by simp only [eW]; exact h0)
  simp only [eO, eW, integral_const_mul] at key
  rw [pulsedCHSH]
  rw [hm] at key
  exact key

/-- **The bound long after the collision.** -/
theorem eventually_pulsed_chsh {κ : ℝ} (hκ : 0 < κ) {q : Space3 → ℝ} (cq : Continuous q) (q0 : ∀ P, 0 ≤ q P)
    (hq2 : Integrable (fun P => q P * ‖F P‖ ^ 2) ρ) (hq : ∀ P, ∀ x ∈ V, pairPrice M B κ P₀ (p' - p) P x ≤ q P)
    (h0 : 0 < ∫ P, selWeight p p' V (scatteringOperator hR hD (F P)) ∂ρ) {S : ℝ}
    (hS : S < 2 * Real.sqrt 2 * ((1 + κ) * (2 * ‖∫ P, selOverlap p p' V (scatteringOperator hR hD (F P)) ∂ρ‖ /
      ∫ P, selWeight p p' V (scatteringOperator hR hD (F P)) ∂ρ) - κ) -
        (∫ P, q P * selWeight p p' V (scatteringOperator hR hD (F P)) ∂ρ) / ∫ P, selWeight p p' V (scatteringOperator hR hD (F P)) ∂ρ) :
    ∃ α : ℝ, ∀ᶠ t in atTop, S < pulsedCHSH M B ρ P₀ t (fun P => flight hR hD M.c_pos t (F P)) p p' V α (α + Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨O, hO⟩ : ∃ O, O = ∫ P, selOverlap p p' V (scatteringOperator hR hD (F P)) ∂ρ := ⟨_, rfl⟩
  obtain ⟨t1, t2⟩ := tendsto_integral_sel hR hD M.c_pos hF (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (by simpa only [one_mul] using hF2) p p' V
  simp only [Complex.ofReal_one, one_mul] at t1 t2
  have t3 := (tendsto_integral_sel hR hD M.c_pos hF cq q0 hq2 p p' V).2
  refine ⟨2 * (B.phase₁ + B.phase₂) - O.arg, ?_⟩
  have e0 : ph (2 * (B.phase₁ + B.phase₂) - O.arg) * (ph (-(2 * (B.phase₁ + B.phase₂))) * O) = ‖O‖ := by
    have e : O = ‖O‖ * ph O.arg := by rw [ph]; exact (Complex.norm_mul_exp_arg_mul_I O).symm
    have e2 : ph (2 * (B.phase₁ + B.phase₂) - O.arg) * ph (-(2 * (B.phase₁ + B.phase₂))) = ph (-O.arg) := by
      rw [← ph_add]; congr 1; ring
    rw [← mul_assoc, e2]
    nth_rewrite 2 [e]
    rw [mul_left_comm, ph_neg_mul, mul_one]
  have t4 := (((Complex.continuous_re.tendsto _).comp ((t1.const_mul (ph (-(2 * (B.phase₁ + B.phase₂))))).const_mul
    (ph (2 * (B.phase₁ + B.phase₂) - O.arg)))).const_mul 2).div t2 h0.ne'
  rw [← hO, e0, Complex.ofReal_re] at t4
  rw [← hO] at hS
  have t5 := (((t4.const_mul (1 + κ)).sub_const κ).const_mul (2 * Real.sqrt 2)).sub (t3.div t2 h0.ne')
  filter_upwards [t5.eventually (lt_mem_nhds hS), t2.eventually (lt_mem_nhds h0)] with t h1 h2
  exact h1.trans_le (pulsed_chsh_ge hR hD M B hF hF2 P₀ p p' hV hκ cq q0 hq2 hq t _ h2)

end Time

/-- **Two small selections and real pulses.** The pair has any wave `φ(P, K)`, below `b P` for each total momentum. If the pulses
cost at most `q P` for the total momentum `P` and small offsets, `S` comes as close as one likes to `2√2` times the contrast, less
the mean of `q` over the pairs in the two directions. -/
theorem pulsed_pair_chsh {φ : Space3 → Space3 → ℂ} (h : IsPairWave ρ φ) {b : Space3 → ℝ} (hb2 : Integrable (fun P => b P ^ 2) ρ)
    (hφ : ∀ P K, ‖φ P K‖ ≤ b P) (P₀ : Space3) {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ) {n n' : Direction} {q : Space3 → ℝ} (cq : Continuous q)
    (q0 : ∀ P, 0 ≤ q P) (hq2 : Integrable (fun P => q P * ∫ K, ‖φ P K‖ ^ 2) ρ) (hqb : Integrable (fun P => q P * b P ^ 2) ρ)
    {r : ℝ} (hr : 0 < r)
    (hq : ∀ P x, ‖x‖ < r → pairPrice M B κ P₀ (k • (n' : Space3) - k • (n : Space3)) P x ≤ q P)
    (h0 : 0 < branchWeight ρ (fun P => L.outMomenta (φ P) (k • (n : Space3))) fun P => L.outMomenta (φ P) (k • (n' : Space3)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop,
      2 * Real.sqrt 2 * ((1 + κ) * visibility ρ (fun P => L.outMomenta (φ P) (k • (n : Space3)))
          (fun P => L.outMomenta (φ P) (k • (n' : Space3))) - κ) -
        (∫ P, q P * (‖L.outMomenta (φ P) (k • (n : Space3))‖ ^ 2 + ‖L.outMomenta (φ P) (k • (n' : Space3))‖ ^ 2) ∂ρ) /
          branchWeight ρ (fun P => L.outMomenta (φ P) (k • (n : Space3))) (fun P => L.outMomenta (φ P) (k • (n' : Space3))) - δ <
        pulsedCHSH M B ρ P₀ t (fun P => flight hR hD M.c_pos t ((h.memLp P).toLp (φ P))) (k • (n : Space3)) (k • (n' : Space3))
          (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨p, hp⟩ : ∃ p, p = k • (n : Space3) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, p = k • (n' : Space3) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Space3 → SquareIntegrable, F = fun P => (h.memLp P).toLp (φ P) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact h.cont_toLp
  have hF2 : Integrable (fun P => ‖F P‖ ^ 2) ρ := by rw [hF]; simpa only [norm_toLp_sq] using h.sq
  have hFq : Integrable (fun P => q P * ‖F P‖ ^ 2) ρ := by rw [hF]; simpa only [norm_toLp_sq] using hq2
  have eS : ∀ P (B : Set Space3), selOverlap p p' B (scatteringOperator hR hD (F P)) = selOverlap p p' B (L.outMomenta (φ P)) ∧
      selWeight p p' B (scatteringOperator hR hD (F P)) = selWeight p p' B (L.outMomenta (φ P)) := fun P B => by
    rw [hF]
    exact sel_congr p p' B (scatteringOperator_continuous hR hD (continuous_slice h P) (h.memLp P))
  obtain ⟨t1, t2⟩ := tendsto_sel_ball hR hD h hk n n' (q := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (by simpa only [one_mul] using hb2) hφ
  have t3 := (tendsto_sel_ball hR hD h hk n n' cq q0 hqb hφ).2
  simp only [Complex.ofReal_one, one_mul, ← hp, ← hp'] at t1 t2 t3
  rw [← hp, ← hp'] at h0 ⊢
  have h0' : 0 < ∫ P, (‖L.outMomenta (φ P) p‖ ^ 2 + ‖L.outMomenta (φ P) p'‖ ^ 2) ∂ρ := h0
  have t4 := ((((((t1.norm.const_mul 2).div t2 h0'.ne').const_mul (1 + κ)).sub_const κ).const_mul (2 * Real.sqrt 2)).sub
    (t3.div t2 h0'.ne'))
  have near : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < r := Ioo_mem_nhdsGT hr
  obtain ⟨η₀, hη₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((t4.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and (t2.eventually (lt_mem_nhds h0'))).and near)
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := hs hη
  have hv : 0 < volume.real (Metric.ball (0 : Space3) η) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ h6.1).ne' measure_ball_lt_top.ne
  simp only [Pi.div_apply] at h4 h5
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hv.le, smul_eq_mul, smul_eq_mul, mul_left_comm 2,
    mul_div_mul_left _ _ (inv_ne_zero hv.ne'), mul_div_mul_left _ _ (inv_ne_zero hv.ne')] at h4
  rw [smul_eq_mul] at h5
  have h5' := pos_of_mul_pos_right h5 (inv_nonneg.2 hv.le)
  have key := eventually_pulsed_chsh hR hD M B cF hF2 P₀ p p' (V := Metric.ball 0 η) Metric.isOpen_ball.measurableSet hκ cq q0 hFq
    (fun P x hx => by rw [hp, hp']; exact hq P x ((mem_ball_zero_iff.1 hx).trans h6.2))
    (by simp only [fun P => (eS P (Metric.ball 0 η)).2]; exact h5')
    (S := 2 * Real.sqrt 2 * ((1 + κ) * visibility ρ (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') - κ) -
        (∫ P, q P * (‖L.outMomenta (φ P) p‖ ^ 2 + ‖L.outMomenta (φ P) p'‖ ^ 2) ∂ρ) /
          branchWeight ρ (fun P => L.outMomenta (φ P) p) (fun P => L.outMomenta (φ P) p') - δ)
    (by simp only [fun P => (eS P (Metric.ball 0 η)).2, fun P => (eS P (Metric.ball 0 η)).1]; exact h4)
  rw [hF] at key
  exact key

end LongTail

end PhyslibColdAtoms.Scattering
