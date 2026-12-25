/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketBell
import PhyslibQuantumMechanics.Dynamics.PulseSensitivity

/-!
# Bragg pulses of any shape in a Bell test

## Overview

`PulseShape` in `physlib_QuantumMechanics` is a pulse whose Rabi frequency changes in time, and `PulseSensitivity` bounds what a detuning
does to it. Here these bounds are put into the words of `PacketBell`: the bias and the turn of the measurement after the pulse.

## Key results

* `wholePulse` : the matrix of a whole pulse.
* `bias_wholePulse`, `turn_wholePulse` : its bias and turn. The laser phase enters as for the ideal splitter.
* `one_sub_re_mul_le`, `abs_im_mul_le` : **two atoms with opposite detunings and splitting pulses of the same shape** lose only the square of
  their biases, which is the fourth order of the detuning for exact areas. Two different pulses cost the square of their mismatch more.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bragg
open scoped ComplexConjugate

variable (S : PulseShape)

/-- **The matrix of a whole pulse** with the detuning `Δ` and the laser phase `φ`. -/
noncomputable def wholePulse (Δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := S.matrix Δ φ S.duration

lemma wholePulse_mem (Δ φ : ℝ) : wholePulse S Δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := S.matrix_mem_unitaryGroup Δ φ S.end_mem

/-- For a square pulse it is the matrix that is known in closed form. -/
lemma wholePulse_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (Δ φ : ℝ) :
    wholePulse (PulseShape.square hΩ.le hT) Δ φ = pulse Ω Δ φ T := PulseShape.square_matrix Δ hΩ hT φ ⟨hT, le_rfl⟩

lemma continuous_wholePulse {α : Type*} [TopologicalSpace α] {Δ : α → ℝ} (hΔ : Continuous Δ) (φ : ℝ) (i j : Fin 2) :
    Continuous fun a => wholePulse S (Δ a) φ i j := by
  have c1 := S.continuous_end.1.comp hΔ
  have c2 := S.continuous_end.2.comp hΔ
  have c3 := Complex.continuous_conj.comp c1
  have c4 := Complex.continuous_conj.comp c2
  fin_cases i <;> fin_cases j
  · exact c1
  · exact (continuous_const.mul c4).neg
  · exact continuous_const.mul c2
  · exact c3

/-- The bias doesn't depend on the laser phase. -/
lemma bias_wholePulse (Δ φ : ℝ) : pulseBias (wholePulse S Δ φ) = S.bias Δ := by
  simp [pulseBias, wholePulse, PulseShape.matrix, PulseShape.bias, Complex.normSq_mul, normSq_ph]

/-- The turn is the one of the ideal splitter times `S.turn Δ`. -/
lemma turn_wholePulse (Δ φ : ℝ) : pulseTurn (wholePulse S Δ φ) = pulseTurn (splitter φ) * S.turn Δ := by
  rw [turn_splitter]
  simp only [pulseTurn, wholePulse, PulseShape.matrix, PulseShape.turn, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, map_mul, Bragg.conj_ph]
  linear_combination (-(2 * ph (-φ) * conj (S.stay Δ S.duration) * conj (S.move Δ S.duration))) * Complex.I_sq

/-- Two atoms: the common coherence loses at most half the squares of the biases, and half the square of the sum of the detunings times
the duration and of the mismatch of the two pulses. -/
theorem one_sub_re_mul_le {S S' : PulseShape} (h : S.duration = S'.duration) (a b : ℝ) : 0 ≤ 1 - (S.turn a * S'.turn b).re ∧
    1 - (S.turn a * S'.turn b).re ≤ (S.bias a ^ 2 + S'.bias b ^ 2) / 2 + (|a + b| * S.duration + S.mismatch S') ^ 2 / 2 := by
  constructor
  · have h1 := Complex.re_le_norm (S.turn a * S'.turn b)
    rw [norm_mul] at h1
    have := (mul_le_of_le_one_right (norm_nonneg (S.turn a)) (S'.norm_turn_le b)).trans (S.norm_turn_le a)
    linarith
  · have h1 := PulseShape.norm_turn_sub_le_mismatch h a (-b)
    rw [S'.turn_neg, sub_neg_eq_add] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, S.normSq_turn, Complex.normSq_conj, S'.normSq_turn, Complex.conj_conj] at h2
    linarith

lemma abs_im_mul_le {S S' : PulseShape} (h : S.duration = S'.duration) (a b : ℝ) :
    |(S.turn a * S'.turn b).im| ≤ |a + b| * S.duration + S.mismatch S' := by
  have h1 := PulseShape.norm_turn_sub_le_mismatch h a (-b)
  rw [S'.turn_neg, sub_neg_eq_add] at h1
  have e : (S.turn a * S'.turn b).im = ((S.turn a - conj (S'.turn b)) * S'.turn b).im := by
    rw [sub_mul, Complex.sub_im, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero]
  rw [e]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (S'.norm_turn_le b)).trans h1

end PhyslibColdAtoms.Scattering
