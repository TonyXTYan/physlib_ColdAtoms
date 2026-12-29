/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.PairAmplitudes
import PhyslibQuantumMechanics.Nonlocality.Gisin

/-!
# Entangling two neutral atoms by sequential Rydberg excitation

## Overview

Both atoms start in the ground state. Drive Alice by π/2 and Bob by π.
If Alice is in the Rydberg state the interaction shifts Bob's upper
level by B in units of the single-atom Rabi angular frequency Ω.
The two complex amplitudes
on this branch include the phase from the trace of the Hamiltonian.

## Key results

* `leak_eq` and `leak_le` give the conditional excitation probability
  and its envelope. The unconditional population in rr is half as large.
* `prepared_cells` gives all four amplitudes after Bob swaps levels
  and Alice compensates the known phase. Double excitation stays coherent.
* `maximum` gives the largest CHSH score over all projective spin axes
  before any readout error.

## Hypotheses

The two levels follow the square pulse Hamiltonian in the rotating
frame. Addressing is local and the only interaction is the shift of rr.
Mapping both levels to stable qubit states is coherent. Phase correction
is exact and the atoms cease interacting before analysis.
-/

namespace PhyslibColdAtoms.Rydberg

open PhyslibQuantumMechanics Bragg Real
open scoped Matrix

noncomputable section

/-- Bob's conditional π pulse. In units ħ = Ω = 1 the Hamiltonian
on this branch is [[0, 1/2], [1/2, B]]. -/
def blocked (B : ℝ) (j : Fin 2) : ℂ :=
  ph (-B * π / 2) * pulse 1 (-B) 0 π j 0

/-- Excitation probability given that Alice is already excited. -/
def leak (B : ℝ) : ℝ := Complex.normSq (blocked B 1)

/-- Magnitude of the amplitude left in Bob's ground state. -/
def visibility (B : ℝ) : ℝ := ‖blocked B 0‖

theorem leak_eq (B : ℝ) :
    leak B = 1 / (1 + B ^ 2) * sin (√(1 + B ^ 2) * π / 2) ^ 2 := by
  simp only [leak, blocked, Complex.normSq_mul, normSq_ph, normSq_pulse_reflect,
    Rabi.rabiFreq, neg_sq, one_pow, one_mul]

theorem leak_le (B : ℝ) : leak B ≤ 1 / (1 + B ^ 2) := by
  rw [leak_eq]
  exact mul_le_of_le_one_right (by positivity) (sin_sq_le_one _)

theorem visibility_sq (B : ℝ) : visibility B ^ 2 = 1 - leak B := by
  rw [visibility, ← Complex.normSq_eq_norm_sq, blocked, Complex.normSq_mul, normSq_ph,
    normSq_pulse_transmit _ _ (by positivity), leak_eq]
  simp only [Rabi.rabiFreq, neg_sq, one_pow, one_mul]

theorem visibility_mem (B : ℝ) : visibility B ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  have h : 0 ≤ leak B := Complex.normSq_nonneg _
  nlinarith [visibility_sq B]

/-- The contrast stays high for either sign of the interaction, without
assuming a favourable value of the detuned pulse area. -/
theorem visibility_bound {B : ℝ} (h : 10 ≤ |B|) : 99 / 100 ≤ visibility B := by
  have hb : (10 : ℝ) ^ 2 ≤ B ^ 2 := by simpa only [sq_abs] using
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h 2)
  have he : leak B ≤ 1 / 101 := (leak_le B).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  nlinarith [visibility_sq B, (visibility_mem B).1]

/-- A full detuned cycle on the shifted branch gives exact blockade
at the end of the pulse, even at finite B. -/
theorem revival : visibility (√3) = 1 := by
  have h := visibility_sq (√3)
  rw [leak_eq, sq_sqrt (by norm_num), show (1 : ℝ) + 3 = 2 ^ 2 by norm_num,
    sqrt_sq (by norm_num), show 2 * π / 2 = π by ring, sin_pi] at h
  nlinarith [(visibility_mem (√3)).1]

/-- On resonance both arms of Bob's conditional pulse are identical. -/
theorem unshifted : visibility 0 = 0 := by
  simp [visibility, blocked, pulse_pi 0 (by norm_num : (0 : ℝ) < 1) (one_mul π)]

/-- An odd number of half cycles maximises the excitation error
at its particular detuning. -/
theorem leak_example : leak (√120) = 1 / 121 := by
  have hc := cos_nat_mul_pi 11
  norm_num at hc
  rw [leak_eq, sq_sqrt (by norm_num), show (1 : ℝ) + 120 = 11 ^ 2 by norm_num,
    sqrt_sq (by norm_num), sin_sq_eq_half_sub, show 2 * (11 * π / 2) = 11 * π by ring, hc]
  norm_num

/-- Pair amplitudes just after the two drives, before changing labels. -/
def sequence (B : ℝ) (i j : Fin 2) : ℂ :=
  pulse 1 0 0 (π / 2) i 0 * (if i = 0 then pulse 1 0 0 π j 0 else blocked B j)

/-- The doubly excited branch counts half of the conditional error. -/
theorem double_excitation (B : ℝ) : Complex.normSq (sequence B 1 1) = leak B / 2 := by
  rw [sequence, ite_eq_right one_ne_zero, Complex.normSq_mul, normSq_pulse_reflect,
    rabiFreq_zero_right (by norm_num), one_mul, show π / 2 / 2 = π / 4 by ring,
    sin_pi_div_four, sq (√2 / 2), Bell.half_sq]
  unfold leak
  ring

/-- Rotate Alice's excited component by the negative phase of the
surviving amplitude, exchange Bob's levels and remove a common −i. -/
def prepared (B : ℝ) (i j : Fin 2) : ℂ :=
  Complex.I * (if i = 0 then 1 else ph (-(blocked B 0).arg)) * sequence B i (1 - j)

private lemma align (z : ℂ) : ph (-z.arg) * z = (‖z‖ : ℂ) := by
  nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm]
  change _ * (ph _ * ph _) = _
  rw [ph_neg_mul, mul_one]

/-- The logical state has support on 00, 10 and 11. In particular
the 10 component from rr has not been projected out. -/
theorem prepared_cells (B : ℝ) :
    let s : ℂ := ((√2 / 2 : ℝ) : ℂ)
    prepared B 0 0 = s ∧ prepared B 0 1 = 0 ∧
    prepared B 1 0 = s * ph (-(blocked B 0).arg) * blocked B 1 ∧
    prepared B 1 1 = s * visibility B := by
  dsimp only
  simp only [prepared, sequence, pulse_half 0 (by norm_num : (0 : ℝ) < 1) (one_mul (π / 2)),
    pulse_pi 0 (by norm_num : (0 : ℝ) < 1) (one_mul π), splitter, ph_zero, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    sub_zero, sub_self, one_ne_zero, ↓reduceIte, visibility, ← align]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp [Complex.I_sq]

theorem normalised (B : ℝ) : Bell.pairTotal (prepared B) = 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := prepared_cells B
  simp only [Bell.pairTotal, Fin.sum_univ_two, h₀, h₁, h₂, h₃, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, normSq_ph, Complex.normSq_ofReal, Bell.half_sq, map_zero,
    ← sq (visibility B), visibility_sq, leak]
  ring

/-- The coherent preparation as a normalised pure two-qubit state. -/
def pair (B : ℝ) : TwoQubit.Ket where
  C := Matrix.of (prepared B)
  unit := by
    have h := congrArg Complex.ofReal (normalised B)
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Complex.star_def, Complex.mul_conj, Bell.pairTotal, Complex.ofReal_sum,
      Complex.ofReal_one, Complex.normSq_eq_norm_sq] using h

/-- Squared concurrence equals the conditional probability of avoiding
double excitation. -/
theorem tangle (B : ℝ) : (pair B).tangle = 1 - leak B := by
  obtain ⟨h₀,h₁,_,h₃⟩ := prepared_cells B
  simp only [TwoQubit.Ket.tangle, Matrix.det_fin_two, pair, Matrix.of_apply, h₀, h₁, h₃,
    zero_mul, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal, Bell.half_sq]
  linarith [visibility_sq B]

/-- Best score over all unit Bloch axes on the coherent state. -/
theorem maximum (B : ℝ) :
    IsGreatest (TwoQubit.scores (TwoQubit.tensor (pair B).state)) (2 * √(2 - leak B)) := by
  simpa only [tangle, ← add_sub_assoc, one_add_one_eq_two] using (pair B).maximum

end
end PhyslibColdAtoms.Rydberg
