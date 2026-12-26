/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulseSlope
import PhyslibColdAtoms.Scattering.LightPulse

/-!
# How fast the matrix of a pulse changes with the momentum, for any number of states

## Overview

After a flight of the time `T` the momentum gives the place of an atom only up to an error that falls like `1/T`. The size of this error depends on how much the matrix of the pulse changes from one momentum to the next (`PlaceRate`). `PulseSlope`
bounds this slope for two states. This file does it for any finite number of states, such as those of an atom with an excited state and photons, or of a pair of such atoms.

## Key results

* `Lasers.Turns.sloped_all` : **the slope of the matrix of a pulse**, for lasers that are sums of plane waves.

## Hypotheses

A finite number of states. All strengths that act on one state add up to at most `a`, the differences of the energies have bounded slopes, and the place moves in proportion to the momentum.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [DecidableEq ι] in
/-- A strength is at most the sum of all that act on its state. -/
lemma Lasers.strength_le_row {L : Lasers ι S} {a : ℝ} (row : ∀ i s, ∑ k, ‖L.strength i k s‖ ≤ a) (i k : ι) (s : ℝ) : ‖L.strength i k s‖ ≤ a :=
  (Finset.single_le_sum (f := fun k => ‖L.strength i k s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (row i s)

omit [FiniteDimensional ℝ S] in
/-- **How fast the matrix of a pulse changes with the momentum**, for any number of states. The strengths that act on one state add up to at most `a`, the beams are sums of plane waves with the number `m`, the place changes `c` times as fast as the momentum,
and the differences of the energies have slopes of at most `w`. The matrix then has the slope `(s₁ - s₀) a m (c + τ w)` for a pulse within the time `τ`. -/
theorem Lasers.Turns.sloped_all {L : Lasers ι S} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (hW : L.Turns u s₀ s₁ W) (hH : L.Hermitian) (W0 : ∀ κ, W s₀ κ = 1) (hs : s₀ ≤ s₁) {a m n c w τ : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m)
    (row : ∀ i s, ∑ k, ‖L.strength i k s‖ ≤ a) (col : ∀ k s, ∑ i, ‖L.strength i k s‖ ≤ a) (waves : ∀ i k, WaveSum (L.profile i k) m n) (c0 : 0 ≤ c) (hu : ∀ κ κ', ‖u κ - u κ'‖ ≤ c * ‖κ - κ'‖) (w0 : 0 ≤ w)
    (hw : ∀ i k κ κ', |(L.energy i κ - L.energy k κ) - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖) (hτ : ∀ s ∈ Icc s₀ s₁, |s| ≤ τ) : Sloped W s₀ s₁ ((s₁ - s₀) * (a * (m * (c + τ * w)))) := by
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ s₀ (left_mem_Icc.2 hs))
  have ent : ∀ (y : EuclideanSpace ℂ ι) i, ‖y i‖ ≤ ‖y‖ := fun y i => PiLp.norm_apply_le y i
  refine ⟨fun s hs κ i j => (ent (Lasers.amplitudes W κ j s) i).trans (hW.norm_amplitudes_le hH (W0 κ) j hs), fun s hs κ κ' i j => ?_, by have := sub_nonneg.2 hs; positivity⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * (c + τ * w) * ‖κ - κ'‖ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  -- the change of the rates
  have ch : ∀ s ∈ Icc s₀ s₁, ∀ i k, ‖L.rate u s κ i k - L.rate u s κ' i k‖ ≤ Q * ‖L.strength i k s‖ := fun s hs i k => by
    have e : L.rate u s κ i k - L.rate u s κ' i k = L.strength i k s * ((L.profile i k (u κ) - L.profile i k (u κ')) * ph (s * (L.energy i κ - L.energy k κ)) +
        L.profile i k (u κ') * (ph (s * (L.energy i κ - L.energy k κ)) - ph (s * (L.energy i κ' - L.energy k κ')))) := by simp only [Lasers.rate]; ring
    rw [e, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_ph, mul_one, norm_mul, hQ, mul_add, add_mul]
    obtain ⟨b1, b2⟩ := (waves i k).bounds
    refine add_le_add ((b2 _ _).trans ((mul_le_mul_of_nonneg_left (hu κ κ') m0).trans_eq (by ring))) ?_
    have h2 := norm_ph_sub_le (s * (L.energy i κ - L.energy k κ)) (s * (L.energy i κ' - L.energy k κ'))
    rw [← mul_sub, abs_mul] at h2
    calc _ ≤ m * (τ * (w * ‖κ - κ'‖)) := mul_le_mul (b1 _) (h2.trans (mul_le_mul (hτ s hs) (hw i k κ κ') (abs_nonneg _) τ0)) (norm_nonneg _) m0
      _ = _ := by ring
  have k := norm_le_of_turn_add (f := fun s => Lasers.amplitudes W κ j s - Lasers.amplitudes W κ' j s) (p := fun s => L.turnRate u s κ (Lasers.amplitudes W κ j s - Lasers.amplitudes W κ' j s))
    (e := fun s => L.turnRate u s κ (Lasers.amplitudes W κ' j s) - L.turnRate u s κ' (Lasers.amplitudes W κ' j s)) (c := Q * a) hs.1
    (((hW.continuousOn_amplitudes κ j).sub (hW.continuousOn_amplitudes κ' j)).mono (Icc_subset_Icc_right hs.2)) (by positivity) (fun r hr => by
      have hr' : r ∈ Ico s₀ s₁ := ⟨hr.1, hr.2.trans_le hs.2⟩
      refine ((hW.hasDeriv_amplitudes κ j hr').sub (hW.hasDeriv_amplitudes κ' j hr')).congr_deriv ?_
      ext i
      simp only [Lasers.turnRate, PiLp.sub_apply, PiLp.add_apply, mul_sub, Finset.sum_sub_distrib]
      ring) (fun r _ => Lasers.re_inner_turnRate hH u r κ _) fun r hr => by
      have hr' : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.le.trans hs.2⟩
      have b := (band_of_sums a0 (fun i => row i r) fun k => col k r).norm_le (q := fun i k => L.rate u r κ i k - L.rate u r κ' i k) (r := Q) (Lasers.amplitudes W κ' j r) (fun i k => by
        rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (ch r hr' i k) (norm_nonneg _)) Q0
      have e : L.turnRate u r κ (Lasers.amplitudes W κ' j r) - L.turnRate u r κ' (Lasers.amplitudes W κ' j r) = (-Complex.I) • vec fun i => ∑ k, (L.rate u r κ i k - L.rate u r κ' i k) * Lasers.amplitudes W κ' j r k := by
        ext i
        simp only [Lasers.turnRate, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine b.trans ?_
      have one := hW.norm_amplitudes_le hH (W0 κ') j hr'
      exact mul_le_of_le_one_right (mul_nonneg Q0 a0) one
  have z : Lasers.amplitudes W κ j s₀ - Lasers.amplitudes W κ' j s₀ = 0 := by ext i; simp [Lasers.amplitudes, W0]
  beta_reduce at k
  rw [z, norm_zero, zero_add] at k
  refine ((ent (Lasers.amplitudes W κ j s - Lasers.amplitudes W κ' j s) i).trans k).trans ?_
  calc _ ≤ (s₁ - s₀) * (Q * a) := mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)
    _ = _ := by rw [hQ]; ring

end PhyslibColdAtoms.Scattering
