/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderBell

/-!
# Pulses that are gentle and short enough at once

## Overview

A pulse must be long against the inverse recoil frequency, or it sends atoms to the wrong rungs. It must be short against the inverse Doppler shifts, or it misses atoms. Both are possible when the momenta
of the pairs spread over a small part of the momentum `‖p' - p‖` that the lasers give. This file proves it with square pulses in wide Gaussian beams.

## Key results

* `spill_square_le` : a square pulse with the Rabi frequency `Ω` and an area of at most `π` sends at most the amplitude `2Ω/ν` astray.
* `exists_gentle_beams` : **for any `ε` there are pulses that cost at most `ε` and send at most `ε` astray**, for a window with a radius of at most a part `θ₀(ε)` of `‖p' - p‖`, for any masses.
  With them `SixTail.ladder_two_gaussian_chsh_near_max` gives `S > 2√2 - δ`.

## Hypotheses

The part `θ₀` in the proof is tiny. It shows that such pulses exist, and isn't a design for an experiment.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-! ## A. Square pulses -/

/-- The mean square duration of a square pulse. -/
lemma meanSquare_square_le {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 < T) : (PulseShape.square hΩ.le hT.le).meanSquare ≤ T ^ 2 := by
  have a : (PulseShape.square hΩ.le hT.le).area = Ω * T := PulseShape.area_square hΩ hT.le
  refine (PulseShape.meanSquare_le _ (by rw [a]; positivity) 0).trans ?_
  rw [a, div_le_iff₀ (by positivity)]
  have e : (∫ t in (0 : ℝ)..(PulseShape.square hΩ.le hT.le).duration, (t - 0) ^ 2 * (PulseShape.square hΩ.le hT.le).strength t) = T ^ 3 / 3 * Ω := by
    change (∫ t in (0 : ℝ)..T, (t - 0) ^ 2 * Ω) = _
    simp only [sub_zero]
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  rw [e]
  have : 0 < T ^ 3 * Ω := by positivity
  linarith [show T ^ 2 * (Ω * T) = T ^ 3 * Ω by ring]

/-- A square pulse is gentle, apart from its two ends. -/
lemma gentle_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) : Gentle (PulseShape.square hΩ.le hT) Ω 0 :=
  ⟨⟨fun _ => 0, fun t => hasDerivAt_const t Ω, fun _ _ => by simp⟩, fun _ _ => le_rfl⟩

/-- **A square pulse with an area of at most `π` sends at most `2Ω/ν` astray**, for a wrong step that is detuned by `ν`. -/
lemma spill_square_le {Ω T ν : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (hν : 0 < ν) (h : Ω * T ≤ Real.pi) : spill (PulseShape.square hΩ.le hT) 1 ν Ω 0 ≤ 2 * Ω / ν := by
  unfold spill
  refine div_le_div_of_nonneg_right ?_ hν.le
  change 1 * (Ω + T * (0 / 2 + Ω ^ 2 * 1 / 4)) ≤ 2 * Ω
  have := mul_le_mul_of_nonneg_left (h.trans Real.pi_lt_four.le) hΩ.le
  linarith [show Ω * (Ω * T) = T * Ω ^ 2 by ring]

/-! ## B. Four of them, in Gaussian beams -/

lemma square_exact {Ω : ℝ} (hΩ : 0 < Ω) (χ₁ χ₂ : ℝ) : BraggBeams.Exact (BraggLasers.square hΩ hΩ hΩ χ₁ χ₂) ((Real.pi / Ω) ^ 2) := by
  have p := Real.pi_pos
  refine ⟨rfl, (PulseShape.area_square hΩ _).trans (by field_simp), (PulseShape.area_square hΩ _).trans (by field_simp), (PulseShape.area_square hΩ _).trans (by field_simp), ?_,
    meanSquare_square_le hΩ (by positivity), meanSquare_square_le hΩ (by positivity)⟩
  refine (meanSquare_square_le hΩ (T := Real.pi / (2 * Ω)) (by positivity)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact div_le_div_of_nonneg_left p.le hΩ (by linarith)

/-- What errors of the areas of at most `s` and mean square durations of at most `V` cost, when the Doppler shift `D` is small against the durations. -/
lemma tight_cost_le {T s V D : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hV : 0 ≤ V) (hs1 : s ≤ 1) (h : |D| * Real.sqrt V ≤ 8 * s) : (PulseErrors.tight hT hs hV).cost D ≤ 500000 * s ^ 2 := by
  have u0 : 0 ≤ |D| * Real.sqrt V := by positivity
  have e : D ^ 2 * V = (|D| * Real.sqrt V) ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hV]
  have h2 : D ^ 2 * V ≤ 64 * s := by
    rw [e]
    calc _ ≤ (8 * s) ^ 2 := pow_le_pow_left₀ u0 h 2
      _ = 64 * (s * s) := by ring
      _ ≤ 64 * (1 * s) := by gcongr
      _ = _ := by ring
  have h2' : 0 ≤ D ^ 2 * V := by positivity
  simp only [PulseErrors.cost, PulseErrors.tight, PulseErrors.ofDurations]
  have k1 : (s / 2 + |D| * (5 / 4 * Real.sqrt V)) ^ 2 ≤ (21 / 2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have k2 : (s + D ^ 2 * (3 / 2 * V)) ^ 2 ≤ (97 * s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith [sq_nonneg s]

/-- **There are pulses that are gentle and short enough at once.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then four square pulses
in wide Gaussian beams cost at most `ε`, and send so few atoms astray that `K X ≤ ε`, for both atoms and any rungs. They are long against the inverse recoil frequencies and short against the
inverse Doppler shifts. -/
theorem exists_gentle_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ (E : PulseErrors) (X K : ℝ), 0 ≤ X ∧ X ≤ 1 ∧ K * X ≤ ε ∧ E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ : Type} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}, Function.Injective r₁ → Function.Injective r₂ → (∀ q, r₁ q ≠ 0 ∧ r₁ q ≠ 1) → (∀ q, r₂ q ≠ 0 ∧ r₂ q ≠ 1) →
          (B.flying₁ M P₀ p p' T₁).Careful r₁ 1 X K ∧ (B.flying₂ M P₀ p p' T₂).Careful r₂ 1 X K := by
  obtain ⟨s, hs⟩ : ∃ s, s = min (1 / 7) (ε / 500000) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ 1 / 7 := by rw [hs]; exact min_le_left _ _
  have s2 : s ≤ ε / 500000 := by rw [hs]; exact min_le_right _ _
  have s3 : s ^ 2 ≤ s := by nlinarith
  refine ⟨s ^ 2, by positivity, fun M P₀ p p' w hp hw hwq => ?_⟩
  have ħ0 := M.ħ_pos; have M1 := M.m₁_pos; have M2 := M.m₂_pos; have M0 := M.total_pos
  have pi0 := Real.pi_pos; have pi4 := Real.pi_lt_four
  obtain ⟨q, hq⟩ : ∃ q, q = ‖p' - p‖ := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact norm_pos_iff.2 (sub_ne_zero.2 hp.symm)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = M.ħ / (2 * M.total) * q ^ 2 := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = ν * s := ⟨_, rfl⟩
  have Ω0 : 0 < Ω := by rw [hΩ]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = BraggLasers.square Ω0 Ω0 Ω0 0 0 := ⟨_, rfl⟩
  have hT : 0 ≤ B₀.split₁.duration := B₀.split₁.duration_nonneg
  have hV : 0 ≤ (Real.pi / Ω) ^ 2 := sq_nonneg _
  have doppler : |M.ħ * q * w / M.total| * Real.sqrt ((Real.pi / Ω) ^ 2) ≤ 8 * s := by
    rw [Real.sqrt_sq (by positivity), abs_of_nonneg (by positivity)]
    have h1 : M.ħ * q * w / M.total ≤ 2 * ν * s ^ 2 := by
      calc _ ≤ M.ħ * q * (s ^ 2 * q) / M.total := by gcongr; rwa [hq]
        _ = _ := by rw [hν]; field_simp
    calc _ ≤ 2 * ν * s ^ 2 * (4 / Ω) := by gcongr
      _ = _ := by rw [hΩ]; field_simp; ring
  refine ⟨.tight hT s0.le hV, 2 * s, 4, by positivity, by linarith, by linarith, ?_, ?_, fun {r₀} hr₀ => ?_⟩
  · rw [← hq]
    refine (tight_cost_le hT s0.le hV (by linarith) doppler).trans ?_
    linarith
  · change s ^ 2 ≤ ε; linarith
  · have ex : BraggBeams.Exact B₀ ((Real.pi / Ω) ^ 2) := by rw [hB₀]; exact square_exact Ω0 0 0
    obtain ⟨b₀, hb₀, fits⟩ := BraggBeams.exists_wide_enough_tight hT s0 hV (by linarith) ex le_rfl M P₀ p p' hw hr₀
    have one : ∀ κ₀ κ, (BeamProfile.gaussian κ₀ (b₀ + 1)).strength κ ≤ 1 := fun κ₀ κ => Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    refine ⟨BraggBeams.gaussian B₀ M P₀ p p' (b₀ + 1), ?_, fun T₁ T₂ ρ₁ ρ₂ r₁ r₂ i₁ i₂ n₁ n₂ => ?_⟩
    · have h := fits (b₀ + 1) (by linarith)
      rwa [show B₀.phase₁ + B₀.phase₂ = 0 from by rw [hB₀]; exact add_zero 0] at h
    · have slow : ∀ {m : ℝ}, 0 < m → m ≤ M.total → 0 < M.ħ / (2 * m) * ‖p' - p‖ ^ 2 ∧ 2 * Ω / (M.ħ / (2 * m) * ‖p' - p‖ ^ 2) ≤ 2 * s := fun {m} m0 hm => by
        rw [← hq]
        have h1 : ν ≤ M.ħ / (2 * m) * q ^ 2 := by rw [hν]; gcongr
        have h2 : 0 < M.ħ / (2 * m) * q ^ 2 := by positivity
        refine ⟨h2, ?_⟩
        rw [div_le_iff₀ h2, hΩ]
        have := mul_le_mul_of_nonneg_left h1 s0.le
        linarith
      obtain ⟨a₁, a₂⟩ := slow M1 (by unfold TwoMasses.total; linarith)
      obtain ⟨b₁, b₂⟩ := slow M2 (by unfold TwoMasses.total; linarith)
      have t1 : 0 ≤ Real.pi / Ω := by positivity
      have t2 : 0 ≤ Real.pi / (2 * Ω) := by positivity
      have A1 : Ω * (Real.pi / Ω) ≤ Real.pi := by rw [mul_div_cancel₀ _ Ω0.ne']
      have A2 : Ω * (Real.pi / (2 * Ω)) ≤ Real.pi := by
        rw [show Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 by field_simp]; linarith
      constructor
      · refine ⟨i₁, n₁, one _, one _, ⟨Ω, 0, ?_, ?_, ?_⟩, ⟨Ω, 0, ?_, ?_, ?_⟩⟩
        · change Gentle B₀.mirror₁ Ω 0; rw [hB₀]; exact gentle_square Ω0 t1
        · change spill B₀.mirror₁ 1 _ Ω 0 ≤ _; rw [hB₀, flying₁_recoil]; exact (spill_square_le Ω0 t1 a₁ A1).trans a₂
        · change 1 * (Ω * B₀.mirror₁.duration) ≤ 4; rw [hB₀, one_mul]; exact A1.trans pi4.le
        · change Gentle B₀.split₁ Ω 0; rw [hB₀]; exact gentle_square Ω0 t2
        · change spill B₀.split₁ 1 _ Ω 0 ≤ _; rw [hB₀, flying₁_recoil]; exact (spill_square_le Ω0 t2 a₁ A2).trans a₂
        · change 1 * (Ω * B₀.split₁.duration) ≤ 4; rw [hB₀, one_mul]; exact A2.trans pi4.le
      · refine ⟨i₂, n₂, one _, one _, ⟨Ω, 0, ?_, ?_, ?_⟩, ⟨Ω, 0, ?_, ?_, ?_⟩⟩
        · change Gentle B₀.mirror₂ Ω 0; rw [hB₀]; exact gentle_square Ω0 t1
        · change spill B₀.mirror₂ 1 _ Ω 0 ≤ _; rw [hB₀, flying₂_recoil]; exact (spill_square_le Ω0 t1 b₁ A1).trans b₂
        · change 1 * (Ω * B₀.mirror₂.duration) ≤ 4; rw [hB₀, one_mul]; exact A1.trans pi4.le
        · change Gentle B₀.split₂ Ω 0; rw [hB₀]; exact gentle_square Ω0 t2
        · change spill B₀.split₂ 1 _ Ω 0 ≤ _; rw [hB₀, flying₂_recoil]; exact (spill_square_le Ω0 t2 b₁ A2).trans b₂
        · change 1 * (Ω * B₀.split₂.duration) ≤ 4; rw [hB₀, one_mul]; exact A2.trans pi4.le

end PhyslibColdAtoms.Scattering
