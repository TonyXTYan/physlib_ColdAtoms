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
* `exists_square_beams` : square pulses with a Rabi frequency far below the recoil frequencies that still cost little.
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

/-- **Square pulses that are short and slow enough at once.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then four square pulses with the same Rabi frequency `Ω`
cost at most `ε` in all Gaussian beams that are wide enough, and `Ω` is at most the part `ε` of the recoil frequencies. -/
theorem exists_square_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ (E : PulseErrors) (Ω : ℝ) (hΩ : 0 < Ω), E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      (∀ m, 0 < m → m ≤ M.total → Ω ≤ ε * (M.ħ / (2 * m) * ‖p' - p‖ ^ 2)) ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∃ b₀ > (0 : ℝ), ∀ b > b₀, ((BraggBeams.gaussian (BraggLasers.square hΩ hΩ hΩ 0 0) M P₀ p p' b).sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ := by
  obtain ⟨s, hs⟩ : ∃ s, s = min (1 / 7) (ε / 500000) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ 1 / 7 := by rw [hs]; exact min_le_left _ _
  have s2 : s ≤ ε / 500000 := by rw [hs]; exact min_le_right _ _
  have s3 : s ^ 2 ≤ s := by nlinarith
  refine ⟨s ^ 2, by positivity, fun M P₀ p p' w hp hw hwq => ?_⟩
  have ħ0 := M.ħ_pos; have M0 := M.total_pos
  have pi0 := Real.pi_pos; have pi4 := Real.pi_lt_four
  obtain ⟨q, hq⟩ : ∃ q, q = ‖p' - p‖ := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact norm_pos_iff.2 (sub_ne_zero.2 hp.symm)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = M.ħ / (2 * M.total) * q ^ 2 := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = ν * s := ⟨_, rfl⟩
  have Ω0 : 0 < Ω := by rw [hΩ]; positivity
  have hT : 0 ≤ (BraggLasers.square Ω0 Ω0 Ω0 0 0).split₁.duration := PulseShape.duration_nonneg _
  have hV : 0 ≤ (Real.pi / Ω) ^ 2 := sq_nonneg _
  have doppler : |M.ħ * q * w / M.total| * Real.sqrt ((Real.pi / Ω) ^ 2) ≤ 8 * s := by
    rw [Real.sqrt_sq (by positivity), abs_of_nonneg (by positivity)]
    have h1 : M.ħ * q * w / M.total ≤ 2 * ν * s ^ 2 := by
      calc _ ≤ M.ħ * q * (s ^ 2 * q) / M.total := by gcongr; rwa [hq]
        _ = _ := by rw [hν]; field_simp
    calc _ ≤ 2 * ν * s ^ 2 * (4 / Ω) := by gcongr
      _ = _ := by rw [hΩ]; field_simp; ring
  refine ⟨.tight hT s0.le hV, Ω, Ω0, ?_, ?_, fun m m0 hm => ?_, fun {r₀} hr₀ => ?_⟩
  · rw [← hq]
    refine (tight_cost_le hT s0.le hV (by linarith) doppler).trans ?_
    linarith
  · change s ^ 2 ≤ ε; linarith
  · rw [← hq, hΩ, hν, mul_comm]
    gcongr
    linarith
  · obtain ⟨b₀, hb₀, fits⟩ := BraggBeams.exists_wide_enough_tight hT s0 hV (by linarith) (square_exact Ω0 0 0) le_rfl M P₀ p p' hw hr₀
    refine ⟨b₀, hb₀, fun b hb => ?_⟩
    have h := fits b hb
    rwa [show (BraggLasers.square Ω0 Ω0 Ω0 0 0).phase₁ + (BraggLasers.square Ω0 Ω0 Ω0 0 0).phase₂ = 0 from add_zero 0] at h

/-- The strength of a Gaussian beam is at most one. -/
lemma gaussian_le_one (κ₀ : Space3) (b : ℝ) (κ : Space3) : (BeamProfile.gaussian κ₀ b).strength κ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- **There are pulses that are gentle and short enough at once.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then four square pulses
in wide Gaussian beams cost at most `ε`, and send so few atoms astray that `K X ≤ ε`, for both atoms and any rungs. They are long against the inverse recoil frequencies and short against the
inverse Doppler shifts. -/
theorem exists_gentle_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ (E : PulseErrors) (X K : ℝ), 0 ≤ X ∧ X ≤ 1 ∧ K * X ≤ ε ∧ E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∃ B : BraggBeams, (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ : Type} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}, Function.Injective r₁ → Function.Injective r₂ → (∀ q, r₁ q ≠ 0 ∧ r₁ q ≠ 1) → (∀ q, r₂ q ≠ 0 ∧ r₂ q ≠ 1) →
          (B.flying₁ M P₀ p p' T₁).Careful r₁ 1 X K ∧ (B.flying₂ M P₀ p p' T₂).Careful r₂ 1 X K := by
  obtain ⟨θ₀, hθ, h⟩ := exists_square_beams (ε := min (ε / 8) (1 / 2)) (by positivity)
  have e1 := min_le_left (ε / 8) (1 / 2 : ℝ)
  have e2 := min_le_right (ε / 8) (1 / 2 : ℝ)
  have e0 : 0 < min (ε / 8) (1 / 2 : ℝ) := by positivity
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, Ω, Ω0, cost, mis, slow, fits⟩ := h M P₀ hp hw hwq
  have ħ0 := M.ħ_pos; have M1 := M.m₁_pos; have M2 := M.m₂_pos
  have pi0 := Real.pi_pos; have pi4 := Real.pi_lt_four
  have q0 : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp.symm)
  refine ⟨E, 2 * min (ε / 8) (1 / 2), 4, by positivity, by linarith, by linarith, by linarith, by linarith, fun {r₀} hr₀ => ?_⟩
  obtain ⟨b₀, hb₀, fits⟩ := fits hr₀
  refine ⟨_, fits (b₀ + 1) (by linarith), fun T₁ T₂ ρ₁ ρ₂ r₁ r₂ i₁ i₂ n₁ n₂ => ?_⟩
  have t1 : 0 ≤ Real.pi / Ω := by positivity
  have t2 : 0 ≤ Real.pi / (2 * Ω) := by positivity
  have A1 : Ω * (Real.pi / Ω) ≤ Real.pi := by rw [mul_div_cancel₀ _ Ω0.ne']
  have A2 : Ω * (Real.pi / (2 * Ω)) ≤ Real.pi := by
    rw [show Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 by field_simp]; linarith
  have spill_le : ∀ {m T : ℝ}, 0 < m → m ≤ M.total → ∀ hT : 0 ≤ T, Ω * T ≤ Real.pi →
      spill (PulseShape.square Ω0.le hT) 1 (M.ħ / (2 * m) * ‖p' - p‖ ^ 2) Ω 0 ≤ 2 * min (ε / 8) (1 / 2) := fun {m T} m0 hm hT hA => by
    have h2 : 0 < M.ħ / (2 * m) * ‖p' - p‖ ^ 2 := by positivity
    refine (spill_square_le Ω0 hT h2 hA).trans ?_
    rw [div_le_iff₀ h2]
    linarith [slow m m0 hm]
  have long : ∀ {T : ℝ}, Ω * T ≤ Real.pi → 1 * (Ω * T) ≤ 4 := fun h => by linarith
  have l₁ : M.m₁ ≤ M.total := by unfold TwoMasses.total; linarith
  have l₂ : M.m₂ ≤ M.total := by unfold TwoMasses.total; linarith
  constructor
  · refine ⟨i₁, n₁, gaussian_le_one _ _, gaussian_le_one _ _, ⟨Ω, 0, gentle_square Ω0 t1, ?_, long A1⟩, ⟨Ω, 0, gentle_square Ω0 t2, ?_, long A2⟩⟩
    · rw [flying₁_recoil]; exact spill_le M1 l₁ t1 A1
    · rw [flying₁_recoil]; exact spill_le M1 l₁ t2 A2
  · refine ⟨i₂, n₂, gaussian_le_one _ _, gaussian_le_one _ _, ⟨Ω, 0, gentle_square Ω0 t1, ?_, long A1⟩, ⟨Ω, 0, gentle_square Ω0 t2, ?_, long A2⟩⟩
    · rw [flying₂_recoil]; exact spill_le M2 l₂ t1 A1
    · rw [flying₂_recoil]; exact spill_le M2 l₂ t2 A2

end PhyslibColdAtoms.Scattering
