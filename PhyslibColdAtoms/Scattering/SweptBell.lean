/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderBell
import PhyslibColdAtoms.Scattering.SweptFlight

/-!
# `S > 2√2 - δ` with laser frequencies that change during a pulse

## Overview

The laser phase of each pulse wanders by `ϑ` while the pulse is on, in another way from trial to trial. With the Rabi frequency `Ω` of the pulse and beams of at most the relative strength `C`, the amplitudes of a
pair change by at most the part `4 C ∫ Ω|ϑ|`, and `S` by at most `32 C ∫ Ω|ϑ|`. So `S` stays near `2√2` when this is small.

For a pulse of the area `K` and the duration `d`, `C ∫ Ω|ϑ|` is at most `K N d/4` when the frequency is off by at most `N` (`Wander.ofFrequency_within`), and at most `K |r| d²/24` for a linear sweep through the right
frequency at the rate `r` (`wanderArea_sweep_le`).

## Key results

* `SixTail.swept_two_gaussian_chsh_near_max` : **two Gaussian atoms reach `S > 2√2 - δ` also with laser phases that wander**, for `S` from the mean counts over all wanders.

## Hypotheses

Those of `LadderBell` without the constant laser frequency during a pulse. The wander is the same for all atoms in a beam. A phase that differs a lot from trial to trial, but not
within a pulse, isn't covered here. The bound is of first order in the wander, so it is far from the best for a sweep. The counts have to be measurable functions of the wander, so that they have a mean.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms reach `2√2` also when the laser frequencies change during the pulses.** For any `δ > 0` there is a bound `ε₀` that depends only on `δ`. The pulses cost little and are gentle, as in
`ladder_two_gaussian_chsh_near_max`. The area `∫ Ω|ϑ|` of each pulse with the wander `ϑ` of its phase is at most `Y`, and `C Y` is at most `ε₀` for beams of the relative strength `C`. The wander `W` may differ
from trial to trial (`ω`), and `S` comes from the mean counts. Lasers with a fixed sweep are the case of a single `ω`. -/
theorem swept_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {C X K Y : ℝ}, 0 ≤ X → X ≤ 1 → K * X ≤ ε₀ → C * Y ≤ ε₀ →
          (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).Careful r₁ C X K → (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).Careful r₂ C X K →
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {W : ℝ → ℝ → ℕ → Ω → Wander},
          (∀ φ₁ φ₂ m ω, (W φ₁ φ₂ m ω).Within (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) Y) →
        ∀ {a b : ℝ → ℝ → ℕ → Ω → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m ω, SweptFlight (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₁ r₂
            (W φ₁ φ₂ m ω) (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m ω) (b φ₁ φ₂ m ω)) →
          (∀ φ₁ φ₂ m ω i, a φ₁ φ₂ m ω 0 (rung₂ i) =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          (∀ φ₁ φ₂ m ω j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m ω 0 j = 0) →
          (∀ φ₁ φ₂ m i j, AEStronglyMeasurable (fun ω => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j)))) ν) →
          ∀ᶠ m in atTop, 2 * Real.sqrt 2 - δ <
            countCHSH (fun φ₁ φ₂ i j => ∫ ω, countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ω ρ' (rung₂ (i, j))) ∂ν)
              α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₁, hε₁, k₀, hk₀, h1⟩ := H.ladder_two_gaussian_chsh_stable h0 ha hδ
  refine ⟨ε₁ / 4, by positivity, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h2⟩ := h1 k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hw2 hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h3⟩ := h2 hl hlt E (hE.trans (by linarith)) (hE'.trans (by linarith)) χ hr₀ T₁ T₂ hT
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨α, h4⟩ := h3 η hη
  refine ⟨α, fun B hB ρ₁ ρ₂ _ _ _ _ r₁ r₂ C X K Y X0 X1 hKX hCY c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ Ω _ ν _ W hW a b fly start empty meas => ?_⟩
  have T0 : 0 ≤ σ := B.lasers.mirror₁.duration_nonneg.trans g₁
  have R0 : ρ₀ ≤ ρ' := by linarith [B.lasers.split₁.duration_nonneg]
  have mD := measurableSet_bothIn (measurableSet_selected M (measurableSet_ball (x := q₁ + q₂) (ε := w)) (measurableSet_ball (x := (0 : Space3)) (ε := η)))
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure ν
  have same : ∀ φ₁ φ₂ m ω, a φ₁ φ₂ m ω 0 = a φ₁ φ₂ m ω₀ 0 := fun φ₁ φ₂ m ω => funext fun j => by
    by_cases hj : ∀ i, j ≠ rung₂ i
    · rw [empty φ₁ φ₂ m ω j hj, empty φ₁ φ₂ m ω₀ j hj]
    · push Not at hj
      obtain ⟨i, rfl⟩ := hj
      exact Lp.ext ((start φ₁ φ₂ m ω i).trans (start φ₁ φ₂ m ω₀ i).symm)
  choose a' b' fly' first using fun φ₁ φ₂ m => exists_ladderFlight c₁ c₂ (t m) T0 R0 φ₁ φ₂ (a φ₁ φ₂ m ω₀ 0)
  have C0 : 0 ≤ C := (B.mirror₁.nonneg 0).trans (c₁.mirror_le 0)
  have Y0 : 0 ≤ Y := le_trans (intervalIntegral.integral_nonneg (by change (0 : ℝ) ≤ 0 + B.lasers.mirror₁.duration; linarith [B.lasers.mirror₁.duration_nonneg]) fun s _ => mul_nonneg (B.lasers.mirror₁.nonneg _) (abs_nonneg _)) (hW 0 0 0 ω₀).mirror₁_le
  filter_upwards [h4 B hB (y := 4 * (C * Y)) X0 X1 (hKX.trans (by linarith)) (by positivity) (by linarith) c₁ c₂ g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ fly' (fun φ₁ φ₂ m i => by rw [first]; exact start φ₁ φ₂ m ω₀ i)
    (fun φ₁ φ₂ m j hj => by rw [first]; exact empty φ₁ φ₂ m ω₀ j hj)] with m hm
  refine hm ν (fun φ₁ φ₂ ω i => b φ₁ φ₂ m ω ρ' (rung₂ i)) (fun φ₁ φ₂ ω => ?_) fun φ₁ φ₂ i j => meas φ₁ φ₂ m i j
  exact (sizeOf₂_two_le (b φ₁ φ₂ m ω ρ' - b' φ₁ φ₂ m ρ')).trans
    ((fly φ₁ φ₂ m ω).sizeOf₂_sub_le c₁ c₂ (hW φ₁ φ₂ m ω) T0 R0 (fly' φ₁ φ₂ m) ((same φ₁ φ₂ m ω).trans (first φ₁ φ₂ m).symm))

end SixTail

end PhyslibColdAtoms.Scattering
