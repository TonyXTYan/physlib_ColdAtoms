/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LightAtom
import PhyslibColdAtoms.Scattering.ForcedBell

/-!
# `S > 2√2 - δ` for atoms with an excited state that emits photons, and a force between them

## Overview

`SquareBell` starts from laser pulses that couple momentum states of the atoms directly. Real pulses do this over an excited state. This file starts from the equation of motion of whole atoms, with an excited state in each momentum state, in the
two light beams of each pulse. The excited atoms may emit photons, and the detectors may count these atoms like the others. The two atoms
act on each other all the time.

## Key results

* `SixTail.light_two_gaussian_chsh_square` : **two Gaussian atoms with excited states reach `S > 2√2 - δ`**.

## Hypotheses

Those of `SquareBell` and `LightAtom`: classical light in the rotating-wave approximation with frequencies above the resonance, emission as a coupling of finitely many states during the times that `InTime` gives around the pulses, and one pair per trial. The force between the atoms during and between the pulses is bounded, and square-integrable in the distance vector (`PairForce`). `LightBeamsExist` shows that light with all the bounds that the theorem asks for exists.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace SixTail

variable {L : LongTail} {D R κ₀ : ℝ} (H : SixTail L D R κ₀)
include H

/-- **Two Gaussian atoms with excited states reach `S > 2√2 - δ`.** Each pulse is made of two beams of light, `D` above the resonance. They couple the atom to an excited state in each of any number of momentum states. The excited states may go
on to any other states at the rates `β₁` and `β₂`, for instance by the emission of photons into a quantum field, as in `atomInField`. The pulses are off by `LightAtom.off`, which falls to zero for a large detuning and gentle pulses in wide beams.
When the square of what both atoms are off by is at most `δ/72`, long enough flights have `S > 2√2 - δ`. `W` is a force between the atoms that acts at all times, during the pulses and between them, and may depend on their states. `e` are the counts that pairs in other states add to the four outcomes, in whatever way: the detectors don't see whether an atom has emitted
a photon. The cost of the pulse shapes on the two states has to be at most `ε₀`, as in `swept_two_gaussian_chsh_square`. -/
theorem light_two_gaussian_chsh_square (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → 2 * w < ‖k • (n' : Space3) - k • (n : Space3)‖ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' → (x₁ ≠ x₂ → w < k) →
      ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ B : BraggBeams,
        (B.sequence M).Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
          {ℓ₁ : LightAtom (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁) r₁ m₁} {ℓ₂ : LightAtom (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂) r₂ m₂}
          {C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ}, (ℓ₁.off w₁ w₁' V₁ β₁ Y₁ + ℓ₂.off w₂ w₂' V₂ β₂ Y₂) ^ 2 ≤ δ / 72 →
        ∀ (c₁ : ℓ₁.Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
          (c₂ : ℓ₂.Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂),
        ∀ {σ ρ₀ ρ' : ℝ}, B.lasers.mirror₁.duration ≤ σ → B.lasers.mirror₂.duration ≤ σ → ρ₀ ≤ B.lasers.mirror₁.duration + T₁ → ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
          B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ' → B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ' →
        ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop → ∀ {Φ : ℕ → Space3 → Space3 → ℂ}, (∀ m, IsWaveOfPair M (t m) (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos (t m)
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (Φ m)) →
        ∀ (W : PairForce (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) (Fin 2 ⊕ (ρ₂ ⊕ ε₂))) {a c b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ (ρ₁ ⊕ ε₁)) × (Fin 2 ⊕ (ρ₂ ⊕ ε₂)) → Packet (Both Space3 Space3)},
          (∀ φ₁ φ₂ m, c₁.lasers.ForcedFlight c₂.lasers W () () (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (c φ₁ φ₂ m) (b φ₁ φ₂ m)) →
          (∀ φ₁ φ₂ m i, a φ₁ φ₂ m 0 (rung₂ i) =ᵐ[volume] fun κ =>
            ph (t m * (![0, (B.flying₁ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₁).freq] i.1 +
              ![0, (B.flying₂ M (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) T₂).freq] i.2)) *
            nearSelected (k • (n : Space3)) (k • (n' : Space3)) (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η)) (Φ m) i κ) →
          (∀ φ₁ φ₂ m j, (∀ i, j ≠ rung₂ i) → a φ₁ φ₂ m 0 j = 0) →
          ∀ᶠ m in atTop, ∀ e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ, (∀ φ₁ φ₂ i j, 0 ≤ e φ₁ φ₂ i j) → (∀ φ₁ φ₂, total (e φ₁ φ₂) ≤ otherPairs (b φ₁ φ₂ m ρ')) → 2 * √2 - δ <
            countCHSH (fun φ₁ φ₂ i j => countIn (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) (b φ₁ φ₂ m ρ' (rung₂ (i, j))) + e φ₁ φ₂ i j)
              α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.motion_two_gaussian_chsh_cheap h0 ha (show 0 < δ / 7200 by positivity)
  refine ⟨ε₀, hε₀, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hw2 hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 hl hlt E hE hE' χ hr₀ T₁ T₂ hT
  refine ⟨min η₀ (‖k • (n' : Space3) - k • (n : Space3)‖ / 2 - w), lt_min hη₀ (by linarith), fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h4 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have narrow : 2 * (w + η) ≤ ‖k • (n' : Space3) - k • (n : Space3)‖ := by linarith [hη.2.le.trans (min_le_right _ _)]
  refine ⟨α, fun B hB ρ₁ ρ₂ ε₁ ε₂ _ _ _ _ _ _ _ _ r₁ r₂ m₁ m₂ ℓ₁ ℓ₂ C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ off c₁ c₂ σ ρ₀ ρ' g₁ g₂ j₁ j₂ g₃ g₄ t ht Φ hΦ W a c b fly start empty => ?_⟩
  have pw := isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂
  have hp : k • (n : Space3) ≠ k • (n' : Space3) := fun h => hnn (Subtype.ext (smul_right_injective Space3 hk.1.ne' h))
  have cF : Continuous fun P => (pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P) := pw.cont_toLp
  have F2 : Integrable fun P => ‖(pw.memLp P).toLp (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P)‖ ^ 2 := by simpa only [norm_toLp_sq] using pw.sq
  obtain ⟨G, hG⟩ := LongTail.exists_isFinal H.core_lt H.tail_le M cF
  have beam := fun κ => (⟨c₁.mirror_le κ, c₁.split_le κ, c₂.mirror_le κ, c₂.split_le κ⟩ : _ ∧ _ ∧ _ ∧ _)
  have rc := recoil_pos B M (P₀ := q₁ + q₂) (T₁ := T₁) (T₂ := T₂) hp
  have d₁ : ℓ₁.Careful ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ := ⟨c₁, rc.1, by rintro _ ⟨κ, hκ, rfl⟩; exact (window_detuning B M (T₁ := T₁) (T₂ := T₂) narrow hκ).1⟩
  have d₂ : ℓ₂.Careful ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) C w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ := ⟨c₂, rc.2, by rintro _ ⟨κ, hκ, rfl⟩; exact (window_detuning B M (T₁ := T₁) (T₂ := T₂) narrow hκ).2⟩
  have N : c₁.lasers.Near c₂.lasers (bothIn (M.selected (Metric.ball (q₁ + q₂) w) (Metric.ball 0 η))) σ ρ₀ ρ' _ := LightAtom.near d₁ d₂ (σ := σ) (ρ₀ := ρ₀) (ρ' := ρ') ⟨hp, fun h => hp (neg_injective h), beam, g₁, g₂, j₁, j₂, g₃, g₄⟩
    fun κ hκ => ⟨⟨κ, hκ, rfl⟩, κ, hκ, rfl⟩
  exact LongTail.forced_square_chsh_all H.core_lt H.tail_le M cF F2 hG B (q₁ + q₂) hp (add_nonneg d₁.off_nonneg d₂.off_nonneg) W (FlyingAtom.c_pos _) ℓ₁.kinetic₁_energies ℓ₂.kinetic₁_energies beam hδ hδ' off g₁ g₂ j₁ j₂ g₃ g₄ N held ht hΦ
    (hα B hB beam g₁ g₂ j₁ j₂ g₃ g₄ ht hΦ) fly start empty

end SixTail

end PhyslibColdAtoms.Scattering
