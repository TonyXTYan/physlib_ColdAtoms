/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WholeAtom
import PhyslibColdAtoms.Scattering.LightBeamsExist

/-!
# Whole light that is good enough exists

## Overview

`SixTail.whole_light_trials_two_gaussian_chsh_square` takes the light of the beams without the rotating-wave approximation. It asks that the steps far from the resonance join states far enough apart in energy. This file shows that there is such light for two atoms, each with any finite number of further levels.

## Key results

* `exists_whole_light_beams` : **for any `ε` there are pulses that cost at most `ε`, made of light that is off by at most `ε` with all of its electric field**.

## Hypotheses

As for `exists_light_beams` and `LightAtom.InField.exists_frequency`. The frequency of the light has no upper bound here, and the momentum of a photon doesn't grow with it.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-- **Whole light that is good enough exists.** The first part is that of `exists_light_beams`: for any `ε > 0` and a window that is narrow enough there are pulses in Gaussian beams that cost at most `ε`, made of light from which the atoms also emit photons. Each atom may have any finite number of further
levels, `level₁` and `level₂`, that it reaches only over steps far from the resonance. Then from some frequency on the light is off by at most `ε` with its whole electric field: `LightAtom.InField.whole_mirror` and `LightAtom.InField.whole_split` give the lasers of these atoms. -/
theorem exists_whole_light_beams {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > (0 : ℝ), ∀ (M : TwoMasses) (P₀ : Space3) {p p' : Space3} {w : ℝ}, p ≠ p' → 0 < w → w ≤ θ₀ * ‖p' - p‖ →
    ∃ E : PulseErrors, E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → ∀ (η : ℝ) (photon₁ photon₂ : Space3) (red₁ red₂ : Bool) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] (M₁ : FieldModes K₁) (M₂ : FieldModes K₂), ∃ B : BraggBeams, B.IsGaussian M P₀ p p' ∧ B.Uniform ∧ (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
        ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂] [Fintype Γ₁] [Fintype Γ₂] [Fintype J₁] [Fintype J₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
          (level₁ : J₁ → Level K₁ N₁) (level₂ : J₂ → Level K₂ N₂) (out₁ : ∀ f, (level₁ f).block ≠ 0) (out₂ : ∀ f, (level₂ f).block ≠ 0),
          Rungs r₁ (fun b => some (x₁ b)) → Rungs r₂ (fun b => some (x₂ b)) → Function.Injective γ₁ → Function.Injective γ₂ → Function.Injective level₁ → Function.Injective level₂ →
          ∃ (ℓ₁ : LightAtom (B.flying₁ M P₀ p p' T₁) r₁ (dressedRung (Γ := Γ₁) (K := K₁) (N := N₁) x₁)) (ℓ₂ : LightAtom (B.flying₂ M P₀ p p' T₂) r₂ (dressedRung (Γ := Γ₂) (K := K₂) (N := N₂) x₂)) (w₁ V₁ Y w₂ V₂ ω₀ : ℝ),
            ℓ₁.InField M₁ γ₁ photon₁ ∧ ℓ₂.InField M₂ γ₂ photon₂ ∧ (ℓ₁.mirror.D < 0 ↔ red₁ = true) ∧ (ℓ₂.mirror.D < 0 ↔ red₂ = true) ∧ ∀ ω₁ ≥ ω₀, ∀ ω₂ ≥ ω₀, (ℓ₁.whole level₁ M₁ ω₁).Even ∧ (ℓ₂.whole level₂ M₂ ω₂).Even ∧
              (ℓ₁.whole level₁ M₁ ω₁).Beams ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₁ 0 V₁ M₁.rate Y 1 1 ∧
              (ℓ₂.whole level₂ M₂ ω₂).Beams ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) 1 w₂ 0 V₂ M₂.rate Y 1 1 ∧
              ∃ a₁ G₁ a₂ G₂ : ℝ, (ℓ₁.wholeCounter γ₁ level₁ M₁ ω₁ out₁).Fast ((fun κ => κ.fst) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₁ G₁ ∧
                (ℓ₂.wholeCounter γ₂ level₂ M₂ ω₂ out₂).Fast ((fun κ => κ.snd) '' bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) a₂ G₂ ∧
                LightAtom.Counter.off (ℓ₁.whole level₁ M₁ ω₁) w₁ 0 V₁ M₁.rate Y a₁ G₁ + LightAtom.Counter.off (ℓ₂.whole level₂ M₂ ω₂) w₂ 0 V₂ M₂.rate Y a₂ G₂ ≤ ε := by
  obtain ⟨θ₀, hθ, h⟩ := exists_light_beams (ε := ε / 2) (by positivity)
  refine ⟨θ₀, hθ, fun M P₀ p p' w hp hw hwq => ?_⟩
  obtain ⟨E, cost, mis, h⟩ := h M P₀ hp hw hwq
  refine ⟨E, by linarith, by linarith, fun {r₀} hr₀ η photon₁ photon₂ red₁ red₂ K₁ K₂ _ _ _ _ M₁ M₂ => ?_⟩
  obtain ⟨B, gB, uB, fits, h⟩ := h hr₀ η photon₁ photon₂ red₁ red₂ M₁ M₂
  refine ⟨B, gB, uB, fits, fun T₁ T₂ ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ _ _ _ _ _ _ _ _ r₁ r₂ x₁ x₂ γ₁ γ₂ N₁ N₂ level₁ level₂ out₁ out₂ R₁ R₂ inj₁ inj₂ il₁ il₂ => ?_⟩
  obtain ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, e₁, e₂, d₁, d₂, c₁, c₂, small⟩ := h T₁ T₂ N₁ N₂ R₁ R₂ inj₁ inj₂
  obtain ⟨o₁, k₁⟩ := e₁.exists_frequency (z := ε / 4) c₁ (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).1) inj₁ il₁ out₁ (by positivity)
  obtain ⟨o₂, k₂⟩ := e₂.exists_frequency (z := ε / 4) c₂ (by rintro _ ⟨κ, hκ, rfl⟩; exact (M.norm_selected_le hκ).2) inj₂ il₂ out₂ (by positivity)
  refine ⟨ℓ₁, ℓ₂, w₁, V₁, Y, w₂, V₂, max o₁ o₂, e₁, e₂, d₁, d₂, fun ω₁ h₁ ω₂ h₂ => ⟨(e₁.even ?_ ?_).whole level₁ ω₁, (e₂.even ?_ ?_).whole level₂ ω₂, c₁.whole level₁ ω₁, c₂.whole level₂ ω₂, ?_⟩⟩
  any_goals first | exact uB.mirror₁ | exact uB.split₁ | exact uB.mirror₂ | exact uB.split₂
  obtain ⟨a₁, G₁, f₁, s₁⟩ := k₁ ω₁ ((le_max_left _ _).trans h₁)
  obtain ⟨a₂, G₂, f₂, s₂⟩ := k₂ ω₂ ((le_max_right _ _).trans h₂)
  exact ⟨a₁, G₁, a₂, G₂, f₁, f₂, by linarith⟩

end PhyslibColdAtoms.Scattering
