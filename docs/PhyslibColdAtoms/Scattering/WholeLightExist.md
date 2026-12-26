# Whole light that is good enough exists

Module `PhyslibColdAtoms.Scattering.WholeLightExist`, source [`PhyslibColdAtoms/Scattering/WholeLightExist.lean`](../../../PhyslibColdAtoms/Scattering/WholeLightExist.lean).

## Overview

`SixTail.whole_light_trials_two_gaussian_chsh_square` takes the light of the beams without the rotating-wave approximation. It asks that the steps far from the resonance join states far enough apart in energy. This file shows that there is such light for two atoms, each with any finite number of further levels.

## Key results

* `exists_whole_light_beams` : **for any `ε` there are pulses that cost at most `ε`, made of light that is off by at most `ε` with all of its electric field**.

## Hypotheses

As for `exists_light_beams` and `LightAtom.InField.exists_frequency`. The frequency of the light has no upper bound here, and the momentum of a photon doesn't grow with it.

### `PhyslibColdAtoms.Scattering.exists_whole_light_beams`

**Whole light that is good enough exists.** The first part is that of `exists_light_beams`: for any `ε > 0` and a window that is narrow enough there are pulses in Gaussian beams that cost at most `ε`, made of light from which the atoms also emit photons. Each atom may have any finite number of further
levels, `level₁` and `level₂`, that it reaches only over steps far from the resonance. Then from some frequency on the light is off by at most `ε` with its whole electric field: `LightAtom.InField.whole_mirror` and `LightAtom.InField.whole_split` give the lasers of these atoms.

```lean
theorem PhyslibColdAtoms.Scattering.exists_whole_light_beams {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ (η : ℝ) (photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3)
                        (red₁ red₂ : Bool) {K₁ K₂ : Type} [inst : Fintype K₁] [inst_1 : Fintype K₂]
                        [inst_2 : DecidableEq K₁] [inst_3 : DecidableEq K₂]
                        (M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁)
                        (M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂),
                        ∃ B,
                          B.IsGaussian M P₀ p p' ∧
                            B.Uniform ∧
                              (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type} [inst_4 : Fintype ρ₁]
                                  [inst_5 : Fintype ρ₂] [inst_6 : Fintype X₁] [inst_7 : Fintype X₂]
                                  [inst_8 : Fintype Γ₁] [inst_9 : Fintype Γ₂] [inst_10 : Fintype J₁]
                                  [inst_11 : Fintype J₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ}
                                  {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
                                  (level₁ : J₁ → PhyslibColdAtoms.Scattering.Level K₁ N₁)
                                  (level₂ : J₂ → PhyslibColdAtoms.Scattering.Level K₂ N₂)
                                  (out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0)
                                  (out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0),
                                  (PhyslibColdAtoms.Scattering.Rungs r₁ fun b => some (x₁ b)) →
                                    (PhyslibColdAtoms.Scattering.Rungs r₂ fun b => some (x₂ b)) → ⋯
```

Hypotheses:

- `hε : 0 < ε`
