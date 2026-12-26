# Beams of light that are good enough exist

Module `PhyslibColdAtoms.Scattering.LightBeamsExist`, source [`PhyslibColdAtoms/Scattering/LightBeamsExist.lean`](../../../PhyslibColdAtoms/Scattering/LightBeamsExist.lean).

## Overview

`SixTail.light_two_gaussian_chsh_square` asks for light far enough from the resonance, slow enough pulses and wide enough beams. This file shows that such light exists, for each photon momentum of the first beams. The pulses are square with the
Rabi frequency `Ω`, and both beams of a pulse are equally strong, with the Rabi frequency `√(2DΩ)`.

## Key results

* `FlyingAtom.exists_light` : for one atom, the light is off by at most `540 Ω/ω_r + 24 y` and a rest that vanishes for a large detuning. `ω_r` is the recoil frequency, and `y` is how much the strength of the beams changes from place to place.
* `exists_light_beams` : **for any `ε` there are pulses that cost at most `ε`, made of light that is off by at most `ε`**.

## Hypotheses

As for `exists_gentle_beams`, the part `θ₀` in the proof is tiny. It shows that such light exists, and isn't a design for an experiment.

## A. One atom

### `PhyslibColdAtoms.Scattering.flatLight`

Two equal beams with the Rabi frequency `uD`.

```lean
def PhyslibColdAtoms.Scattering.flatLight {u D : ℝ} (hu : 0 ≤ u) (hD : 0 < D) :
  PhyslibColdAtoms.Scattering.LightFields
```

Definition:

```lean
noncomputable def flatLight {u D : ℝ} (hu : 0 ≤ u) (hD : 0 < D) : LightFields where
  shape _ := 1
  slope _ := 0
  deriv s := hasDerivAt_const s 1
  w₁ := u * D
  w₂ := u * D
  D := D
  w₁_nonneg := by positivity
  w₂_nonneg := by positivity
  D_pos := hD
```

### `PhyslibColdAtoms.Scattering.flatLight_shift`

```lean
theorem PhyslibColdAtoms.Scattering.flatLight_shift {u D : ℝ} (hu : 0 ≤ u) (hD : 0 < D) (T g : ℝ) :
  (PhyslibColdAtoms.Scattering.flatLight hu hD).lightShift 0 T g = u ^ 2 * D / 2 * T * g
```

Hypotheses:

- `hu : 0 ≤ u`
- `hD : 0 < D`

### `PhyslibColdAtoms.Scattering.lightOff_flat_le`

The bound `lightOff` for two equal beams that make a square pulse with an area of at most `4`.

```lean
theorem PhyslibColdAtoms.Scattering.lightOff_flat_le {u D Ω ν R T : ℝ} (hu : 0 ≤ u) (hD : 0 < D)
  (hΩ : 0 < Ω) (hν : 0 ≤ ν) (hR : 0 < R) (hT : 0 ≤ T) (h : u ^ 2 * D = 2 * Ω) (hA : Ω * T ≤ 4) :
  PhyslibColdAtoms.Scattering.lightOff (u * D) 0 D ν R T ≤
    90 * Ω / R + u * (2 * (1 + 10 * Ω / R) + 4 / Ω * (ν * (1 + 10 * Ω / R) + 2 * Ω))
```

Hypotheses:

- `hu : 0 ≤ u`
- `hD : 0 < D`
- `hΩ : 0 < Ω`
- `hν : 0 ≤ ν`
- `hR : 0 < R`
- `hT : 0 ≤ T`
- `h : u ^ 2 * D = 2 * Ω`
- `hA : Ω * T ≤ 4`

### `PhyslibColdAtoms.Scattering.FlyingAtom.exists_light`

**Light for one atom.** The pulses are square with the Rabi frequency `Ω` and areas of at most `4`. In the beams the strength is `1` up to `y` at all places of the atom. For any photon momentum there is light so far from the resonance that
it is off by at most `540 Ω/ω_r + 24 y + z`.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.exists_light (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  {Ω y z R : ℝ} (hΩ : 0 < Ω) (hz : 0 < z) (y0 : 0 ≤ y) (hr : 0 < A.recoil)
  (hM : ∀ (s : ℝ), A.mirror.strength s = Ω) (hS : ∀ (s : ℝ), A.split.strength s = Ω)
  (hTM : Ω * A.mirror.duration ≤ 4) (hTS : Ω * A.split.duration ≤ 4)
  (b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1)
  (b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y)
  (y₂ :
    ∀ κ ∈ D₁,
      ∀ (c : Fin 2 × Fin 2),
        |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y)
  (photon : PhyslibColdAtoms.Scattering.Space3) :
  ∃ V,
    ∀ {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ},
      PhyslibColdAtoms.Scattering.Rungs r m →
        ∃ ℓ w,
          ℓ.photon = photon ∧
            ℓ.Beams D₁ 1 w 0 V (4 * y) 1 1 ∧ ℓ.off w 0 V (4 * y) ≤ 540 * Ω / A.recoil + 24 * y + z
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hz : 0 < z`
- `y0 : 0 ≤ y`
- `hr : 0 < A.recoil`
- `hM : ∀ (s : ℝ), A.mirror.strength s = Ω`
- `hS : ∀ (s : ℝ), A.split.strength s = Ω`
- `hTM : Ω * A.mirror.duration ≤ 4`
- `hTS : Ω * A.split.duration ≤ 4`
- `b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1`
- `b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y`
- `y₂ : ∀ κ ∈ D₁, ∀ (c : Fin 2 × Fin 2), |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y`

## B. Two atoms in Gaussian beams

### `PhyslibColdAtoms.Scattering.exists_light_beams`

**Light that is good enough exists.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then there are pulses in Gaussian beams that cost at most `ε`. Each is made of two beams of
light, for any photon momenta of the first beams, and the lasers of both atoms together are off by at most `ε`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_light_beams {ε : ℝ} (hε : 0 < ε) :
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
                      ∀ (η : ℝ) (photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3),
                        ∃ B,
                          (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                            ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ ε₁ ε₂ : Type} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
                              {m₁ : ε₁ → ℤ} {m₂ : ε₂ → ℤ},
                              PhyslibColdAtoms.Scattering.Rungs r₁ m₁ →
                                PhyslibColdAtoms.Scattering.Rungs r₂ m₂ →
                                  ∃ ℓ₁ ℓ₂ w₁ V₁ Y w₂ V₂,
                                    ℓ₁.photon = photon₁ ∧
                                      ℓ₂.photon = photon₂ ∧
                                        ℓ₁.Beams
                                            ((fun κ => WithLp.fst κ) ''
                                              PhyslibColdAtoms.Scattering.bothIn
                                                (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                                            1 w₁ 0 V₁ Y 1 1 ∧
                                          ℓ₂.Beams
                                              ((fun κ => WithLp.snd κ) ''
                                                PhyslibColdAtoms.Scattering.bothIn
                                                  (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)))
                                              1 w₂ 0 V₂ Y 1 1 ∧
                                            ℓ₁.off w₁ 0 V₁ Y + ℓ₂.off w₂ 0 V₂ Y ≤ ε
```

Hypotheses:

- `hε : 0 < ε`
