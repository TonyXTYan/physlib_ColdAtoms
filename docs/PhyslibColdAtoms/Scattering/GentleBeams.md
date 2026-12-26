# Pulses that are gentle and short enough at once

Module `PhyslibColdAtoms.Scattering.GentleBeams`, source [`PhyslibColdAtoms/Scattering/GentleBeams.lean`](../../../PhyslibColdAtoms/Scattering/GentleBeams.lean).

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

## A. Square pulses

### `PhyslibColdAtoms.Scattering.meanSquare_square_le`

The mean square duration of a square pulse.

```lean
theorem PhyslibColdAtoms.Scattering.meanSquare_square_le {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 < T) :
  (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ ⋯).meanSquare ≤ T ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 < T`

### `PhyslibColdAtoms.Scattering.gentle_square`

A square pulse is gentle, apart from its two ends.

```lean
theorem PhyslibColdAtoms.Scattering.gentle_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) :
  PhyslibColdAtoms.Scattering.Gentle (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT) Ω 0
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.spill_square_le`

**A square pulse with an area of at most `π` sends at most `2Ω/ν` astray**, for a wrong step that is detuned by `ν`.

```lean
theorem PhyslibColdAtoms.Scattering.spill_square_le {Ω T ν : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (hν : 0 < ν)
  (h : Ω * T ≤ Real.pi) :
  PhyslibColdAtoms.Scattering.spill (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT) 1 ν Ω 0 ≤
    2 * Ω / ν
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`
- `hν : 0 < ν`
- `h : Ω * T ≤ Real.pi`

## B. Four of them, in Gaussian beams

### `PhyslibColdAtoms.Scattering.square_exact`

```lean
theorem PhyslibColdAtoms.Scattering.square_exact {Ω : ℝ} (hΩ : 0 < Ω) (χ₁ χ₂ : ℝ) :
  PhyslibColdAtoms.Scattering.BraggBeams.Exact
    (PhyslibColdAtoms.Scattering.BraggLasers.square hΩ hΩ hΩ χ₁ χ₂) ((Real.pi / Ω) ^ 2)
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.tight_cost_le`

What errors of the areas of at most `s` and mean square durations of at most `V` cost, when the Doppler shift `D` is small against the durations.

```lean
theorem PhyslibColdAtoms.Scattering.tight_cost_le {T s V D : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hV : 0 ≤ V)
  (hs1 : s ≤ 1) (h : |D| * √V ≤ 8 * s) :
  (PhyslibColdAtoms.Scattering.PulseErrors.tight hT hs hV).cost D ≤ 500000 * s ^ 2
```

Hypotheses:

- `hT : 0 ≤ T`
- `hs : 0 ≤ s`
- `hV : 0 ≤ V`
- `hs1 : s ≤ 1`
- `h : |D| * √V ≤ 8 * s`

### `PhyslibColdAtoms.Scattering.exists_square_beams`

**Square pulses that are short and slow enough at once.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then four square pulses with the same Rabi frequency `Ω`
cost at most `ε` in all Gaussian beams that are wide enough, and `Ω` is at most the part `ε` of the recoil frequencies.

```lean
theorem PhyslibColdAtoms.Scattering.exists_square_beams {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E Ω,
              ∃ (hΩ : 0 < Ω),
                E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                  E.mismatch ^ 2 ≤ ε ∧
                    (∀ (m : ℝ), 0 < m → m ≤ M.total → Ω ≤ ε * (M.ħ / (2 * m) * ‖p' - p‖ ^ 2)) ∧
                      ∀ {r₀ : ℝ},
                        0 < r₀ →
                          ∃ b₀ > 0,
                            ∀ b > b₀,
                              ((PhyslibColdAtoms.Scattering.BraggBeams.gaussian
                                        (PhyslibColdAtoms.Scattering.BraggLasers.square hΩ hΩ hΩ 0
                                          0)
                                        M P₀ p p' b).sequence
                                    M).Fits
                                E 0 P₀ p p' (Metric.ball P₀ w) r₀
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.gaussian_le_one`

The strength of a Gaussian beam is at most one.

```lean
theorem PhyslibColdAtoms.Scattering.gaussian_le_one (κ₀ : PhyslibColdAtoms.Scattering.Space3) (b : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ b).strength κ ≤ 1
```

### `PhyslibColdAtoms.Scattering.exists_gentle_beams`

**There are pulses that are gentle and short enough at once.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then four square pulses
in wide Gaussian beams cost at most `ε`, and send so few atoms astray that `K X ≤ ε`, for both atoms and any rungs. They are long against the inverse recoil frequencies and short against the
inverse Doppler shifts.

```lean
theorem PhyslibColdAtoms.Scattering.exists_gentle_beams {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E X K,
              0 ≤ X ∧
                X ≤ 1 ∧
                  K * X ≤ ε ∧
                    E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                      E.mismatch ^ 2 ≤ ε ∧
                        ∀ {r₀ : ℝ},
                          0 < r₀ →
                            ∃ B,
                              (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ : Type} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ},
                                  Function.Injective r₁ →
                                    Function.Injective r₂ →
                                      (∀ (q : ρ₁), r₁ q ≠ 0 ∧ r₁ q ≠ 1) →
                                        (∀ (q : ρ₂), r₂ q ≠ 0 ∧ r₂ q ≠ 1) →
                                          (B.flying₁ M P₀ p p' T₁).Careful r₁ 1 X K ∧
                                            (B.flying₂ M P₀ p p' T₂).Careful r₂ 1 X K
```

Hypotheses:

- `hε : 0 < ε`
