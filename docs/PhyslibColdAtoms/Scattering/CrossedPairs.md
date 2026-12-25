# Pairs in all four combinations of the selected momenta

Module `PhyslibColdAtoms.Scattering.CrossedPairs`, source [`PhyslibColdAtoms/Scattering/CrossedPairs.lean`](../../../PhyslibColdAtoms/Scattering/CrossedPairs.lean).

## Overview

Each atom is found in one of two momenta: the first in `p` or `p'`, the second in `-p` or `-p'`. A Bell pair has the amplitudes `u` for
`(p, -p)` and `w` for `(p', -p')`. A real wave also has some amplitude `v` for `(p, -p')` and `v'` for `(p', -p)`. These crossed pairs
hit the detectors too, so they count.

## Key results

* `corr_fourPair` : the correlation of all four amplitudes, for any two pulses.
* `abs_corr_four_sub_le` : what the crossed pairs change in it. **Without a bias of the pulses the two kinds of pairs don't interfere.**
* `chsh_four_ge` : the same for the CHSH sum.
* `bias_atomPulses_le`, `turnPrice`, `four_point_ge` : **the CHSH sum of one momentum of the atoms with real pulses**, also with two
  delays of the splitting pulses.

## Hypotheses

Those of `PulsedCollision`, without the ones that the pair is found only in `(p, -p)` and `(p', -p')` and that the times of flight
before and after the mirror pulse are equal.

## A. The correlation of four amplitudes

### `PhyslibColdAtoms.Scattering.fourPair`

A pair with the amplitudes `u` for `(p, -p)`, `v` for `(p, -p')`, `v'` for `(p', -p)` and `w` for `(p', -p')`.

```lean
def PhyslibColdAtoms.Scattering.fourPair (u v v' w : ℂ) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def fourPair (u v v' w : ℂ) : PairState := fun ij => !![u, v; v', w] ij.1 ij.2
```

### `PhyslibColdAtoms.Scattering.outProb_fourPair`

```lean
theorem PhyslibColdAtoms.Scattering.outProb_fourPair (U V : Matrix (Fin 2) (Fin 2) ℂ) (u v v' w : ℂ)
  (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) i j =
    Complex.normSq (U i 0 * V j 0 * u + U i 0 * V j 1 * v + U i 1 * V j 0 * v' + U i 1 * V j 1 * w)
```

### `PhyslibColdAtoms.Scattering.sum_outProb_four`

The four outcomes add up to the weight.

```lean
theorem PhyslibColdAtoms.Scattering.sum_outProb_four {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
  PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 0 0 +
          PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 0
            1 +
        PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1
          0 +
      PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w) 1 1 =
    ‖u‖ ^ 2 + ‖w‖ ^ 2 + (‖v‖ ^ 2 + ‖v'‖ ^ 2)
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.corr_fourPair`

**The correlation of all four amplitudes.** The first term is the one without crossed pairs.

```lean
theorem PhyslibColdAtoms.Scattering.corr_fourPair {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.fourPair u v v' w)) =
    PhyslibColdAtoms.Scattering.pointCorr U V u w -
        (PhyslibColdAtoms.Scattering.pulseBias U * PhyslibColdAtoms.Scattering.pulseBias V *
            (‖v‖ ^ 2 + ‖v'‖ ^ 2) -
          2 *
            (PhyslibColdAtoms.Scattering.pulseTurn U *
                  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.pulseTurn V) *
                ((starRingEnd ℂ) v * v')).re) +
      2 *
        (↑(PhyslibColdAtoms.Scattering.pulseBias U) *
              (PhyslibColdAtoms.Scattering.pulseTurn V * ((starRingEnd ℂ) u * v) -
                PhyslibColdAtoms.Scattering.pulseTurn V * ((starRingEnd ℂ) v' * w)) +
            ↑(PhyslibColdAtoms.Scattering.pulseBias V) *
              (PhyslibColdAtoms.Scattering.pulseTurn U * ((starRingEnd ℂ) u * v') -
                PhyslibColdAtoms.Scattering.pulseTurn U * ((starRingEnd ℂ) v * w))).re
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.cauchy_two`

```lean
theorem PhyslibColdAtoms.Scattering.cauchy_two (a b c d : ℝ) :
  a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2)
```

### `PhyslibColdAtoms.Scattering.abs_corr_four_sub_le`

**What the crossed pairs change in the correlation**: at most their number, and twice the bias of the pulses times the
two amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_four_sub_le {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u v v' w : ℂ) :
  |PhyslibQuantumMechanics.Bell.corr
          (PhyslibQuantumMechanics.Bell.outProb U V
            (PhyslibColdAtoms.Scattering.fourPair u v v' w)) -
        PhyslibColdAtoms.Scattering.pointCorr U V u w| ≤
    ‖v‖ ^ 2 + ‖v'‖ ^ 2 +
      2 *
        ((|PhyslibColdAtoms.Scattering.pulseBias U| + |PhyslibColdAtoms.Scattering.pulseBias V|) *
          (√(‖u‖ ^ 2 + ‖w‖ ^ 2) * √(‖v‖ ^ 2 + ‖v'‖ ^ 2)))
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.chsh_four_ge`

The CHSH sum with crossed pairs, for pulses with a bias of at most `b` together: any part `τ` of the square of the bias can pay for
the interference of the two kinds of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.chsh_four_ge {UA UB : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
  (hA : ∀ (φ : ℝ), UA φ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hB : ∀ (φ : ℝ), UB φ ∈ Matrix.unitaryGroup (Fin 2) ℂ) {b τ : ℝ}
  (hb :
    ∀ (φ φ' : ℝ),
      |PhyslibColdAtoms.Scattering.pulseBias (UA φ)| +
          |PhyslibColdAtoms.Scattering.pulseBias (UB φ')| ≤
        b)
  (hτ : 0 < τ) (u v v' w : ℂ) (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
          (fun φ₁ φ₂ => PhyslibColdAtoms.Scattering.pointCorr (UA φ₁) (UB φ₂) u w) a₀ a₁ b₀ b₁ -
        τ * b ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) -
      (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibQuantumMechanics.Bell.corr
          (PhyslibQuantumMechanics.Bell.outProb (UA φ₁) (UB φ₂)
            (PhyslibColdAtoms.Scattering.fourPair u v v' w)))
      a₀ a₁ b₀ b₁
```

Hypotheses:

- `hA : ∀ (φ : ℝ), UA φ ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hB : ∀ (φ : ℝ), UB φ ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hb : ∀ (φ φ' : ℝ), |PhyslibColdAtoms.Scattering.pulseBias (UA φ)| + |PhyslibColdAtoms.Scattering.pulseBias (UB φ')| ≤ b`
- `hτ : 0 < τ`

## B. Real pulses

### `PhyslibColdAtoms.Scattering.bias_atomPulses_le`

The bias after a mirror pulse, a flight and a splitting pulse.

```lean
theorem PhyslibColdAtoms.Scattering.bias_atomPulses_le {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  (hS : S.area = Real.pi / 2) (hS' : S'.area = Real.pi) (hS'' : S'.IsSymmetric) (χ Δ : ℝ)
  {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) (φ : ℝ) :
  |PhyslibColdAtoms.Scattering.pulseBias
        (PhyslibColdAtoms.Scattering.atomPulses S S' χ Δ d₀ d₁ φ)| ≤
    Δ ^ 2 * S.tipArea + 2 * |Δ * S'.missTime|
```

Hypotheses:

- `hS : S.area = Real.pi / 2`
- `hS' : S'.area = Real.pi`
- `hS'' : S'.IsSymmetric`
- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`

### `PhyslibColdAtoms.Scattering.turnPrice`

What a turn of the phase by `θ` costs a pair, for the share `σ` of it that goes to the contrast.

```lean
def PhyslibColdAtoms.Scattering.turnPrice (κ σ θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def turnPrice (κ σ θ : ℝ) : ℝ := Real.sqrt 2 * (1 + κ) * (1 + 1 / σ) * θ ^ 2
```

### `PhyslibColdAtoms.Scattering.four_point_ge`

**One momentum of the atoms**: the CHSH sum with real pulses and all four combinations of momenta. The factor `1 + τ` on the price
of the pulses pays for the interference with the crossed pairs. The splitting pulses come `T₁` and `T₂` too late, and `σ` shares the turn of
the phase between the contrast and `turnPrice`.

```lean
theorem PhyslibColdAtoms.Scattering.four_point_ge (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) {κ σ τ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hτ : 0 < τ)
  (P x : PhyslibColdAtoms.Scattering.Space3) (u v v' w : ℂ) (α : ℝ) :
  2 * √2 *
          ((1 + (κ + σ + κ * σ)) *
              (2 *
                (PhyslibQuantumMechanics.Bragg.ph (α + M.flightPhase T₁ T₂ P₀ p p') *
                    (PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
                      ((starRingEnd ℂ)
                          ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p + x‖) *
                            u) *
                        ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p' + x‖) *
                          w)))).re) -
            (κ + σ + κ * σ) * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        ((1 + τ) * PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x +
            PhyslibColdAtoms.Scattering.turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x)) *
          (‖u‖ ^ 2 + ‖w‖ ^ 2) -
      (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibQuantumMechanics.Bell.corr
          (PhyslibQuantumMechanics.Bell.outProb
            (PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' (t + T₁) φ₁ P x)
            (PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' (t + T₂) φ₂ P x)
            (PhyslibColdAtoms.Scattering.fourPair u v v' w)))
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hκ : 0 < κ`
- `hσ : 0 < σ`
- `hτ : 0 < τ`
