# How fast the matrix of a pulse changes with the momentum, for any number of states

Module `PhyslibColdAtoms.Scattering.SlopesOfPulses`, source [`PhyslibColdAtoms/Scattering/SlopesOfPulses.lean`](../../../PhyslibColdAtoms/Scattering/SlopesOfPulses.lean).

## Overview

After a flight of the time `T` the momentum gives the place of an atom only up to an error that falls like `1/T`. The size of this error depends on how much the matrix of the pulse changes from one momentum to the next (`PlaceRate`). `PulseSlope`
bounds this slope for two states. This file does it for any finite number of states, such as those of an atom with an excited state and photons, or of a pair of such atoms.

## Key results

* `Lasers.Turns.sloped_all` : **the slope of the matrix of a pulse**, for lasers that are sums of plane waves.

## Hypotheses

A finite number of states. All strengths that act on one state add up to at most `a`, the differences of the energies have bounded slopes, and the place moves in proportion to the momentum.

### `PhyslibColdAtoms.Scattering.Lasers.strength_le_row`

A strength is at most the sum of all that act on its state.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.strength_le_row.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {a : ℝ}
  (row : ∀ (i : ι) (s : ℝ), ∑ k, ‖L.strength i k s‖ ≤ a) (i k : ι) (s : ℝ) : ‖L.strength i k s‖ ≤ a
```

Hypotheses:

- `row : ∀ (i : ι) (s : ℝ), ∑ k, ‖L.strength i k s‖ ≤ a`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.sloped_all`

**How fast the matrix of a pulse changes with the momentum**, for any number of states. The strengths that act on one state add up to at most `a`, the beams are sums of plane waves with the number `m`, the place changes `c` times as fast as the momentum,
and the differences of the energies have slopes of at most `w`. The matrix then has the slope `(s₁ - s₀) a m (c + τ w)` for a pulse within the time `τ`.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.sloped_all.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix ι ι ℂ} (hW : L.Turns u s₀ s₁ W) (hH : L.Hermitian)
  (W0 : ∀ (κ : S), W s₀ κ = 1) (hs : s₀ ≤ s₁) {a m n c w τ : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m)
  (row : ∀ (i : ι) (s : ℝ), ∑ k, ‖L.strength i k s‖ ≤ a)
  (col : ∀ (k : ι) (s : ℝ), ∑ i, ‖L.strength i k s‖ ≤ a)
  (waves : ∀ (i k : ι), PhyslibColdAtoms.Scattering.WaveSum (L.profile i k) m n) (c0 : 0 ≤ c)
  (hu : ∀ (κ κ' : S), ‖u κ - u κ'‖ ≤ c * ‖κ - κ'‖) (w0 : 0 ≤ w)
  (hw :
    ∀ (i k : ι) (κ κ' : S),
      |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖)
  (hτ : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ) :
  PhyslibColdAtoms.Scattering.Sloped W s₀ s₁ ((s₁ - s₀) * (a * (m * (c + τ * w))))
```

Hypotheses:

- `[BorelSpace S]`
- `hW : L.Turns u s₀ s₁ W`
- `hH : L.Hermitian`
- `W0 : ∀ (κ : S), W s₀ κ = 1`
- `hs : s₀ ≤ s₁`
- `a0 : 0 ≤ a`
- `m0 : 0 ≤ m`
- `row : ∀ (i : ι) (s : ℝ), ∑ k, ‖L.strength i k s‖ ≤ a`
- `col : ∀ (k : ι) (s : ℝ), ∑ i, ‖L.strength i k s‖ ≤ a`
- `waves : ∀ (i k : ι), PhyslibColdAtoms.Scattering.WaveSum (L.profile i k) m n`
- `c0 : 0 ≤ c`
- `hu : ∀ (κ κ' : S), ‖u κ - u κ'‖ ≤ c * ‖κ - κ'‖`
- `w0 : 0 ≤ w`
- `hw : ∀ (i k : ι) (κ κ' : S), |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖`
- `hτ : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`
