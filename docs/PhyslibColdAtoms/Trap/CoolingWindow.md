# Fourth-order errors in the fastest six-beam setting

Module `PhyslibColdAtoms.Trap.CoolingWindow`, source [`PhyslibColdAtoms/Trap/CoolingWindow.lean`](../../../PhyslibColdAtoms/Trap/CoolingWindow.lean).

## Overview

Put ħ = k = Γ = 1, use per-beam saturation 1/3 and detuning −1/2.
At rest the scattering rate is 1/4, recoil heating is 1/6 and the
linear damping coefficient is 1/12. The change in scattering rate is
quadratic in the velocity u to leading order, as is the change in
heating. Keeping this correction leaves an error of order u⁴ with
explicit constants throughout the interval `u² ≤ 1/24`.

## Key results

* `rate_correction` bounds the relative increase in scattering above
  the rate at rest by `2u²/3`, with remainder at most `3u⁴`.
* `heating_correction` gives `u²` and `5u⁴` for the random heating.
* `friction_correction` bounds the error of linear friction by
  `5u²/3` times the exact force magnitude and gives a correction
  reducing that factor to `14u⁴`.

## Hypotheses

Use the stationary six-beam line shape with shared saturation, axial
motion and zero magnetic field. The heating calculation assumes
isotropic emission. These results give the instantaneous response at
a given velocity. They do not assume a thermal velocity distribution.

### `PhyslibColdAtoms.Doppler.rate_correction`

At maximum damping the relative increase of the scattering rate
over its zero-speed value is `2u²/3` up to a loss at most `3u⁴`.

```lean
theorem PhyslibColdAtoms.Doppler.rate_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
  have r := 4 * PhyslibColdAtoms.Doppler.movingRate 1 (-1 / 2) (1 / 3) u;
  0 ≤ 2 / 3 * u ^ 2 - (r - 1) ∧ 2 / 3 * u ^ 2 - (r - 1) ≤ 3 * u ^ 4
```

Hypotheses:

- `hu : u ^ 2 ≤ 1 / 24`

### `PhyslibColdAtoms.Doppler.heating_correction`

The heating due to absorption and isotropic emission increases
relative to its value at rest by `u²` up to a loss at most `5u⁴`.

```lean
theorem PhyslibColdAtoms.Doppler.heating_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
  have r := 6 * PhyslibColdAtoms.Doppler.movingDiffusion 1 1 1 (-1 / 2) (1 / 3) u;
  0 ≤ u ^ 2 - (r - 1) ∧ u ^ 2 - (r - 1) ≤ 5 * u ^ 4
```

Hypotheses:

- `hu : u ^ 2 ≤ 1 / 24`

### `PhyslibColdAtoms.Doppler.friction_correction`

Error relative to the full force, before and after a second-order
correction to the ratio. The statement still holds at zero speed.

```lean
theorem PhyslibColdAtoms.Doppler.friction_correction {u : ℝ} (hu : u ^ 2 ≤ 1 / 24) :
  have F := PhyslibColdAtoms.Doppler.force 1 1 1 (-1 / 2) (1 / 3) u;
  |F + u / 12| ≤ 5 / 3 * u ^ 2 * |F| ∧ |(1 - 5 / 3 * u ^ 2) * F + u / 12| ≤ 14 * u ^ 4 * |F|
```

Hypotheses:

- `hu : u ^ 2 ≤ 1 / 24`

### `PhyslibColdAtoms.Doppler.cooling_window`

The three local errors throughout the observation interval. Rate
and heating errors are relative to rest. The force comparison uses
the full force as denominator and also applies at zero velocity.

```lean
theorem PhyslibColdAtoms.Doppler.cooling_window {u : ℝ} (hu : |u| ≤ 1 / 30) :
  |4 * PhyslibColdAtoms.Doppler.movingRate 1 (-1 / 2) (1 / 3) u - 1| ≤ 1 / 1350 ∧
    |6 * PhyslibColdAtoms.Doppler.movingDiffusion 1 1 1 (-1 / 2) (1 / 3) u - 1| ≤ 1 / 900 ∧
      540 * |PhyslibColdAtoms.Doppler.force 1 1 1 (-1 / 2) (1 / 3) u + u / 12| ≤
        |PhyslibColdAtoms.Doppler.force 1 1 1 (-1 / 2) (1 / 3) u|
```

Hypotheses:

- `hu : |u| ≤ 1 / 30`
