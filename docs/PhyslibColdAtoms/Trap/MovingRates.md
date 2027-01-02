# Scattering and recoil heating at nonzero axial velocity

Module `PhyslibColdAtoms.Trap.MovingRates`, source [`PhyslibColdAtoms/Trap/MovingRates.lean`](../../../PhyslibColdAtoms/Trap/MovingRates.lean).

## Overview

In six equal plane waves, put `u = kv/Γ` and `d = Δ/Γ`. The two axial
rates have equal and opposite first-order shifts. Each of the other
four beams has no Doppler shift, but its saturation changes because
the two axial beams are now off its line. Consequently the total rate
and the local contribution of the kicks to the growth of mean squared
momentum both differ from their stationary values at order at most
`u²`. Here stationary values mean the rates at zero speed.

## Key results

* `moving_moment` splits the change at momentum p into work by the
  radiation force and a heating rate that depends on the velocity.
* `moving_cap` caps the total event intensity at every speed.
* `rate_freeze` and `diffusion_freeze` bound the errors made by
  replacing the moving rates by the rates at rest.

## Hypotheses

Use the same shared-saturation approximation as `Doppler` with a
vanishing magnetic field and a velocity along one beam. The rates
follow the instantaneous velocity, with no internal relaxation delay.
Emission is isotropic in the second-moment calculation. The error
bounds compare two calculations within this rate model.

### `PhyslibColdAtoms.Doppler.axialMean`

Mean of the rates from the two axial beams at zero magnetic field.

```lean
def PhyslibColdAtoms.Doppler.axialMean (Γ Δ s u : ℝ) : ℝ
```

Definition:

```lean
def axialMean (Γ Δ s u : ℝ) : ℝ :=
  (axialRate Γ Δ s u 0 + axialRate Γ Δ s (-u) 0) / 2
```

### `PhyslibColdAtoms.Doppler.transverseRate`

Rate of each transverse beam. All four are on the same line.
The two axial contributions are displaced by ±u.

```lean
def PhyslibColdAtoms.Doppler.transverseRate (Γ Δ s u : ℝ) : ℝ
```

Definition:

```lean
def transverseRate (Γ Δ s u : ℝ) : ℝ :=
  Γ / 2 * s / line (Δ / Γ) 0 (4 * s + 2 * part s s u)
```

### `PhyslibColdAtoms.Doppler.movingRate`

Total number of cycles per unit time at the specified Doppler shift.

```lean
def PhyslibColdAtoms.Doppler.movingRate (Γ Δ s u : ℝ) : ℝ
```

Definition:

```lean
def movingRate (Γ Δ s u : ℝ) : ℝ :=
  2 * axialMean Γ Δ s u + 4 * transverseRate Γ Δ s u
```

### `PhyslibColdAtoms.Doppler.movingDiffusion`

Instantaneous increase of squared axial momentum per unit time
from random recoils, excluding the term linear in momentum.

```lean
def PhyslibColdAtoms.Doppler.movingDiffusion (ħ k Γ Δ s u : ℝ) : ℝ
```

Definition:

```lean
def movingDiffusion (ħ k Γ Δ s u : ℝ) : ℝ :=
  (ħ * k) ^ 2 * (2 * axialMean Γ Δ s u + movingRate Γ Δ s u / 3)
```

### `PhyslibColdAtoms.Doppler.moving_moment`

Second-moment equation at velocity v. Use p = m v for momentum.

```lean
theorem PhyslibColdAtoms.Doppler.moving_moment (ħ k Γ Δ s v p : ℝ) :
  have u := k * v / Γ;
  PhyslibColdAtoms.Doppler.axialRate Γ Δ s u 0 * PhyslibColdAtoms.Doppler.kick (ħ * k) 1 p +
        PhyslibColdAtoms.Doppler.axialRate Γ Δ s (-u) 0 *
          PhyslibColdAtoms.Doppler.kick (ħ * k) (-1) p +
      4 * PhyslibColdAtoms.Doppler.transverseRate Γ Δ s u *
        PhyslibColdAtoms.Doppler.kick (ħ * k) 0 p =
    2 * p * PhyslibColdAtoms.Doppler.force ħ k Γ Δ s v +
      PhyslibColdAtoms.Doppler.movingDiffusion ħ k Γ Δ s u
```

### `PhyslibColdAtoms.Doppler.moving_zero`

Both the cycle rate and the random heating reduce to the previous
values at rest.

```lean
theorem PhyslibColdAtoms.Doppler.moving_zero (ħ k Γ Δ s : ℝ) :
  PhyslibColdAtoms.Doppler.movingRate Γ Δ s 0 = 6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s ∧
    PhyslibColdAtoms.Doppler.movingDiffusion ħ k Γ Δ s 0 =
      PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s
```

### `PhyslibColdAtoms.Doppler.moving_cap`

Every axial beam saturates at least itself. A transverse beam
shares the entire transverse power, regardless of the axial speed.

```lean
theorem PhyslibColdAtoms.Doppler.moving_cap {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
  0 ≤ PhyslibColdAtoms.Doppler.movingRate Γ Δ s u ∧
    PhyslibColdAtoms.Doppler.movingRate Γ Δ s u ≤ Γ * (s / (1 + s) + 2 * s / (1 + 4 * s))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.axialMean_eq`

A symmetric pair has a common product of denominators.

```lean
theorem PhyslibColdAtoms.Doppler.axialMean_eq {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
  have d := Δ / Γ;
  have S := PhyslibColdAtoms.Doppler.shared s u 0;
  PhyslibColdAtoms.Doppler.axialMean Γ Δ s u =
    Γ / 2 * s * (1 + S + 4 * d ^ 2 + 4 * u ^ 2) / PhyslibColdAtoms.Doppler.pair d u S
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.axial_freeze`

Relative error for the sum of the two axial rates. The denominator
is the value at the moving atom's speed.

```lean
theorem PhyslibColdAtoms.Doppler.axial_freeze {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
  (1 + 6 * s + 4 * (Δ / Γ) ^ 2) *
      |PhyslibColdAtoms.Doppler.axialMean Γ Δ s u - PhyslibColdAtoms.Doppler.restRate Γ Δ s| ≤
    68 / 3 * u ^ 2 * PhyslibColdAtoms.Doppler.axialMean Γ Δ s u
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.transverse_freeze`

Leaving resonance with the axial beams weakens the saturation of
the transverse beams. Their rate cannot fall below the rate at rest.

```lean
theorem PhyslibColdAtoms.Doppler.transverse_freeze {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
  have A := 1 + 6 * s + 4 * (Δ / Γ) ^ 2;
  PhyslibColdAtoms.Doppler.restRate Γ Δ s ≤ PhyslibColdAtoms.Doppler.transverseRate Γ Δ s u ∧
    A *
        |PhyslibColdAtoms.Doppler.transverseRate Γ Δ s u -
            PhyslibColdAtoms.Doppler.restRate Γ Δ s| ≤
      8 / 3 * u ^ 2 * PhyslibColdAtoms.Doppler.transverseRate Γ Δ s u
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.rate_freeze`

Error in the total photon rate when the atom is treated as at rest.

```lean
theorem PhyslibColdAtoms.Doppler.rate_freeze {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ u : ℝ) :
  (1 + 6 * s + 4 * (Δ / Γ) ^ 2) *
      |PhyslibColdAtoms.Doppler.movingRate Γ Δ s u - 6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s| ≤
    68 / 3 * u ^ 2 * PhyslibColdAtoms.Doppler.movingRate Γ Δ s u
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.diffusion_freeze`

Error in the recoil contribution to the growth of mean squared momentum
when the transverse and axial rates are frozen at zero velocity.

```lean
theorem PhyslibColdAtoms.Doppler.diffusion_freeze {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ u : ℝ) :
  (1 + 6 * s + 4 * (Δ / Γ) ^ 2) *
      |PhyslibColdAtoms.Doppler.movingDiffusion ħ k Γ Δ s u -
          PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s| ≤
    68 / 3 * u ^ 2 * PhyslibColdAtoms.Doppler.movingDiffusion ħ k Γ Δ s u
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`
