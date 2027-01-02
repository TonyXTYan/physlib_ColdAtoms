# A central collision preserves the Bell value for opposite momenta

Module `PhyslibColdAtoms.Scattering.ParityContrast`, source [`PhyslibColdAtoms/Scattering/ParityContrast.lean`](../../../PhyslibColdAtoms/Scattering/ParityContrast.lean).

## Overview

Let `P` reverse relative momentum. At the fixed splitter settings, the loss of contrast
is `‖g - P g‖² / (2 ‖g‖²)` for a nonzero packet `g`. The collision commutes with `P` and
preserves distances between packets. Hence this measurement gives the incident CHSH
value at every time, including for asymmetric packets. A violation at these settings
is already present in the incoming state.

## Key results

* `oppositeTrialS_parity` expresses the Bell value through the distance to the reversed packet.
* `LongTail.oppositeTrialS_measuredFlight` proves that the Bell value is constant throughout
  the collision.

## Hypotheses

A central potential bounded outside its core with `|U(r)| ≤ D/r⁶` at large radius, and a
positive kinetic coefficient. The ideal splitters pair all opposite momenta at the fixed
phases of `oppositeTrialS`. Each detector has efficiency 85% and a missed atom scores `+1`.
The physical measurement requires positive pair weight.

### `PhyslibColdAtoms.Scattering.opposite_mismatch`

Both halves of momentum space contribute equally to the squared distance from the
packet obtained by reversing every momentum.

```lean
theorem PhyslibColdAtoms.Scattering.opposite_mismatch (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ∫ (K : PhyslibColdAtoms.Scattering.Space3),
      ‖↑↑g K - ↑↑g (-K)‖ ^ 2 ∂PhyslibColdAtoms.Scattering.halfVolume =
    ‖g - (PhyslibColdAtoms.Scattering.turnedOp (LinearIsometryEquiv.neg ℝ)) g‖ ^ 2 / 2
```

### `PhyslibColdAtoms.Scattering.oppositeTrialS_parity`

At the fixed phases the contrast of any nonzero input is determined by parity.

```lean
theorem PhyslibColdAtoms.Scattering.oppositeTrialS_parity (g : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (hg : 0 < ‖g‖) :
  PhyslibColdAtoms.Scattering.oppositeTrialS g =
    2 * √2 * (17 / 20) ^ 2 *
        (1 -
          ‖g - (PhyslibColdAtoms.Scattering.turnedOp (LinearIsometryEquiv.neg ℝ)) g‖ ^ 2 /
            (2 * ‖g‖ ^ 2)) +
      2 * (1 - 17 / 20) ^ 2
```

Hypotheses:

- `hg : 0 < ‖g‖`

### `PhyslibColdAtoms.Scattering.LongTail.oppositeTrialS_measuredFlight`

For every incident state, the Bell value of the full opposite-momentum measurement
at any time equals its incident value. The zero vector maps to itself by norm preservation.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.oppositeTrialS_measuredFlight
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.oppositeTrialS
      (PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g) =
    PhyslibColdAtoms.Scattering.oppositeTrialS g
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
