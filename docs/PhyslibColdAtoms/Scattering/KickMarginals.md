# No signalling at a fixed momentum offset

Module `PhyslibColdAtoms.Scattering.KickMarginals`, source [`PhyslibColdAtoms/Scattering/KickMarginals.lean`](../../../PhyslibColdAtoms/Scattering/KickMarginals.lean).

## Overview

The incident weight and each local signed score determine the two local
outcome weights before loss. Independent losses add a third outcome, a
missed atom. All three marginal weights are unchanged if the other station
changes its pulse, even when the incident weight vanishes.

## Key results

* `kickClicks_left` keeps the first marginal fixed when the second pulse changes.
* `kickClicks_right` keeps the second marginal fixed when the first pulse changes.

## Hypotheses

The two incident amplitudes and the local pulse stay fixed. Both remote
pulses meet the calibration bounds, possibly at different target phases.
Each detector has efficiency 85%, independent of the settings, the outcome
and the other detector. All momentum rungs count.

### `PhyslibColdAtoms.Scattering.kickClicks_left`

At a fixed offset the unnormalised weight of each first-station event,
including a miss, is independent of the second pulse.

```lean
theorem PhyslibColdAtoms.Scattering.kickClicks_left {α β β' : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β)
  (q' : PhyslibQuantumMechanics.Bragg.CertifiedPulse β') (u w : ℂ)
  (i : PhyslibQuantumMechanics.Bell.Click) :
  ∑ j, PhyslibColdAtoms.Scattering.kickClicks p q u w i j =
    ∑ j, PhyslibColdAtoms.Scattering.kickClicks p q' u w i j
```

### `PhyslibColdAtoms.Scattering.kickClicks_right`

At a fixed offset the unnormalised weight of each second-station event,
including a miss, is independent of the first pulse.

```lean
theorem PhyslibColdAtoms.Scattering.kickClicks_right {α α' β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (p' : PhyslibQuantumMechanics.Bragg.CertifiedPulse α')
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ)
  (j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ i, PhyslibColdAtoms.Scattering.kickClicks p q u w i j =
    ∑ i, PhyslibColdAtoms.Scattering.kickClicks p' q u w i j
```
