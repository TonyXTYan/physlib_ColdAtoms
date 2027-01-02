# Detector outcomes for two Bragg pulses at one momentum offset

Module `PhyslibColdAtoms.Scattering.KickDistribution`, source [`PhyslibColdAtoms/Scattering/KickDistribution.lean`](../../../PhyslibColdAtoms/Scattering/KickDistribution.lean).

## Overview

A pair has amplitudes `u` and `w` on the two incident modes. The detector
table keeps its full weight `‖u‖² + ‖w‖²`, including the events with a
single click or no clicks. This lets us sum weights across offsets without
giving a weakly populated mode the same influence as a strongly populated one.

## Key results

* `kickClicks_law` gives nonnegative weights with the incident total.
* `kickClicks_normalised` gives a probability law at any offset of positive weight.
* `clickProduct_kickClicks` gives the weighted product score, including the
  two single-atom terms that survive when just one detector fires.

## Hypotheses

Each local pulse is certified on its full momentum ladder. A click on rung
one scores `-1`. Any other rung and every missed detection score `+1`.
The two detectors have efficiency 85%, independently of each other, the
settings and the occupied rungs.

### `PhyslibColdAtoms.Scattering.kickClicks`

The nine click weights after independent losses at one offset.

```lean
def PhyslibColdAtoms.Scattering.kickClicks {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
noncomputable def kickClicks : Click → Click → ℝ :=
  lossyProb (17 / 20) (17 / 20) (BraggPair.outcome p q u w)
```

### `PhyslibColdAtoms.Scattering.kickClicks_law`

Every event has nonnegative weight, and all the incident weight is accounted for.

```lean
theorem PhyslibColdAtoms.Scattering.kickClicks_law {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click),
      0 ≤ PhyslibColdAtoms.Scattering.kickClicks p q u w i j) ∧
    ∑ i, ∑ j, PhyslibColdAtoms.Scattering.kickClicks p q u w i j = ‖u‖ ^ 2 + ‖w‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.kickClicks_normalised`

A positive incident weight is the common denominator for all nine probabilities.

```lean
theorem PhyslibColdAtoms.Scattering.kickClicks_normalised {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) (ht : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) :
  have Q := fun i j => PhyslibColdAtoms.Scattering.kickClicks p q u w i j / (‖u‖ ^ 2 + ‖w‖ ^ 2);
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1
```

Hypotheses:

- `ht : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2`

### `PhyslibColdAtoms.Scattering.clickProduct_kickClicks`

A double miss contributes the full incident weight times the probability
of two losses. A single miss retains the signed score on the other side.

```lean
theorem PhyslibColdAtoms.Scattering.clickProduct_kickClicks {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  PhyslibColdAtoms.Scattering.clickProduct (PhyslibColdAtoms.Scattering.kickClicks p q u w) =
    (17 / 20) ^ 2 * PhyslibQuantumMechanics.Bragg.BraggPair.jointScore p q u w +
        17 / 20 * (3 / 20) *
          (PhyslibQuantumMechanics.Bragg.BraggPair.singleScore p u w +
            PhyslibQuantumMechanics.Bragg.BraggPair.singleScore q u w) +
      (3 / 20) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)
```
