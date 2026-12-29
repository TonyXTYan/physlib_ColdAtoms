# Four calibrated Bragg measurements on a coherent pair

Module `PhyslibColdAtoms.Scattering.LadderScore`, source [`PhyslibColdAtoms/Scattering/LadderScore.lean`](../../../PhyslibColdAtoms/Scattering/LadderScore.lean).

## Overview

Each of the four pulses acts on a whole momentum ladder. Rung one
is the only negative port. Population on every other rung stays in the
normalisation. The signed vectors for the two atoms belong to one tensor
product, so a local setting is represented by the same vector in both
correlations that use it.

## Key results

* `ladderScore` includes independent 85% detection and a score of +1 for
  a miss.
* `ladderScore_lower` gives a lower bound on the weighted CHSH score
  for any complex amplitudes on the two paired inputs.

## Hypotheses

The two incident branches occupy rungs 00 and 11. Each pulse satisfies
the square-pulse calibration, detuning and gap bounds of
`CertifiedPulse`. The two ladders evolve independently. The effective
model has no spontaneous emission.

### `PhyslibColdAtoms.Scattering.ladderScore`

Weighted product of the two detector scores. A detector miss gives
`+1`, so the two terms for a single miss use the local scores.

```lean
def PhyslibColdAtoms.Scattering.ladderScore {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) : ℝ
```

Definition:

```lean
def ladderScore {α β : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) : ℝ :=
  (17/20)^2 * jointScore p q u w +
  (17/20)*(3/20)*(singleScore p u w + singleScore q u w) +
  (3/20)^2 * (‖u‖^2 + ‖w‖^2)
```

### `PhyslibColdAtoms.Scattering.ladderScore_lower`

A local bound independent of the offset. The amplitudes can have
unequal moduli, arbitrary relative phase or zero weight.

```lean
theorem PhyslibColdAtoms.Scattering.ladderScore_lower (a : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0)
  (b : PhyslibQuantumMechanics.Bragg.CertifiedPulse (Real.pi / 2))
  (c : PhyslibQuantumMechanics.Bragg.CertifiedPulse (3 * Real.pi / 4))
  (d : PhyslibQuantumMechanics.Bragg.CertifiedPulse (5 * Real.pi / 4)) (u w : ℂ) :
  2.0698 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - 2.555 * ‖u - w‖ ^ 2 ≤
    PhyslibColdAtoms.Scattering.ladderScore a c u w +
          PhyslibColdAtoms.Scattering.ladderScore a d u w +
        PhyslibColdAtoms.Scattering.ladderScore b c u w -
      PhyslibColdAtoms.Scattering.ladderScore b d u w
```
