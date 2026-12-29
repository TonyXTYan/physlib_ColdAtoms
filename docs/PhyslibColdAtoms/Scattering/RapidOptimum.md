# Lower limit on sufficient trial counts with the endpoint estimate

Module `PhyslibColdAtoms.Scattering.RapidOptimum`, source [`PhyslibColdAtoms/Scattering/RapidOptimum.lean`](../../../PhyslibColdAtoms/Scattering/RapidOptimum.lean).

## Overview

With the inverse seventh power bound on squared flight error,
724,811,744,429 pairs cannot meet the tuned inequality. This includes
every permitted width and turn count, every positive time and every
setting of the four positive error parameters. The next integer
is attained by a single strip. The same method places an upper limit
on the CHSH excess floor.

## Key results

* `StripDesign.Tuned.rapid_count_bound` gives the common lower bound
  on the sufficient integer count.
* `StripDesign.Tuned.rapid_excess_bound` bounds all guaranteed floors
  under this analysis.

## Hypotheses

Centred symmetric turns inside the detuning interval, common positive
phase half-width at most 0.3 radians and the stated hard-sphere
allowance including preparation error. The comparison uses the two
available second moment bounds for the shared-calibration experiment.
It constrains these estimates alone.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.rapid_count_bound`

Lower bound across the whole family using the inverse seventh
power allowance. The threshold is for a prespecified product test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.rapid_count_bound
  {D : PhyslibColdAtoms.Scattering.StripDesign} (E : D.Tuned D.rapid) {n : ℕ}
  (hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2) : 724811744430 ≤ n
```

Hypotheses:

- `hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.rapid_excess_bound`

Upper limit on the excess floor under the same rule.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.rapid_excess_bound
  {D : PhyslibColdAtoms.Scattering.StripDesign} (E : D.Tuned D.rapid) :
  E.fraction * E.z < 10486643011932e-21
```
