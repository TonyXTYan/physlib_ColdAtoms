# A finite-time Bell margin for a pair of transverse balls

Module `PhyslibColdAtoms.Scattering.TransverseSettling`, source [`PhyslibColdAtoms/Scattering/TransverseSettling.lean`](../../../PhyslibColdAtoms/Scattering/TransverseSettling.lean).

## Overview

In the radial reference state the probability of a ball depends only on its
size and its distance from the origin. The same symmetry holds for its
squared settling error. Forty-eight copies of the selected ball fit at the
same radius without overlap. Thus the full squared error divided by 48
bounds the error in one ball. This lets us retain a positive local weight
when allowing for the finite time of the measurement.

## Key results

* `transverse_nominal_weight` supplies the lower bound on the first ball
  from time 88 onwards.
* `selected_mismatch_le` bounds the difference of amplitudes at paired momenta
  by the distance to a symmetric packet.
* `transverse_by_88` gives a fraction of at least `1/2300` in the two balls
  and `S > 2.054` for every allowed perturbation.

## Hypotheses

The relative wave scatters from a unit hard sphere with unit kinetic
coefficient. The incoming amplitude differs from `shellBeam` by at most
`1/2000` in absolute L² norm. We select one distinguishable pair at fixed
total momentum in the balls of radius `1/32` at `(1/4, 0, 0)` and `(0, 1/4, 0)`
before choosing the settings. Ideal local splitters mix modes related by
reflection. Detection efficiency is 85% on both sides, independent of the
setting and outcome. Missed atoms score `+1`. The selected fraction describes
the momentum distribution before detection. The incident state already has
correlations. No production rate or laser implementation is assumed.

### `PhyslibColdAtoms.Scattering.transverse_nominal_weight`

The first ball contains enough of the scattered packet to tolerate a
small preparation error. The weight uses the unnormalised incident state.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_nominal_weight {t : ℝ} (ht : 88 ≤ t) :
  1 / 56000 ≤
    ∫ (K : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
            K‖ ^
        2
```

Hypotheses:

- `ht : 88 ≤ t`

### `PhyslibColdAtoms.Scattering.selected_mismatch_le`

Two disjoint regions count each error once. The reference packet `y`
needs to be symmetric only on the paired modes.

```lean
theorem PhyslibColdAtoms.Scattering.selected_mismatch_le {A : Set PhyslibColdAtoms.Scattering.Space3}
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (hA : MeasurableSet A) (hd : Disjoint A (⇑T '' A))
  (x y : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (he :
    ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A,
      ↑↑y (T k) = ↑↑y k) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖↑↑x k - ↑↑x (T k)‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2
```

Hypotheses:

- `hA : MeasurableSet A`
- `hd : Disjoint A (⇑T '' A)`
- `he : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A, ↑↑y (T k) = ↑↑y k`

### `PhyslibColdAtoms.Scattering.transverse_by_88`

By time 88 the selected fraction and the CHSH margin both have positive
lower bounds, even for asymmetric errors in the input. The test retains
every trial of the selected pair, including missed detections.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_by_88 {t : ℝ} (ht : 88 ≤ t)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  have p :=
    PhyslibColdAtoms.Scattering.branchWeight
      (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
      ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k);
  0 < p ∧
    ‖x‖ ^ 2 / 2300 ≤ p ∧
      2.054 <
        PhyslibColdAtoms.Scattering.selectedTrialS PhyslibColdAtoms.Scattering.transverseRegion
          PhyslibColdAtoms.Scattering.swapTransverse x
```

Hypotheses:

- `ht : 88 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000`
