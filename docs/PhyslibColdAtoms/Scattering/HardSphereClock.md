# A sufficient time for a hard-sphere packet

Module `PhyslibColdAtoms.Scattering.HardSphereClock`, source [`PhyslibColdAtoms/Scattering/HardSphereClock.lean`](../../../PhyslibColdAtoms/Scattering/HardSphereClock.lean).

## Overview

The unit hard sphere scatters the finite-width radial beam `shellBeam`. In the
units where the kinetic phase is `exp(-i t |K|²)`, the measured momenta after
removing this phase are within `3.872 × 10¹⁰ / t` in relative L² norm of the
asymptotic state. The estimate is conservative. It uses the largest of the bounds
on two derivatives, the same in every direction and over the entire band.

## Key results

* `shellBeam_settling` gives a relative error at every positive time.
* `hardSphere_clock` gives an entirely numerical sufficient time. For
  `t ≥ 310000000000` the relative error is at most `1/8`. The actual
  finite-time momentum measurement gives `S > 2`, including a neighbourhood
  of incoming states that need not have inversion symmetry.
* `shellBeam_trial_all_times` separates this settling estimate from the
  violation itself. Inversion symmetry suffices at every time even with
  a relative input perturbation of up to `1/7`.

## Hypotheses

The relative momentum state describes one pair at fixed total momentum.
Analysers pair `K` with `-K` in opposite half-spaces with phases `(0, π/2)`
and `(3π/4, 5π/4)`. Detection is independent with equal efficiency 85%.
A missed atom gets `+1`. The nominal incident wave already has even parity.
The result neither attributes entanglement generation to the collision nor
gives the earliest possible violation.

### `PhyslibColdAtoms.Scattering.shellInput`

The initial relative momentum state. Its scale cancels from the trial probabilities.

```lean
def PhyslibColdAtoms.Scattering.shellInput : PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def shellInput : SquareIntegrable := shellBeam_isPacket.memLp.toLp shellBeam
```

### `PhyslibColdAtoms.Scattering.sphereMeasurement`

The finite-time relative momentum of a state incident on a unit hard sphere.

```lean
def PhyslibColdAtoms.Scattering.sphereMeasurement (t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) : PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def sphereMeasurement (t : ℝ) (g : SquareIntegrable) : SquareIntegrable :=
  let S := hardSphere 1 (by norm_num)
  LongTail.measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) t g
```

### `PhyslibColdAtoms.Scattering.shellDistance`

Distance between the nominal packet and the asymptotic packet in the frame
that removes the free phase.

```lean
def PhyslibColdAtoms.Scattering.shellDistance (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shellDistance (t : ℝ) : ℝ :=
  let S := hardSphere 1 (by norm_num)
  ‖LongTail.settled S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) t shellInput -
    LongTail.scatteringOperator S.core_lt_ofShortRange S.tail_ofShortRange shellInput‖
```

### `PhyslibColdAtoms.Scattering.shellInput_lower`

A lower bound on the amplitude scale of the incident beam.

```lean
theorem PhyslibColdAtoms.Scattering.shellInput_lower : 1 / 8 ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖
```

### `PhyslibColdAtoms.Scattering.shellBeam_settling`

The inverse-time bound has no unknown constants. The time unit sets
the sphere radius and the kinetic coefficient to one.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_settling {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.shellDistance t / ‖PhyslibColdAtoms.Scattering.shellInput‖ ≤
    38720000000 / t
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.shellBeam_trial_all_times`

The time to settle is not needed to see a violation for this beam.
The incident state already has inversion symmetry.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_trial_all_times (t : ℝ)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg :
    ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ / 7) :
  2 < PhyslibColdAtoms.Scattering.oppositeTrialS (PhyslibColdAtoms.Scattering.sphereMeasurement t g)
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ / 7`

### `PhyslibColdAtoms.Scattering.hardSphere_clock`

The nominal packet is within an eighth of its final momenta by this time.
Every nearby incoming state, even if asymmetric, gives a violation. The second
conclusion uses parity of the nominal input alone.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_clock {t : ℝ} (ht : 310000000000 ≤ t) :
  PhyslibColdAtoms.Scattering.shellDistance t ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ / 8 ∧
    ∀ (g : PhyslibColdAtoms.Scattering.SquareIntegrable),
      ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ / 7 →
        2 <
          PhyslibColdAtoms.Scattering.oppositeTrialS
            (PhyslibColdAtoms.Scattering.sphereMeasurement t g)
```

Hypotheses:

- `ht : 310000000000 ≤ t`
