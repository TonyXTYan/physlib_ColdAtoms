# How well does the rate at rest predict a run of cooling cycles?

Module `PhyslibColdAtoms.Trap.CoolingRun`, source [`PhyslibColdAtoms/Trap/CoolingRun.lean`](../../../PhyslibColdAtoms/Trap/CoolingRun.lean).

## Overview

At maximum linear damping the total rate at rest is a quarter of a
photon per lifetime. During 50 lifetimes the estimate at rest is 12.5
photons. Re-evaluating the six-beam rate after every cycle changes the
expected count by less than 0.0001 for sufficiently small kicks.

Up to and including the 75th kick the shift stays within 1/30 of a
linewidth. The rate is at most 0.2502 in this interval. Stop the clock
after 76 events to bound the probability of ever leaving the interval.
Use the second moment of the stopped count to control the quadratic
rate correction. On exceptional paths use a cap valid at every speed.

## Key results

* `CoolingRun.count_bound` bounds the probability of reaching 76 cycles.
* `CoolingRun.exit` bounds the probability of an excursion at any time.
* `CoolingRun.mean_sharp` bounds the bias of using the scattering rate at rest.

## Hypotheses

The model has six equal beams with shared saturation, axial motion,
zero magnetic field, detuning −1/2 and saturation 1/3 per beam. It
assumes instantaneous stationary rates at the current velocity. Counts
obey the crossing equation of `JumpLaw`. The atom starts from rest and
each completed cycle changes the Doppler shift by at most 2/4500 of a
linewidth. No independence or symmetry of the steps is needed. The
intensity cap here does not apply to a coherently driven single atom
just because it has the same mean rate at rest.

### `PhyslibColdAtoms.Doppler.Recoil.cycleRate`

Total photon rate after the observed number of completed cycles.
A detector need not see these photons.

```lean
def PhyslibColdAtoms.Doppler.Recoil.cycleRate.{u_1} {Ω : Type u_1} (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ)
  (t : ℝ) (ω : Ω) : ℝ
```

Definition:

```lean
def cycleRate (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  movingRate 1 (-1 / 2) (1 / 3) (u (N t ω) ω)
```

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun`

A 50-lifetime run in the six-beam model, with arbitrary allowed
changes in velocity at the completed cycles.

```lean
structure PhyslibColdAtoms.Doppler.Recoil.CoolingRun.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (P : MeasureTheory.Measure Ω) (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ) : Prop
```

Definition:

```lean
structure CoolingRun (P : Measure Ω) (N : ℝ → Ω → ℕ) (u : ℕ → Ω → ℝ) : Prop where
  /-- Evaluate crossing fluxes at the rate after the preceding cycles. -/
  law : JumpLaw P N (cycleRate N u) 50
  /-- Initially the atom is at rest. -/
  rest : ∀ ω, u 0 ω = 0
  /-- The step is bounded for each completed cycle. -/
  step : ∀ ω j, j < N 50 ω → |u (j + 1) ω - u j ω| ≤ 2 / 4500
```

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun.local_rate`

Rate envelope before the threshold, regardless of the directions of
the preceding kicks.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.CoolingRun.local_rate.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ} {t : ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u) (ht : t ∈ Set.Icc 0 50) {ω : Ω}
  (hn : N t ω < 76) :
  1 / 4 ≤ PhyslibColdAtoms.Doppler.Recoil.cycleRate N u t ω ∧
    PhyslibColdAtoms.Doppler.Recoil.cycleRate N u t ω ≤ (1 + 1 / 1350) / 4
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u`
- `ht : t ∈ Set.Icc 0 50`
- `hn : N t ω < 76`

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun.count_bound`

Fewer than one in 10³³ runs reach 76 completed cycles. Below that
threshold the motion itself preserves the tighter rate cap.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.CoolingRun.count_bound.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] (h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u) :
  PhyslibColdAtoms.Doppler.Recoil.countTail P N 76 50 < 1 / 10 ^ 33
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u`

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun.exit`

Excursions beyond 1/30 of a linewidth require at least 76 cycles.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.CoolingRun.exit.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] (h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u) :
  P.real (PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) < 1 / 10 ^ 33
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u`

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun.mean_sharp`

Allowing every recoil to shift the next rate changes the expected
number of photons from 12.5 by less than one ten-thousandth of a photon.
The estimate includes paths which leave the controlled interval.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.CoolingRun.mean_sharp.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] (h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u) :
  MeasureTheory.Integrable (fun ω => ↑(N 50 ω)) P ∧ |∫ (ω : Ω), ↑(N 50 ω) ∂P - 25 / 2| < 1 / 10000
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u`

### `PhyslibColdAtoms.Doppler.Recoil.CoolingRun.mean`

With the rate updated after each kick, the expectation differs
from the frozen prediction of 12.5 photons by less than 0.01.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.CoolingRun.mean.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] (h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u) :
  MeasureTheory.Integrable (fun ω => ↑(N 50 ω)) P ∧ |∫ (ω : Ω), ↑(N 50 ω) ∂P - 25 / 2| < 1 / 100
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N u`
