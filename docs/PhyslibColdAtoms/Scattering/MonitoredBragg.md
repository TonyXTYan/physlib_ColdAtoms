# Repeated inspections at the single-strip Bragg design

Module `PhyslibColdAtoms.Scattering.MonitoredBragg`, source [`PhyslibColdAtoms/Scattering/MonitoredBragg.lean`](../../../PhyslibColdAtoms/Scattering/MonitoredBragg.lean).

## Overview

Keep the original flight time, calibration, stake and decision threshold.
An observer can stop whenever the running product first reaches 20.
The false-alarm probability is at most 5% under the conditional local
model. By the old product horizon, the probability of missing the given
alternative is also at most 5%.

## Key results

* `StripDesign.rapid_monitored` gives the uniform power guarantee for the
  calibrated family and the crossing guarantee for a local null with memory.
* `StripDesign.monitorExample` fixes nominal pulses, the uniform momentum
  box and the exact shell input.
* `StripDesign.monitorExample_power` gives the numerical monitor for this law.

## Hypotheses

The null has uniform settings given the past and hidden response tables.
The alternative uses independent shots of a common law, one distinguishable
pair per trial, the unit sphere, unit masses, the allowed momentum box, the
shell preparation tolerance, full pulse ladders and independent 85% detection.
The result is for the product rule. No claim about repeated use of a
fixed-sample sign test is made.

### `PhyslibColdAtoms.Scattering.StripDesign.monitorBet`

The stake in the fixed-horizon product test at time 1137.88.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.monitorBet : ℝ
```

Definition:

```lean
def monitorBet : ℝ := 0.0126302284150598
```

### `PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem`

The fixed multiplier is a permissible predictable stake.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem :
  PhyslibColdAtoms.Scattering.StripDesign.monitorBet ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Scattering.StripDesign.monitored_power`

The probability of no threshold crossing by the old product horizon
is bounded by the original terminal miss probability.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.monitored_power
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  2 + 1048660250826e-20 < Q.chsh ∧
    (MeasureTheory.Measure.infinitePi fun x => Q.shot).real
        {u |
          ∀ i ≤ 724811744430,
            PhyslibColdAtoms.Scattering.BellLaw.monitored
                PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem i u <
              20} ≤
      1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_monitored`

The same rule controls false alarms under the conditional local null
and misses under the specified physical alternative.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_monitored
  (μ : MeasureTheory.Measure (ℕ → PhyslibColdAtoms.Scattering.BellLaw.Shot))
  [MeasureTheory.IsProbabilityMeasure μ]
  (hl : PhyslibColdAtoms.Scattering.BellLaw.run.Local μ (1 / 4))
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  μ.real
        {u |
          ∃ i,
            20 ≤
              PhyslibColdAtoms.Scattering.BellLaw.monitored
                PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem i u} ≤
      1 / 20 ∧
    (MeasureTheory.Measure.infinitePi fun x => Q.shot).real
        {u |
          ∀ i ≤ 724811744430,
            PhyslibColdAtoms.Scattering.BellLaw.monitored
                PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem i u <
              20} ≤
      1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hl : PhyslibColdAtoms.Scattering.BellLaw.run.Local μ (1 / 4)`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.monitorExample`

A concrete source with variation in all three momentum components.
The two nominal pulses are scanned at the four prescribed phases.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.monitorExample : PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def monitorExample : BellLaw :=
  earlyLaw (t := 1137.88) (by norm_num) short.source (.nominal 0) (.nominal 0)
    short.source_allowed (g := shellInput) (by norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.monitorExample_power`

At the nominal calibration, the complete recorded correlation still
violates CHSH and the monitored miss probability is at most five per cent.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.monitorExample_power :
  2 + 1048660250826e-20 < PhyslibColdAtoms.Scattering.StripDesign.monitorExample.chsh ∧
    (MeasureTheory.Measure.infinitePi fun x =>
            PhyslibColdAtoms.Scattering.StripDesign.monitorExample.shot).real
        {u |
          ∀ i ≤ 724811744430,
            PhyslibColdAtoms.Scattering.BellLaw.monitored
                PhyslibColdAtoms.Scattering.StripDesign.monitorBet_mem i u <
              20} ≤
      1 / 20
```
