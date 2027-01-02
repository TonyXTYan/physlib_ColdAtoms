# Attaining the minimum with one fixed strip

Module `PhyslibColdAtoms.Scattering.TunedRun`, source [`PhyslibColdAtoms/Scattering/TunedRun.lean`](../../../PhyslibColdAtoms/Scattering/TunedRun.lean).

## Overview

One strip at flight time 8208.8 has phase half-width 0.0256525.
With four suitably chosen auxiliary parameters, 782,312,311,036
pairs suffice. No smaller integer meets the same trial inequality
for any allowed geometry and parameters.

For the largest guaranteed excess use the same physical filter at
time 8616.8931632. The excess floor then lies between
1.009237742745 × 10⁻⁸ and 1.009237742746 × 10⁻⁸, with the upper
limit valid throughout the family. Both plans keep the same total
momentum box and the same four phases as the time 8000 plan.

## Key results

* `StripDesign.trialEstimate` and `StripDesign.signalEstimate`
  certify rational parameters for the two plans.
* `StripDesign.tuned_minimum` gives the least sufficient count
  across the tuned, rounded and long-flight rules.
* `StripDesign.signal_bounds` brackets the best excess floor.
* `StripDesign.tuned_run` and `StripDesign.signal_run` give the
  observed scores and the exact tests on all pairs.

## Hypotheses

One distinguishable pair, unit masses, unit sphere and ℏ = 1.
The common correlated relative shell is accurate to 10⁻⁹ in L².
Any setting-independent source in the allowed box is permitted.
Use coherent local filters, a fixed calibrated pulse per arm scanned
at two phases, full ladders, no further interactions or spontaneous
emission and independent 85% detection. Count misses and rejections.
Choose one time, multiplier and count before collecting independent
identically distributed trials with independent fair settings.
Each testing error is at most 5% against a local hidden-variable
null. Optimality applies only to the stated sufficient inequalities.

### `PhyslibColdAtoms.Scattering.StripDesign.trialPlan`

A single strip attaining the minimum integer count.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.trialPlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def trialPlan : StripDesign := atTime 8208.8 (by norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.signalPlan`

A single strip approaching the best excess floor to within 10⁻²⁰.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.signalPlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def signalPlan : StripDesign := atTime 8616.8931632 (by norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.trialEstimate`

Four positive parameters and the corresponding conservative bounds
at the minimum-count design. The moment allows a finite decimal bet.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.trialEstimate :
  PhyslibColdAtoms.Scattering.StripDesign.trialPlan.Tuned
```

Definition:

```lean
def trialEstimate : Tuned trialPlan where
  T := 1.90551471149325
  δ := 0.0001765593212407
  ρ := 0.006699837176979
  z := 0.072130537727623
  v := 0.072130537727623 / (16 * 0.012160087500999)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := ⟨566.66596541, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  mismatch := ⟨4.32423795, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  solo := ⟨31.79776543, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  scan := ⟨0.00939572, by norm_num, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.signalEstimate`

Parameters for the slightly longer flight with a higher excess.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.signalEstimate :
  PhyslibColdAtoms.Scattering.StripDesign.signalPlan.Tuned
```

Definition:

```lean
def signalEstimate : Tuned signalPlan where
  T := 1.9059859622545706
  δ := 0.0001861695660230
  ρ := 0.0066695923462992
  z := 0.0721191988210177
  v := 0.0721191988210177 / (16 * 0.0121567901546465)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := ⟨609.437120457248, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  mismatch := ⟨4.879877100451, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  solo := ⟨34.193588401563, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  scan := ⟨0.009648045553, by norm_num, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.trial_count`

The minimum-count plan reaches the required threshold.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.trial_count :
  1536 *
      PhyslibColdAtoms.Scattering.StripDesign.trialEstimate.v
        PhyslibColdAtoms.Scattering.StripDesign.trialPlan.cubic ≤
    782312311036 * PhyslibColdAtoms.Scattering.StripDesign.trialEstimate.fraction *
      PhyslibColdAtoms.Scattering.StripDesign.trialEstimate.z
          PhyslibColdAtoms.Scattering.StripDesign.trialPlan.cubic ^
        2
```

### `PhyslibColdAtoms.Scattering.StripDesign.tuned_minimum`

Least sufficient count for any of the three analytic estimates,
including all choices of the four positive tuning parameters.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tuned_minimum :
  IsLeast
    {n |
      ∃ D,
        D.Eligible ∧ 1536 ≤ ↑n * D.rate ∨
          D.Ready ∧ 1536 ≤ ↑n * D.shortRate ∨
            ∃ E, 1536 * E.v D.cubic ≤ ↑n * E.fraction * E.z D.cubic ^ 2}
    782312311036
```

### `PhyslibColdAtoms.Scattering.StripDesign.signal_bounds`

A feasible excess floor and a common upper bound on all such floors.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.signal_bounds :
  1009237742745e-20 <
      PhyslibColdAtoms.Scattering.StripDesign.signalEstimate.fraction *
        PhyslibColdAtoms.Scattering.StripDesign.signalEstimate.z
          PhyslibColdAtoms.Scattering.StripDesign.signalPlan.cubic ∧
    ∀ (D : PhyslibColdAtoms.Scattering.StripDesign) (E : D.Tuned),
      E.fraction * E.z D.cubic < 1009237742746e-20
```

### `PhyslibColdAtoms.Scattering.StripDesign.tuned_run`

At time 8208.8 the minimum count works with any permitted moving
source, using the stated decimal multiplier exactly.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tuned_run
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.timedLaw ν p q hs hg 8208.8 ⋯;
  139905632268226e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 8208.8 g) ∧
    2 + 1009146848663e-20 < Q.chsh ∧
      L.ControlsErrors Q
        (PhyslibColdAtoms.Scattering.BellLaw.productReject 12160087500999e-15 782312311036)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.signal_run`

Keep the same filters and source box, and use the time, multiplier
and count for the larger guaranteed excess.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.signal_run
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.timedLaw ν p q hs hg 8616.8931632 ⋯;
  139940232177281e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 8616.8931632 g) ∧
    2 + 1009237742745e-20 < Q.chsh ∧
      L.ControlsErrors Q
        (PhyslibColdAtoms.Scattering.BellLaw.productReject 121567901546465e-16 782454025667)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
