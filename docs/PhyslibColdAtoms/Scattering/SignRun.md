# Minimum certified run for the Bragg sign test

Module `PhyslibColdAtoms.Scattering.SignRun`, source [`PhyslibColdAtoms/Scattering/SignRun.lean`](../../../PhyslibColdAtoms/Scattering/SignRun.lean).

## Overview

Use one strip at time 1137.88 with phase half-width 0.003555875.
The sign test needs 333,885,285,084 incident pairs under the stated
inequalities. This saves 390,926,459,346 pairs compared with the
product rule at the same geometry. Choosing time 1166.16 instead
raises the guaranteed CHSH excess slightly.

A smaller integer satisfying the separation condition would put the
product-test threshold below its known minimum. This comparison
uses only the second sign-budget inequality. The exhibited design
also meets the first one.

## Key results

* `StripDesign.sign_minimum` proves minimality across four analytic
  estimates, including the two tuned flight allowances.
* `StripDesign.sign_single` rules out multiple strips throughout the
  lower range of sufficient counts.
* `StripDesign.Tuned.multi_sign_count` gives a stronger lower bound
  for a tuned estimate with three or more strips.
* `StripDesign.sign_trial` attains the count at time 1137.88.
* `StripDesign.sign_signal` gives 333,887,758,169 pairs at time 1166.16.

## Hypotheses

The comparison covers positive times and centred symmetric strips of
phase half-width h in (0,0.3], with outer turn M obeying 2πM + h ≤ t/320000.
It concerns these sufficient inequalities alone. Use the correlated
shell input with at most 10⁻⁹ L² error, distinguishable unit masses,
unit sphere, ℏ = 1, and the stated momentum box. Fix one coherent
filter and one calibration per arm. The square pulses drive the full
ladders without further interaction or emission. Each detector is
independently 85% efficient. Keep every incident pair. Prespecify n
and the sign rule, with independent identically distributed trials,
independent fair settings and a local hidden-variable null.

### `PhyslibColdAtoms.Scattering.StripDesign.sign_count`

The earlier single strip meets both sign conditions at this count.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_count :
  PhyslibColdAtoms.Scattering.BellLaw.SignBudget 333885285084
    PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.fraction
    PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.z
    PhyslibColdAtoms.Scattering.StripDesign.rapidTrialEstimate.v
```

### `PhyslibColdAtoms.Scattering.StripDesign.sign_minimum`

The least integer meeting the sign-test inequalities for any
eligible geometry with any of the four estimates. This is a minimum
of sufficient counts. Physical necessity is outside this comparison.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_minimum :
  IsLeast {n | ∃ D, D.MeetsSignBudget n} 333885285084
```

### `PhyslibColdAtoms.Scattering.StripDesign.sign_single`

Any geometry clearing the sign conditions at this count or below,
including every optimal one, has just the central strip.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_single {D : PhyslibColdAtoms.Scattering.StripDesign}
  {n : ℕ} (h : D.MeetsSignBudget n) (hn : n ≤ 360372980986) : D.radius = 0
```

Hypotheses:

- `h : D.MeetsSignBudget n`
- `hn : n ≤ 360372980986`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.multi_sign_count`

With any tuned allowance and three or more strips the count
inequalities require more than 2.20 trillion incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.multi_sign_count
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J)
  (hr : D.radius ≠ 0) {n : ℕ}
  (h : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n E.fraction E.z E.v) : 2206518489583 < n
```

Hypotheses:

- `hr : D.radius ≠ 0`
- `h : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n E.fraction E.z E.v`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_trial`

One strip attains the minimum certified count while retaining
the same joint admission and all-pair excess as the product test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_trial
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  140373411654389e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 1137.88 g) ∧
    2 + 1048660250826e-20 < Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 333885285084)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_signal`

The design tuned for the higher excess floor uses the same
physical width and decision rule at a slightly later time.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_signal
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ⋯ ν p q hs hg;
  140375352201986e-21 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 1166.16 g) ∧
    2 + 1048664301192e-20 < Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 333887758169)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
