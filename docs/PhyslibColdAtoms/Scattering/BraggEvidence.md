# Sufficient incident-pair counts for two Bragg Bell tests

Module `PhyslibColdAtoms.Scattering.BraggEvidence`, source [`PhyslibColdAtoms/Scattering/BraggEvidence.lean`](../../../PhyslibColdAtoms/Scattering/BraggEvidence.lean).

## Overview

For every local null and each permitted Bragg law, the false-alarm and
miss probabilities of each stated test are at most 5% separately. The
win-rate test uses the lower bound on the expectation alone. The product
test also uses the scarcity of disagreements.

At the 901-strip design time, 1.07 × 10²⁴ trials suffice for the win
rate and 1.2 × 10¹⁵ for a product using the admission bound alone. The
fourth correlation and detector efficiency sharpen the product guarantee
to 5 × 10¹⁴ incident pairs. These are three separate fixed tests.

## Key results

* `central_rate_test` and `central_product_test` give counts on the
  original interval from 10⁸ to 10⁹.
* `phaseStrip_rate_test` gives the win-rate count for 901 strips.
* `phaseStrip_admission_test` uses the double-miss bound.
* `phaseStrip_product_test` includes the fourth-setting disagreement bound.

## Hypotheses

Use one distinguishable pair per trial, equal unit masses, zero total
momentum, unit hard sphere and ℏ = 1. The incoming shell is correlated,
with absolute L² preparation error at most 10⁻⁹. Coherent filters precede
independent fair settings. The two calibrated stationary square pulses
act independently after the flight for 1600π model time units without
interaction or spontaneous emission. Detection is independently 85%
efficient on each side. The choice of test and number of trials are
fixed in advance. Both hypotheses use independent, identically distributed
trials. The results give neither necessary counts nor a source rate.

### `PhyslibColdAtoms.Scattering.BellLaw.ControlsErrors`

False alarm under the local law L and miss under the alternative Q
each have probability at most 5%, with the same rejection region R.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.ControlsErrors (L Q : PhyslibColdAtoms.Scattering.BellLaw)
  {n : ℕ} (R : Set (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)) : Prop
```

Definition:

```lean
def BellLaw.ControlsErrors (L Q : BellLaw) {n : ℕ} (R : Set (Fin n → Shot)) : Prop :=
  (L.trials n).real R ≤ 1/20 ∧ (Q.trials n).real Rᶜ ≤ 1/20
```

### `PhyslibColdAtoms.Scattering.centralTrialLaw`

The law at one fixed time in the original flight interval, with the central strip only.

```lean
def PhyslibColdAtoms.Scattering.centralTrialLaw (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def centralTrialLaw (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  central.bellLaw a b c d (sphereMeasurement t g) (central_admission ht hu hg).1
```

### `PhyslibColdAtoms.Scattering.phaseStripTrialLaw`

The full trial law for all 901 strips at the design time.

```lean
def PhyslibColdAtoms.Scattering.phaseStripTrialLaw (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def phaseStripTrialLaw (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  strips.bellLaw a b c d (sphereMeasurement 1000000000 g) (phaseWindow_admission hg).1
```

### `PhyslibColdAtoms.Scattering.central_rate_test`

With a guaranteed excess 4 × 10⁻¹⁵, the fixed win-rate test needs at
most 24 × 10³⁰ independent trials to attain the two error bounds.

```lean
theorem PhyslibColdAtoms.Scattering.central_rate_test (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.centralTrialLaw a b c d ht hu hg)
    (PhyslibColdAtoms.Scattering.BellLaw.rateReject (4 / 10 ^ 15) (24 * 10 ^ 30))
```

Hypotheses:

- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.central_product_test`

The central-strip product with b = 0.00875 controls both errors
at 2.7 × 10¹⁸ incident pairs throughout the original flight interval.

```lean
theorem PhyslibColdAtoms.Scattering.central_product_test (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.centralTrialLaw a b c d ht hu hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 875e-5 (27 * 10 ^ 17))
```

Hypotheses:

- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.phaseStrip_rate_test`

For 901 strips the win-rate test at the proved excess 1.9 × 10⁻¹¹
controls both errors at 1.07 × 10²⁴ independent trials.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_rate_test (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.phaseStripTrialLaw a b c d hg)
    (PhyslibColdAtoms.Scattering.BellLaw.rateReject (19 / 10 ^ 12) (107 * 10 ^ 22))
```

Hypotheses:

- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.phaseStrip_admission_test`

The admission bound alone suffices for 1.2 × 10¹⁵ trials in the
product test. The factor uses one sixteenth of the admitted excess.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_admission_test
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.phaseStripTrialLaw a b c d hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject (695445e-7 / 16) (12 * 10 ^ 14))
```

Hypotheses:

- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.phaseStrip_product_test`

Taking the fourth correlation into account, the 901-strip product
with b = 0.0102 controls both errors at 5 × 10¹⁴ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_product_test (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors (PhyslibColdAtoms.Scattering.phaseStripTrialLaw a b c d hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 102e-4 (5 * 10 ^ 14))
```

Hypotheses:

- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
