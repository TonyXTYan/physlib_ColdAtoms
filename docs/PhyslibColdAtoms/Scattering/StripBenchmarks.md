# Exact and rounded designs for the moving-source test

Module `PhyslibColdAtoms.Scattering.StripBenchmarks`, source [`PhyslibColdAtoms/Scattering/StripBenchmarks.lean`](../../../PhyslibColdAtoms/Scattering/StripBenchmarks.lean).

## Overview

The two optima are defined by real roots. Bound their rates with
rational interval arithmetic, rounding π outwards. The minimum
long-flight count under the quadratic rule is 26,623,955,302,657 pairs.
An integer flight time and nine decimal places in the phase half-width
cost only 31,004 more pairs. A different design maximises the guaranteed
Bell excess, and the earliest widest design tolerates the largest
spread in the direction of the kick.

## Key results

* `StripDesign.Guarantee.apply` transfers the numerical comparisons
  to actual admission, CHSH score and error control.
* `StripDesign.bestEvidence_bounds` and `StripDesign.minimum_count`
  give matching upper and lower bounds for the sufficient-count rule.
* `StripDesign.bestExcess_bounds` covers the other continuous optimum.
* `StripDesign.evidencePlan_bounds`, `StripDesign.excessPlan_bounds`,
  `StripDesign.widest_bounds` and `StripDesign.baseline_bounds` compare
  four rational designs by the same rule.

## Hypotheses

Use the fixed-count, shared-calibration experiment of `DesignBell`.
The number of pairs suffices under the specified inequalities. It is
not a lower bound on what other estimates or tests could achieve.
Times use the unit-mass and unit-radius convention with ℏ = 1.

### `PhyslibColdAtoms.Scattering.StripDesign.Guarantee`

Four performance figures for one eligible design. They are a
permitted total shear, a floor on joint admission, a strict floor
on the excess and a sufficient count of incident pairs.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign.Guarantee (D : PhyslibColdAtoms.Scattering.StripDesign)
  (s f z : ℝ) (n : ℕ) : Prop
```

Definition:

```lean
structure Guarantee (D : StripDesign) (s f z : ℝ) (n : ℕ) : Prop where
  /-- The label volume covers the absolute error allowance. -/
  eligible : D.Eligible
  /-- Total momentum in the shear direction may range from −s to s. -/
  shear : s ≤ D.tolerance
  /-- Both filters pass on at least this fraction. -/
  joint : f ≤ D.admission
  /-- The CHSH score exceeds two by more than z. -/
  bell : z < D.excess
  /-- The product test meets its exponent target. -/
  count : 1536 ≤ (n : ℝ) * D.rate
```

### `PhyslibColdAtoms.Scattering.StripDesign.Guarantee.allowed`

A total momentum within the reported shear and transverse bounds
belongs to the permitted box of half momenta.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Guarantee.allowed
  {D : PhyslibColdAtoms.Scattering.StripDesign} {s f z : ℝ} {n : ℕ} (H : D.Guarantee s f z n)
  {v : PhyslibColdAtoms.Scattering.Space3} (hs : |(2 • v).ofLp 0 - (2 • v).ofLp 1| ≤ s)
  (hy : |(2 • v).ofLp 1| ≤ 2 / 10 ^ 5) (hz : |(2 • v).ofLp 2| ≤ 2 / 10 ^ 5) : D.Allowed v
```

Hypotheses:

- `H : D.Guarantee s f z n`
- `hs : |(2 • v).ofLp 0 - (2 • v).ofLp 1| ≤ s`
- `hy : |(2 • v).ofLp 1| ≤ 2 / 10 ^ 5`
- `hz : |(2 • v).ofLp 2| ≤ 2 / 10 ^ 5`

### `PhyslibColdAtoms.Scattering.StripDesign.Guarantee.apply`

Apply a design with the specified source, pulses, alternative and
local null. The three conclusions concern the same incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Guarantee.apply
  {D : PhyslibColdAtoms.Scattering.StripDesign} {s f z : ℝ} {n : ℕ} (H : D.Guarantee s f z n)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (v : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed v)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := D.scanLaw ν p q ⋯ hs hg;
  f ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ∧
    2 + z < Q.chsh ∧ L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject D.bet n)
```

Hypotheses:

- `H : D.Guarantee s f z n`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (v : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed v`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.evidencePlan`

An integer flight time just above the shortest test's packing time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.evidencePlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def evidencePlan : StripDesign where
  time := 100580316
  width := 0.154221775
  radius := 50
  positive := by norm_num
  narrow := by norm_num
  fits := by push_cast; linarith only [Real.pi_lt_d20]
```

### `PhyslibColdAtoms.Scattering.StripDesign.excessPlan`

An integer flight time for a nearly maximal guaranteed excess.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.excessPlan : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def excessPlan : StripDesign where
  time := 100599986
  width := 0.215688279
  radius := 50
  positive := by norm_num
  narrow := by norm_num
  fits := by push_cast; linarith only [Real.pi_lt_d20]
```

### `PhyslibColdAtoms.Scattering.StripDesign.baseline_bounds`

The original 901-strip experiment evaluated with the sharper bounds.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.baseline_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.baseline.Guarantee (4 / 10 ^ 14) (4036 / 10 ^ 13)
    (2963 / 10 ^ 14) 261341506033995
```

### `PhyslibColdAtoms.Scattering.StripDesign.evidencePlan_bounds`

Rounded 101-strip design for a short test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.evidencePlan_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.evidencePlan.Guarantee (6133 / 10 ^ 15) (6937 / 10 ^ 12)
    (39515 / 10 ^ 14) 26623955333661
```

### `PhyslibColdAtoms.Scattering.StripDesign.excessPlan_bounds`

Rounded 101-strip design for a large Bell excess.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.excessPlan_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.excessPlan.Guarantee (8576 / 10 ^ 15) (9701 / 10 ^ 12)
    (44033 / 10 ^ 14) 31411383402883
```

### `PhyslibColdAtoms.Scattering.StripDesign.widest_bounds`

The 99-strip design with the largest shear tolerance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.widest_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.widest.Guarantee (12 / 10 ^ 12) (133 / 10 ^ 10)
    (33397 / 10 ^ 14) 81374827807425
```

### `PhyslibColdAtoms.Scattering.StripDesign.bestEvidence_bounds`

The continuous optimum for the trial rule, with its count rounded
up to the next integer.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.bestEvidence_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.bestEvidence.Guarantee (6133 / 10 ^ 15) (6937 / 10 ^ 12)
    (39515 / 10 ^ 14) 26623955302657
```

### `PhyslibColdAtoms.Scattering.StripDesign.bestExcess_bounds`

The continuous maximum of the certified excess and a sufficient
count at this width.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.bestExcess_bounds :
  PhyslibColdAtoms.Scattering.StripDesign.bestExcess.Guarantee (8576 / 10 ^ 15) (9701 / 10 ^ 12)
    (44033 / 10 ^ 14) 31411383100292
```

### `PhyslibColdAtoms.Scattering.StripDesign.minimum_count`

No long-flight design satisfies this sufficient-count inequality with fewer
than 26,623,955,302,657 pairs. This concerns the rule, not the number
required by nature or by every valid statistical test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.minimum_count (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) {n : ℕ} (hn : 1536 ≤ ↑n * D.rate) : 26623955302657 ≤ n
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
- `hn : 1536 ≤ ↑n * D.rate`
