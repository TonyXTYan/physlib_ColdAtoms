# Two limits after retuning the error estimates

Module `PhyslibColdAtoms.Scattering.StripSensitivity`, source [`PhyslibColdAtoms/Scattering/StripSensitivity.lean`](../../../PhyslibColdAtoms/Scattering/StripSensitivity.lean).

## Overview

At the optimum of the simpler rule the test needs just under 785
billion trials. Allow all four error parameters to vary independently
of each other and of the geometry. Even so, 782,312,311,035 trials
cannot meet the count inequality. The next integer works.

To exclude a smaller count, compare the root joint weight with the
affine target from the scan and second moment inequalities. Retaining
the quadratic contribution of the flight error reduces the comparison
to a single polynomial in the phase half-width. A second choice of
target treats the guaranteed CHSH excess the same way.

## Key results

* `StripDesign.Tuned.count_bound` excludes every smaller integer.
* `StripDesign.Tuned.excess_bound` bounds the excess that can be
  certified with these estimates, regardless of count.
* `StripDesign.Tuned.multi_count` rules out competitive counts
  for three or more strips.

## Hypotheses

All positive flight times, phase half-widths up to 0.3 and all centred
odd strip counts respecting the detuning constraint. The comparison
uses the local flight cost, four positive auxiliary parameters and
the two second moment estimates for the shared-calibration experiment.
These bounds concern this sufficient rule only.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.required`

A missing fraction of the available volume costs at least 0.32
times that fraction after squaring the joint amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.required {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) {A B C a b : ℝ} (hA : 0.8 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hd : (a * D.width + b) ^ 2 ≤ D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2)
  (ht : A + B * √E.δ + C * √E.ρ ≤ √D.share * √E.T) :
  have y := √J.cost;
  y ≤ 1 ∧
    B * a * D.width + (2 * 1.382839831650796 - A + 1.414213562373095 * (B + C)) * y - y ^ 2 +
        0.32 * (1 - D.share) ≤
      1.382839831650796 ^ 2 - A * 1.382839831650796 - B * b - C * 0.109544511501033
```

Hypotheses:

- `hA : 0.8 ≤ A`
- `hB : 0 ≤ B`
- `hC : 0 ≤ C`
- `hd : (a * D.width + b) ^ 2 ≤ D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2`
- `ht : A + B * √E.δ + C * √E.ρ ≤ √D.share * √E.T`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.count_bound`

Lower bound on the trial count after optimising all four auxiliary
parameters jointly with the flight time, strip width and strip count.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.count_bound
  {D : PhyslibColdAtoms.Scattering.StripDesign} (E : D.Tuned) {n : ℕ}
  (hn : 1536 * E.v D.cubic ≤ ↑n * E.fraction * E.z D.cubic ^ 2) : 782312311036 ≤ n
```

Hypotheses:

- `hn : 1536 * E.v D.cubic ≤ ↑n * E.fraction * E.z D.cubic ^ 2`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_bound`

The excess guarantee has its own optimum, with a slightly wider
phase interval. This is an upper limit on the guaranteed floor.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_bound
  {D : PhyslibColdAtoms.Scattering.StripDesign} (E : D.Tuned) :
  E.fraction * E.z D.cubic < 1009237742746e-20
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.multi_count`

With three or more strips the 15% coverage limit forces the tuned
count above 4.79 trillion pairs, even with a free choice of time and width.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.multi_count
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J)
  (hr : D.radius ≠ 0) {n : ℕ} (hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2) : 4790000000000 < n
```

Hypotheses:

- `hr : D.radius ≠ 0`
- `hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2`
