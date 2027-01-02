# Momentum strips separated by full turns of the free phase

Module `PhyslibColdAtoms.Scattering.PhaseStrips`, source [`PhyslibColdAtoms/Scattering/PhaseStrips.lean`](../../../PhyslibColdAtoms/Scattering/PhaseStrips.lean).

## Overview

One kick pairs each momentum with its translate. At a fixed flight time
the difference in kinetic phases can be small modulo a whole number of
turns even away from equal kinetic energies. Translate the original
window along the first axis, keeping its volume and the kick fixed.
At time 10⁹ the 901 strips centred on turns −450 through 450 fit inside
the detuning range of the square pulse.

## Key results

* `mem_phaseStrip` identifies each translate by its free phase error.
* `phaseWindow_volume` counts the disjoint strips exactly.
* `phaseWindow_detuning` bounds the detuning on the entire selection.
* `phaseWindow_rung_unique` rules out duplicate labels across strips.
* `phaseWindow_weight` bounds the incident shell weight in the first window.

## Hypotheses

The free kinetic coefficient is one. Both masses are one and total
momentum is zero for the interpretation as opposite local kicks. The
phase condition is specific to time 10⁹. The weight estimate uses the
incident shell profile. The collision and the Bell score require
additional estimates on both complex amplitudes after the flight.

### `PhyslibColdAtoms.Scattering.phaseStrip`

Translate the central window to the m-th full turn of the free phase.

```lean
def PhyslibColdAtoms.Scattering.phaseStrip (m : ℤ) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def phaseStrip (m : ℤ) : Set Space3 :=
  (fun k => k - stripShift m) ⁻¹' kickWindow
```

### `PhyslibColdAtoms.Scattering.mem_phaseStrip`

At the design time the phase differs from a whole number of turns by
at most 0.01 radians. The two other coordinates are unchanged.

```lean
theorem PhyslibColdAtoms.Scattering.mem_phaseStrip {m : ℤ} {k : PhyslibColdAtoms.Scattering.Space3} :
  k ∈ PhyslibColdAtoms.Scattering.phaseStrip m ↔
    |1000000000 * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤
        1e-2 ∧
      |k.ofLp 1| ≤ 1 / 100 ∧ |k.ofLp 2| ≤ 1 / 100
```

### `PhyslibColdAtoms.Scattering.phaseStrip_zero`

The zero turn recovers the original window.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_zero :
  PhyslibColdAtoms.Scattering.phaseStrip 0 = PhyslibColdAtoms.Scattering.kickWindow
```

### `PhyslibColdAtoms.Scattering.measurableSet_phaseStrip`

Translation preserves measurability.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_phaseStrip (m : ℤ) :
  MeasurableSet (PhyslibColdAtoms.Scattering.phaseStrip m)
```

### `PhyslibColdAtoms.Scattering.phaseStrip_volume`

Every strip has the central window's volume.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_volume (m : ℤ) :
  MeasureTheory.volume.real (PhyslibColdAtoms.Scattering.phaseStrip m) =
    MeasureTheory.volume.real PhyslibColdAtoms.Scattering.kickWindow
```

### `PhyslibColdAtoms.Scattering.phaseStrip_disjoint`

Distinct turns are separated even at the edges of the closed strips.

```lean
theorem PhyslibColdAtoms.Scattering.phaseStrip_disjoint :
  Pairwise (Function.onFun Disjoint PhyslibColdAtoms.Scattering.phaseStrip)
```

### `PhyslibColdAtoms.Scattering.phaseWindow`

The first input consists of all strips from turn −450 through turn 450.

```lean
def PhyslibColdAtoms.Scattering.phaseWindow : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def phaseWindow : Set Space3 := ⋃ m ∈ Finset.Icc (-450 : ℤ) 450, phaseStrip m
```

### `PhyslibColdAtoms.Scattering.mem_phaseWindow`

Membership records the turn and its two bounds.

```lean
theorem PhyslibColdAtoms.Scattering.mem_phaseWindow {k : PhyslibColdAtoms.Scattering.Space3} :
  k ∈ PhyslibColdAtoms.Scattering.phaseWindow ↔
    ∃ m, (-450 ≤ m ∧ m ≤ 450) ∧ k ∈ PhyslibColdAtoms.Scattering.phaseStrip m
```

### `PhyslibColdAtoms.Scattering.measurableSet_phaseWindow`

The combined filter is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_phaseWindow :
  MeasurableSet PhyslibColdAtoms.Scattering.phaseWindow
```

### `PhyslibColdAtoms.Scattering.phaseWindow_energy`

The change of squared momentum stays below 2.83 × 10⁻⁶ across the union.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_energy {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow) :
  |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 283e-8
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`

### `PhyslibColdAtoms.Scattering.phaseWindow_detuning`

The scaled detuning stays below the pulse tolerance of 0.0001.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_detuning {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow) :
  |PhyslibColdAtoms.Scattering.kickDetuning k| < 91e-6
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`

### `PhyslibColdAtoms.Scattering.phaseWindow_subset`

All first inputs lie inside the same transverse ball.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_subset :
  PhyslibColdAtoms.Scattering.phaseWindow ⊆ PhyslibColdAtoms.Scattering.transverseRegion
```

### `PhyslibColdAtoms.Scattering.phaseWindow_volume`

The combined first window has 901 times the original volume.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_volume :
  MeasureTheory.volume.real PhyslibColdAtoms.Scattering.phaseWindow =
    901 * MeasureTheory.volume.real PhyslibColdAtoms.Scattering.kickWindow
```

### `PhyslibColdAtoms.Scattering.phaseWindow_disjoint`

The two translated inputs are disjoint, including across different strips.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_disjoint :
  Disjoint PhyslibColdAtoms.Scattering.phaseWindow
    ((fun k => k + PhyslibColdAtoms.Scattering.kickQ) '' PhyslibColdAtoms.Scattering.phaseWindow)
```

### `PhyslibColdAtoms.Scattering.phaseWindow_rung_unique`

Momentum determines the input label and rung throughout the selection.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_rung_unique {k l : PhyslibColdAtoms.Scattering.Space3}
  {n m : ℤ} (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow)
  (hl : l ∈ PhyslibColdAtoms.Scattering.phaseWindow)
  (h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ) :
  k = l ∧ n = m
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`
- `hl : l ∈ PhyslibColdAtoms.Scattering.phaseWindow`
- `h : k + ↑n • PhyslibColdAtoms.Scattering.kickQ = l + ↑m • PhyslibColdAtoms.Scattering.kickQ`

### `PhyslibColdAtoms.Scattering.phaseWindow_rung_mem_iff`

A ladder meets the two combined inputs only at rungs zero and one.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_rung_mem_iff {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow) (n : ℤ) :
  k + ↑n • PhyslibColdAtoms.Scattering.kickQ ∈
      PhyslibColdAtoms.Scattering.phaseWindow ∪
        (fun l => l + PhyslibColdAtoms.Scattering.kickQ) ''
          PhyslibColdAtoms.Scattering.phaseWindow ↔
    n = 0 ∨ n = 1
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`

### `PhyslibColdAtoms.Scattering.phaseWindow_weight`

The unnormalised incident shell weight in the first input alone
is at least 901 times the previous single-strip lower bound.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_weight :
  901 / 100000000000000 ≤
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.phaseWindow,
      ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2
```
