# A finite flight followed by two fixed Bragg kicks

Module `PhyslibColdAtoms.Scattering.EveryBraggPair`, source [`PhyslibColdAtoms/Scattering/EveryBraggPair.lean`](../../../PhyslibColdAtoms/Scattering/EveryBraggPair.lean).

## Overview

A pair scatters from a hard sphere. At a specified time the two local
filters pass opposite momentum windows coherently. The kick at each
station is fixed across its window. In the admitted part, the defect
between the two complex amplitudes reduces the Bell score. Outside it,
both stations record a miss and the contribution to CHSH is exactly two
per unit of weight. The denominator is the weight of the entire packet.

## Key results

* `braggCHSH_lower` bounds the measured score of any packet in terms of
  its admitted weight and integrated branch discrepancy.
* `braggCHSH_margin` gives the guaranteed excess as a multiple of
  the admitted fraction for packets with small branch discrepancy.
* `everyBraggPair` gives a normalised probability law and a strict CHSH
  excess throughout a finite interval with input and pulse tolerances.
* `nominalBraggPair` gives a concrete instance at the first allowed time.

## Hypotheses

One distinguishable pair per trial, both masses one, total momentum zero,
ℏ = 1 and sphere radius one. The input is already correlated.
After the specified flight the model switches to independent square
pulses in stationary effective lattices. The filters preserve coherence,
the settings are chosen independently of admission, and the two detectors
have independent efficiency 85%. The bound is on the expectation. It gives
neither an experimental rate nor a finite-sample significance.

### `PhyslibColdAtoms.Scattering.braggCHSH`

CHSH from the four full detector tables, including all double misses.

```lean
def PhyslibColdAtoms.Scattering.braggCHSH (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def braggCHSH (x : SquareIntegrable) : ℝ :=
  clickProduct (fullKickTable a c x) + clickProduct (fullKickTable a d x) +
    clickProduct (fullKickTable b c x) - clickProduct (fullKickTable b d x)
```

### `PhyslibColdAtoms.Scattering.braggCHSH_lower`

Weight times the Bell score. The two missed windows contribute twice
their weight, while the admitted score pays for the amplitude mismatch.

```lean
theorem PhyslibColdAtoms.Scattering.braggCHSH_lower (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  2 * ‖x‖ ^ 2 + 698e-4 * PhyslibColdAtoms.Scattering.kickWeight x -
      2.555 *
        ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
    PhyslibColdAtoms.Scattering.braggCHSH a b c d x * ‖x‖ ^ 2
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.braggCHSH_margin`

If the integrated squared discrepancy is at most 0.4% of the admitted
weight, the guaranteed excess is 0.05958 times the admitted fraction.

```lean
theorem PhyslibColdAtoms.Scattering.braggCHSH_margin (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2)
  (hd :
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow,
        PhyslibColdAtoms.Scattering.kickDefect x k ≤
      4e-3 * PhyslibColdAtoms.Scattering.kickWeight x) :
  2 + 5958e-5 * (PhyslibColdAtoms.Scattering.kickWeight x / ‖x‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.braggCHSH a b c d x
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`
- `hd : ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow, PhyslibColdAtoms.Scattering.kickDefect x k ≤ 4e-3 * PhyslibColdAtoms.Scattering.kickWeight x`

### `PhyslibColdAtoms.Scattering.everyBraggPair`

In the calibrated family all tables are probability laws. Every
permitted choice of the four pulses gives a strict violation on the
incident ensemble throughout the stated flight interval.

```lean
theorem PhyslibColdAtoms.Scattering.everyBraggPair (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {t : ℝ} (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  (∀ {α β : ℝ} (p : PhyslibColdAtoms.Scattering.KickSetting α)
      (q : PhyslibColdAtoms.Scattering.KickSetting β),
      (∀ (i j : PhyslibQuantumMechanics.Bell.Click),
          0 ≤ PhyslibColdAtoms.Scattering.fullKickTable p q x i j) ∧
        ∑ i, ∑ j, PhyslibColdAtoms.Scattering.fullKickTable p q x i j = 1) ∧
    2 + 4 / 10 ^ 15 < PhyslibColdAtoms.Scattering.braggCHSH a b c d x
```

Hypotheses:

- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.nominalBraggPair`

The unperturbed shell and nominal pulses at time 10⁸ meet all tolerances.

```lean
theorem PhyslibColdAtoms.Scattering.nominalBraggPair :
  2 + 4 / 10 ^ 15 <
    PhyslibColdAtoms.Scattering.braggCHSH (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (Real.pi / 2))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (3 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (5 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.sphereMeasurement 100000000
        PhyslibColdAtoms.Scattering.shellInput)
```
