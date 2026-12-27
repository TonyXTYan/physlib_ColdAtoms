# How often do two recorded Bragg scores disagree?

Module `PhyslibColdAtoms.Scattering.BraggTrials`, source [`PhyslibColdAtoms/Scattering/BraggTrials.lean`](../../../PhyslibColdAtoms/Scattering/BraggTrials.lean).

## Overview

The score change X relative to two missed detections is nonzero only
when the two scores disagree. Write f for the probability of admission.
Every rejection gives two misses, so the second moment of X is at most f.

A sharper estimate uses the fourth setting pair. Conditionally on admission,
its disagreement probability is at most 0.85. Indeed, if exactly one atom
is on the negative port, it must be detected. If both are on the negative
port, exactly one must be detected. The fourth setting pair has probability
one quarter, and only there can X be positive. When CHSH reaches at least
two, the mean of X is nonnegative and the second moment is at most 0.425 f.

## Key results

* `KickSelection.bellLaw` samples the four full detector tables.
* `KickSelection.double_miss` counts every rejection as a double miss.
* `KickSelection.correlation_lower` uses the independent detector losses.
* `KickSelection.change_sq_bound` bounds the second moment of X for any
  such test with CHSH at least two.

## Hypotheses

One pair per trial with opposite momenta and a common admission decision
before the uniform independent settings. Both detectors have independent
85% efficiency. Rung one is the only negative port. Every nonempty packet
and every admissible choice of the window and four pulses are allowed.

### `PhyslibColdAtoms.Scattering.clickProduct_kickClicks_lower`

Two Bragg observations with independent 85% detection disagree on
at most 85% of the input weight, including unequal local detunings.

```lean
theorem PhyslibColdAtoms.Scattering.clickProduct_kickClicks_lower {α β : ℝ}
  (p : PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibQuantumMechanics.Bragg.CertifiedPulse β) (u w : ℂ) :
  -0.7 * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.clickProduct (PhyslibColdAtoms.Scattering.kickClicks p q u w)
```

### `PhyslibColdAtoms.Scattering.KickSelection.double_miss`

Rejection entails two misses. The admitted subensemble can also give two misses.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.double_miss
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  1 - PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2 ≤ S.table p q x none none
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.correlation_lower`

At each setting, the probability of unequal scores is at most 85% of
the admitted fraction. Expressed as a lower bound on the full correlation.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.correlation_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  1 - 1.7 * (PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.clickProduct (S.table p q x)
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.bellLaw`

The four full laws of a Bragg test with independent, fair local settings.
The denominator counts all pairs, including the ones outside the filter.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.bellLaw (S : PhyslibColdAtoms.Scattering.KickSelection)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def bellLaw (hx : 0 < ‖x‖ ^ 2) : BellLaw where
  cell
    | false, false => S.table a c x
    | false, true => S.table a d x
    | true, false => S.table b c x
    | true, true => S.table b d x
  nonneg i j := by cases i <;> cases j <;> exact (S.table_law _ _ x hx).1
  total i j := by cases i <;> cases j <;> exact (S.table_law _ _ x hx).2
```

### `PhyslibColdAtoms.Scattering.KickSelection.bellLaw_chsh`

The law preserves the sign and the setting order of the Bragg expectation.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.bellLaw_chsh
  (S : PhyslibColdAtoms.Scattering.KickSelection) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  (S.bellLaw a b c d x hx).chsh = S.chsh a b c d x
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.bellLaw_double_miss`

A common lower bound on double misses over the four setting pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.bellLaw_double_miss
  (S : PhyslibColdAtoms.Scattering.KickSelection) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) (i j : Bool) :
  1 - PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2 ≤
    (S.bellLaw a b c d x hx).cell i j none none
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.change_sq_bound`

At CHSH values at least two, the second moment of the change in wins
is at most 42.5% of the admission probability.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.change_sq_bound
  (S : PhyslibColdAtoms.Scattering.KickSelection) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2)
  (hs : 2 ≤ S.chsh a b c d x) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂(S.bellLaw a b c d x hx).shot ≤
    0.425 * (PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2)
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`
- `hs : 2 ≤ S.chsh a b c d x`
