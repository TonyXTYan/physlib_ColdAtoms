# Momentum weight of a pair of translated windows

Module `PhyslibColdAtoms.Scattering.TranslatedWeight`, source [`PhyslibColdAtoms/Scattering/TranslatedWeight.lean`](../../../PhyslibColdAtoms/Scattering/TranslatedWeight.lean).

## Overview

The two windows are disjoint and have equal volume. Both stations can
test membership in their union locally when the two momenta are opposite.
A local filter must preserve coherence between corresponding modes.

## Key results

* `kickWeight_union` identifies the probability numerator for admission
  with the squared norm integrated over the two windows.
* `kickWindow_pair` bounds this weight below and the mismatch between the
  two amplitudes above for the actual finite-time scattering state.

## Hypotheses

The same unit hard sphere, input tolerance and flight times as in
`TranslatedShell`. Weight and squared mismatch are unnormalised.

### `PhyslibColdAtoms.Scattering.kickUnion`

Either input of the splitter on Alice's side. Bob uses the negative of this set.

```lean
def PhyslibColdAtoms.Scattering.kickUnion : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def kickUnion : Set Space3 := kickWindow ∪ (fun k => k + kickQ) '' kickWindow
```

### `PhyslibColdAtoms.Scattering.kick_flags`

The local tests agree for opposite momenta, including outside both windows.

```lean
theorem PhyslibColdAtoms.Scattering.kick_flags (k : PhyslibColdAtoms.Scattering.Space3) :
  - -k ∈ PhyslibColdAtoms.Scattering.kickUnion ↔ k ∈ PhyslibColdAtoms.Scattering.kickUnion
```

### `PhyslibColdAtoms.Scattering.kickInput`

Total weight of the two input modes for a given offset.

```lean
def PhyslibColdAtoms.Scattering.kickInput (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def kickInput (x : SquareIntegrable) (k : Space3) : ℝ :=
  ‖x k‖ ^ 2 + ‖x (k + kickQ)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.kickWeight`

Unnormalised probability of admission by both stations.

```lean
def PhyslibColdAtoms.Scattering.kickWeight (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def kickWeight (x : SquareIntegrable) : ℝ := ∫ k in kickWindow, kickInput x k
```

### `PhyslibColdAtoms.Scattering.kickDefect`

The complex amplitude mismatch includes relative phase.

```lean
def PhyslibColdAtoms.Scattering.kickDefect (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def kickDefect (x : SquareIntegrable) (k : Space3) : ℝ :=
  ‖x k - x (k + kickQ)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.measurableSet_kickUnion`

Membership in either window is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_kickUnion :
  MeasurableSet PhyslibColdAtoms.Scattering.kickUnion
```

### `PhyslibColdAtoms.Scattering.integrable_kickInput`

Integrability of the sum of the input weights.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_kickInput
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.kickInput x) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.integrable_kickDefect`

Integrability of the branch discrepancy.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_kickDefect
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.kickDefect x) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.kickWeight_union`

Translation gives each momentum in the union exactly one contribution.

```lean
theorem PhyslibColdAtoms.Scattering.kickWeight_union (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.kickWeight x =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickUnion, ‖↑↑x k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.kickWindow_pair`

Both weights are retained. The mismatch costs at most four parts in a
thousand of the joint weight, also for perturbations without radial symmetry.

```lean
theorem PhyslibColdAtoms.Scattering.kickWindow_pair {t : ℝ} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  48 / 10 ^ 16 ≤ PhyslibColdAtoms.Scattering.kickWeight x ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
        4e-3 * PhyslibColdAtoms.Scattering.kickWeight x ∧
      ‖x‖ ^ 2 ≤ 7e-2
```

Hypotheses:

- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
