# A hard-sphere Bell violation with every incident pair counted

Module `PhyslibColdAtoms.Scattering.EveryPair`, source [`PhyslibColdAtoms/Scattering/EveryPair.lean`](../../../PhyslibColdAtoms/Scattering/EveryPair.lean).

## Overview

At a known total momentum each station can tell locally whether the
relative momentum lies in the two transverse balls. The answers always
agree. Inside, each splitter mixes the two modes coherently. Outside, both
stations report a miss and score `+1`. The outside pairs contribute exactly
two to CHSH on their own, so the excess above two for all pairs is the
excess inside times the probability of being inside.

## Key results

* `TwoMasses.throughBoth_eq` derives that probability from the momentum
  density of the entire state. `TwoMasses.throughNeither_eq` accounts for
  the complement.
* `TwoMasses.everyPair_law` gives a normalised nine-outcome table.
* `TwoMasses.everyPair_by_88` gives `S > 2.00002347` for every model time
  from 88 onwards with all pairs retained.

## Hypotheses

One distinguishable pair per trial at fixed, known total momentum. The
incident relative state is within `1/2000` in absolute L² norm of the
already correlated shell beam. The hard sphere has unit radius and the
kinetic coefficient is one. Each local filter checks only membership of
the union of the balls, independent of the settings. Ideal splitters couple
reflected modes. The detectors have independent 85% efficiencies. These
are expectations, without a finite-sample or source-rate claim.

### `PhyslibColdAtoms.Scattering.TwoMasses.throughBoth`

Fraction of the full momentum weight admitted by both local filters.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.throughBoth (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def throughBoth (x : SquareIntegrable) : ℝ :=
  (∫ k in {k | M.acceptA P (M.split (P, k)).1 ∧ M.acceptB P (M.split (P, k)).2},
    ‖x k‖ ^ 2) / ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.TwoMasses.throughBoth_eq`

Disjointness and reflection identify the two local tests with the
sum of the two branch weights.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.throughBoth_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  M.throughBoth P x =
    (PhyslibColdAtoms.Scattering.branchWeight
        (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
        ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)) /
      ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.TwoMasses.throughNeither_eq`

Rejection by both stations exhausts the remaining probability.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.throughNeither_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) {x : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hx : 0 < ‖x‖ ^ 2) :
  (∫ (k : PhyslibColdAtoms.Scattering.Space3) in
        {k | ¬M.acceptA P (M.split (P, k)).1 ∧ ¬M.acceptB P (M.split (P, k)).2}, ‖↑↑x k‖ ^ 2) /
      ‖x‖ ^ 2 =
    1 - M.throughBoth P x
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.TwoMasses.throughBoth_bounds`

A positive two-branch weight gives a genuine probability on the full state.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.throughBoth_bounds (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) {x : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (h :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight
        (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
        ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)) :
  0 < ‖x‖ ^ 2 ∧ M.throughBoth P x ∈ Set.Icc 0 1
```

Hypotheses:

- `h : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k => ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)`

### `PhyslibColdAtoms.Scattering.TwoMasses.everyPairTable`

The outcomes of every incident pair, including the double misses.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.everyPairTable (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a b : ℝ) : PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
noncomputable def everyPairTable (x : SquareIntegrable) (a b : ℝ) : Click → Click → ℝ :=
  pairedClicks (M.throughBoth P x) (packetTable (volume.restrict transverseRegion)
    (fun _ => splitter a) (fun _ => splitter b) x (fun k => x (swapTransverse k)))
```

### `PhyslibColdAtoms.Scattering.TwoMasses.everyPair_law`

Nonnegative probabilities of total mass one at each pair of settings.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.everyPair_law (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) {x : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (h :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight
        (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
        ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k))
  (a b : ℝ) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ M.everyPairTable P x a b i j) ∧
    ∑ i, ∑ j, M.everyPairTable P x a b i j = 1
```

Hypotheses:

- `h : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k => ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)`

### `PhyslibColdAtoms.Scattering.TwoMasses.everyPairS`

CHSH at phases `0, π/2` and `3π/4, 5π/4`, scoring every pair.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.everyPairS (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def everyPairS (x : SquareIntegrable) : ℝ :=
  bellS (fun a b => clickProduct (M.everyPairTable P x a b))
    0 (Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.everyPairS_eq`

Keeping the pairs outside the windows dilutes the excess above two.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.everyPairS_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  M.everyPairS P x =
    2 +
      M.throughBoth P x *
        (PhyslibColdAtoms.Scattering.selectedTrialS PhyslibColdAtoms.Scattering.transverseRegion
            PhyslibColdAtoms.Scattering.swapTransverse x -
          2)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.everyPair_by_88`

The full law is normalised and violates CHSH even with all outside
pairs counted. The margin is greater than `0.054 / 2300`.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.everyPair_by_88 (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P : PhyslibColdAtoms.Scattering.Space3) {t : ℝ} (ht : 88 ≤ t)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  (∀ (a b : ℝ),
      (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ M.everyPairTable P x a b i j) ∧
        ∑ i, ∑ j, M.everyPairTable P x a b i j = 1) ∧
    1 / 2300 ≤ M.throughBoth P x ∧ 2.00002347 < M.everyPairS P x
```

Hypotheses:

- `ht : 88 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000`
