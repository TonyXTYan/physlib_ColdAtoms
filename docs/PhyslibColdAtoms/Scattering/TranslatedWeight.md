# Momentum weight of a pair of translated windows

Module `PhyslibColdAtoms.Scattering.TranslatedWeight`, source [`PhyslibColdAtoms/Scattering/TranslatedWeight.lean`](../../../PhyslibColdAtoms/Scattering/TranslatedWeight.lean).

## Overview

The two windows are disjoint and have equal volume. Both stations can
test membership in their union locally when the two momenta are opposite.
A local filter must preserve coherence between corresponding modes.

## Key results

* `pairedWeight_union` identifies the admission numerator for any
  measurable selection in the first ball and its translate.
* `translated_pair_local` controls weight and mismatch given an error
  bound on the paired region and the integrated reference discrepancy.
* `translated_pair_integral` uses the global settling estimate.
* `translated_pair_bounds` specialises to a uniform reference error.
* `kickWindow_pair` bounds this weight below and the mismatch between the
  two amplitudes above for the actual finite-time scattering state.

## Hypotheses

The reference is the radial shell scattered by the unit hard sphere.
The local estimate assumes an integrated error on both input regions.
The global estimate uses the input tolerance of `TranslatedShell` and
time at least 10⁸. The central window uses the interval from 10⁸ to 10⁹.
Weight and squared mismatch are unnormalised.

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

### `PhyslibColdAtoms.Scattering.pairedRegion`

The two input regions determined by a selection of first labels.

```lean
def PhyslibColdAtoms.Scattering.pairedRegion (W : Set PhyslibColdAtoms.Scattering.Space3) :
  Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def pairedRegion (W : Set Space3) : Set Space3 :=
  W ∪ (fun k => k + kickQ) '' W
```

### `PhyslibColdAtoms.Scattering.pairedWeight`

Integrated weight of both branches labelled by the first selection.

```lean
def PhyslibColdAtoms.Scattering.pairedWeight (W : Set PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def pairedWeight (W : Set Space3) (x : SquareIntegrable) : ℝ :=
  ∫ k in W, kickInput x k
```

### `PhyslibColdAtoms.Scattering.measurableSet_pairedRegion`

Membership in the two translated inputs is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_pairedRegion {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) : MeasurableSet (PhyslibColdAtoms.Scattering.pairedRegion W)
```

Hypotheses:

- `hm : MeasurableSet W`

### `PhyslibColdAtoms.Scattering.measurableSet_kickUnion`

Membership in either central window is measurable.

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

### `PhyslibColdAtoms.Scattering.integral_pairedRegion`

Integrate over both disjoint branches using their common label.

```lean
theorem PhyslibColdAtoms.Scattering.integral_pairedRegion {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion)
  {f : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hi : MeasureTheory.Integrable f MeasureTheory.volume) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, f k + f (k + PhyslibColdAtoms.Scattering.kickQ) =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W, f k
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `hi : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.pairedWeight_union`

Translation counts each admitted momentum exactly once.

```lean
theorem PhyslibColdAtoms.Scattering.pairedWeight_union {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.pairedWeight W x =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W,
      ‖↑↑x k‖ ^ 2
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`

### `PhyslibColdAtoms.Scattering.kickWeight_union`

The same identity for the original central window.

```lean
theorem PhyslibColdAtoms.Scattering.kickWeight_union (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.kickWeight x =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickUnion, ‖↑↑x k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.sphereMeasurement_weight_le`

With the stated input tolerance the full weight stays below 0.07 at every time.

```lean
theorem PhyslibColdAtoms.Scattering.sphereMeasurement_weight_le (t : ℝ)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  ‖PhyslibColdAtoms.Scattering.sphereMeasurement t g‖ ^ 2 ≤ 7e-2
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.integrable_reference_defect`

The squared reference mismatch is integrable over all labels.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_reference_defect (t : ℝ) :
  MeasureTheory.Integrable
    (fun k =>
      ‖PhyslibColdAtoms.Scattering.shellReference t k -
            PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^
        2)
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.translated_pair_local`

On a measurable selection, a lower bound L on each reference weight
and a squared error bound on the two input regions suffice. Increasing a or b retains more
reference weight or charges less for mismatch at the expense of sensitivity
to finite flight and preparation errors.

```lean
theorem PhyslibColdAtoms.Scattering.translated_pair_local {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion)
  {x : PhyslibColdAtoms.Scattering.SquareIntegrable} {t ε : ℝ}
  (he :
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W,
        ‖↑↑x k - PhyslibColdAtoms.Scattering.shellReference t k‖ ^ 2 ≤
      ε)
  {L a b : ℝ}
  (hl :
    ∀ k ∈ W,
      L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2 ∧
        L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^ 2)
  (ha : 0 < a) (hb : 0 < b) :
  2 * (a / (a + 1)) * L * MeasureTheory.volume.real W - a * ε ≤
      PhyslibColdAtoms.Scattering.pairedWeight W x ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.kickDefect x k ≤
      2 * (1 + b) * ε +
        (1 + 1 / b) *
          ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
            ‖PhyslibColdAtoms.Scattering.shellReference t k -
                  PhyslibColdAtoms.Scattering.shellReference t
                    (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^
              2
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `he : ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W, ‖↑↑x k - PhyslibColdAtoms.Scattering.shellReference t k‖ ^ 2 ≤ ε`
- `hl : ∀ k ∈ W, L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2 ∧ L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^ 2`
- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.translated_error_on`

The global squared settling error controls that on any subset.

```lean
theorem PhyslibColdAtoms.Scattering.translated_error_on (W : Set PhyslibColdAtoms.Scattering.Space3) {t : ℝ}
  (ht : 100000000 ≤ t) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t g) k -
            PhyslibColdAtoms.Scattering.shellReference t k‖ ^
        2 ≤
    2 / 10 ^ 18
```

Hypotheses:

- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.translated_pair_integral`

From time 10⁸ the global allowance for the two input errors gives
weight and mismatch bounds for any measurable selection in the first ball.

```lean
theorem PhyslibColdAtoms.Scattering.translated_pair_integral {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) {t : ℝ}
  (ht : 100000000 ≤ t) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) {L a b : ℝ}
  (hl :
    ∀ k ∈ W,
      L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2 ∧
        L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^ 2)
  (ha : 0 < a) (hb : 0 < b) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  2 * (a / (a + 1)) * L * MeasureTheory.volume.real W - a * (2 / 10 ^ 18) ≤
      PhyslibColdAtoms.Scattering.pairedWeight W x ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.kickDefect x k ≤
      2 * (1 + b) * (2 / 10 ^ 18) +
        (1 + 1 / b) *
          ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
            ‖PhyslibColdAtoms.Scattering.shellReference t k -
                  PhyslibColdAtoms.Scattering.shellReference t
                    (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^
              2
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : ∀ k ∈ W, L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2 ∧ L ≤ ‖PhyslibColdAtoms.Scattering.shellBeam (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^ 2`
- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.translated_pair_bounds`

For a measurable set of first inputs the two branch errors draw on
one global squared error bound, since the translated inputs are disjoint.
The pointwise bound ε is required only for the reference amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.translated_pair_bounds {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) {t : ℝ}
  (ht : 100000000 ≤ t) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) {ε : ℝ}
  (href :
    ∀ k ∈ W,
      ‖PhyslibColdAtoms.Scattering.shellReference t k -
            PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
        ε) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  1.98 * ((15 / 16) ^ 3) ^ 2 * MeasureTheory.volume.real W - 99 * (2 / 10 ^ 18) ≤
      PhyslibColdAtoms.Scattering.pairedWeight W x ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.kickDefect x k ≤
      12 * (2 / 10 ^ 18) + 1.2 * ε ^ 2 * MeasureTheory.volume.real W
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `href : ∀ k ∈ W, ‖PhyslibColdAtoms.Scattering.shellReference t k - PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤ ε`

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
