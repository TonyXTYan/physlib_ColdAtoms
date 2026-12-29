# Joint and one-sided probabilities for moving pairs

Module `PhyslibColdAtoms.Scattering.BoostWeight`, source [`PhyslibColdAtoms/Scattering/BoostWeight.lean`](../../../PhyslibColdAtoms/Scattering/BoostWeight.lean).

## Overview

The outgoing reference has amplitude at most one. A local upper bound
on its weight and an integrated squared error bound limit how much
probability the thin boundary regions can carry. In the shared region,
the paired amplitudes still obey the original comparison. All weights
refer to the relative momentum after the flight.

## Key results

* `boostedWeight_upper_local` uses the error on both translated inputs.
* `boostedWeight_upper_scaled` allows a trade between volume and
  scattering error when estimating the weight of a boundary region.
* `boostedWeight_upper` bounds the two-branch weight on a measurable
  set of relative labels by its volume and the scattering error.
* `KickSelection.central_budget` bounds joint admission, the squared
  amplitude mismatch and one-sided admission for one strip.
* `KickSelection.strips_budget` gives the corresponding bounds across
  all 901 strips at the design time.

## Hypotheses

The local upper bound requires an integrated error on the input regions.
The moving-pair estimates use unit masses, a unit hard sphere and ℏ = 1.
In each total-momentum sector the relative input is within 10⁻⁹ in
absolute L² norm of the correlated shell. No pointwise density bound
on the perturbed state is assumed.

### `PhyslibColdAtoms.Scattering.boostedWeight_upper_local`

An integrated squared error bound on the two input regions gives
an upper weight bound at any time. A larger c charges more for that
error and less for the volume of the selection.

```lean
theorem PhyslibColdAtoms.Scattering.boostedWeight_upper_local {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion)
  {x : PhyslibColdAtoms.Scattering.SquareIntegrable} {t ε : ℝ}
  (he :
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W,
        ‖↑↑x k - PhyslibColdAtoms.Scattering.shellReference t k‖ ^ 2 ≤
      ε)
  {c : ℝ} (hp : 0 < c) :
  PhyslibColdAtoms.Scattering.pairedWeight W x ≤
    2 * (1 + 1 / c) * MeasureTheory.volume.real W + (c + 1) * ε
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `he : ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.pairedRegion W, ‖↑↑x k - PhyslibColdAtoms.Scattering.shellReference t k‖ ^ 2 ≤ ε`
- `hp : 0 < c`

### `PhyslibColdAtoms.Scattering.boostedWeight_upper_scaled`

A higher c reduces the volume coefficient towards two, while
charging more for the discrepancy of the state from the reference.

```lean
theorem PhyslibColdAtoms.Scattering.boostedWeight_upper_scaled {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) {t : ℝ}
  (ht : 100000000 ≤ t) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) {c : ℝ} (hc : 0 < c) :
  PhyslibColdAtoms.Scattering.pairedWeight W (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ≤
    2 * (1 + 1 / c) * MeasureTheory.volume.real W + (c + 1) * (2 / 10 ^ 18)
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.boostedWeight_upper`

Both branches of one boundary region draw on a single allowance
for the squared error of the entire scattered state.

```lean
theorem PhyslibColdAtoms.Scattering.boostedWeight_upper {W : Set PhyslibColdAtoms.Scattering.Space3}
  (hm : MeasurableSet W) (hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion) {t : ℝ}
  (ht : 100000000 ≤ t) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.pairedWeight W (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ≤
    2.5 * MeasureTheory.volume.real W + 1 / 10 ^ 17
```

Hypotheses:

- `hm : MeasurableSet W`
- `hs : W ⊆ PhyslibColdAtoms.Scattering.transverseRegion`
- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.singleWeight`

Combined weight of all pairs accepted by exactly one station.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.singleWeight
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def singleWeight : ℝ := pairedWeight (S.solo s) x + pairedWeight (S.solo (-s)) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.Budget`

A lower bound p on joint admission, a relative mismatch bound δ
and a bound ρ on one-sided weight relative to joint weight.

```lean
structure PhyslibColdAtoms.Scattering.KickSelection.Budget (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (p «δ» ρ : ℝ) : Prop
```

Definition:

```lean
structure Budget (p δ ρ : ℝ) : Prop where
  /-- The incident packet has positive norm. -/
  positive : 0 < ‖x‖ ^ 2
  /-- Both local filters pass with at least this fraction of the full weight. -/
  passed : p * ‖x‖ ^ 2 ≤ pairedWeight (S.joint s) x
  /-- Squared mismatch on the joint labels. -/
  defect : (∫ k in S.joint s, kickDefect x k) ≤ δ * pairedWeight (S.joint s) x
  /-- Relative weight of both one-sided cases together. -/
  single : S.singleWeight s x ≤ ρ * pairedWeight (S.joint s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.central_budget`

At least 3.03 × 10⁻¹³ of the incident pairs pass both central
filters. At most 1.225% as many pass on exactly one side.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_budget {s : PhyslibColdAtoms.Scattering.Space3}
  {t : ℝ} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : PhyslibColdAtoms.Scattering.SmallBoost s) (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.KickSelection.central.Budget s
    (PhyslibColdAtoms.Scattering.sphereMeasurement t g) (303 / 10 ^ 15) 125e-5 1225e-5
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_budget`

At least 2.76 × 10⁻¹⁰ of the incident pairs pass both 901-strip
filters. At most 1.12% as many pass on exactly one side.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_budget {s : PhyslibColdAtoms.Scattering.Space3}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (hs : PhyslibColdAtoms.Scattering.SmallBoost s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.KickSelection.strips.Budget s
    (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g) (276 / 10 ^ 12) 1e-4 112e-4
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
