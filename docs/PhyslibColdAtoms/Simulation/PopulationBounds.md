# Motion and changes of membership with uncertain positions

Module `PhyslibColdAtoms.Simulation.PopulationBounds`, source [`PhyslibColdAtoms/Simulation/PopulationBounds.lean`](../../../PhyslibColdAtoms/Simulation/PopulationBounds.lean).

## Overview

An observation gives each entry a scalar estimate and an absolute error
bound. A projected position is one example. Match some entries across
two observations, using each endpoint at most once. We bound the true
motion of those survivors and the remainder due to unmatched entries.
The two error budgets together charge each observation exactly once.

The confirmed links may leave genuine survivors unaccounted for. Given
a bound on each additional displacement, any extension of the confirmed
matching has its total motion in a computable interval. The bound assumes
that all confirmed links are correct and that the extension uses only
entries in the two observations. It says nothing about unseen entries.

## Key results

* `Matching.movement_bound` and `Matching.residual_bound` separate the
  position errors along confirmed paths from the other position errors.
* `Matching.error_split` accounts for the entire measurement budget.
  `movement_sharp` attains the motion bound.
* `Matching.selection_bound` includes the uncertainty of the initial
  mean when the size of the population changes.
* `Matching.extension_bound` treats unknown identities conservatively.
* `Matching.extension_mean` accounts for the unknown number of survivors.
* `opposite_extensions` exhibits two possible signs from exact readings.

### `PhyslibColdAtoms.Simulation.PopulationBalance.movementError`

Sum the two endpoint radii along each confirmed link.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.movementError.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (L : Finset (ι × κ)) (e : ι → ℝ) (f : κ → ℝ) : ℝ
```

Definition:

```lean
def movementError (L : Finset (ι × κ)) (e : ι → ℝ) (f : κ → ℝ) : ℝ :=
  ∑ p ∈ L, (e p.1 + f p.2)
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.displacement_bound`

Errors add when a coordinate is subtracted from another coordinate.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.displacement_bound {a b A B u v : ℝ}
  (ha : |a - A| ≤ u) (hb : |b - B| ≤ v) : |b - a - (B - A)| ≤ u + v
```

Hypotheses:

- `ha : |a - A| ≤ u`
- `hb : |b - B| ≤ v`

### `PhyslibColdAtoms.Simulation.PopulationBalance.mean_bound`

The mean has error at most the mean of the individual radii.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.mean_bound.{u_1} {ι : Type u_1} {s : Finset ι}
  {z Z e : ι → ℝ} (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.mean s z -
        PhyslibColdAtoms.Simulation.PopulationBalance.mean s Z| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.mean s e
```

Hypotheses:

- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`

### `PhyslibColdAtoms.Simulation.PopulationBalance.mean_change_bound`

The change of the observed population mean can be bounded without
inferring any identities. This uses the two original denominators.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.mean_change_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} {s : Finset ι} {t : Finset κ} {z Z e : ι → ℝ} {w W f : κ → ℝ}
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.mean t w -
          PhyslibColdAtoms.Simulation.PopulationBalance.mean s z -
        (PhyslibColdAtoms.Simulation.PopulationBalance.mean t W -
          PhyslibColdAtoms.Simulation.PopulationBalance.mean s Z)| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.mean s e +
      PhyslibColdAtoms.Simulation.PopulationBalance.mean t f
```

Hypotheses:

- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.movement_sharp`

The motion error cannot generally be reduced. Taking all earlier
scores at their lower ends and all later scores at their upper ends
attains the upper bound simultaneously.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.movement_sharp.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} (L : Finset (ι × κ)) (Z e : ι → ℝ) (W f : κ → ℝ) (he : ∀ (i : ι), 0 ≤ e i)
  (hf : ∀ (j : κ), 0 ≤ f j) :
  ∃ z w,
    (∀ (i : ι), |z i - Z i| ≤ e i) ∧
      (∀ (j : κ), |w j - W j| ≤ f j) ∧
        PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w -
            PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W =
          PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f
```

Hypotheses:

- `he : ∀ (i : ι), 0 ≤ e i`
- `hf : ∀ (j : κ), 0 ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.residual`

Unmatched scores in the later observation less those in the earlier one.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.residual.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ)
  (w : κ → ℝ) : ℝ
```

Definition:

```lean
def residual [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  (∑ j ∈ arrivals t L, w j) - ∑ i ∈ departures s L, z i
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.residualError`

The sum of the error radii of all unmatched endpoints.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.residualError.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (e : ι → ℝ)
  (f : κ → ℝ) : ℝ
```

Definition:

```lean
def residualError [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (e : ι → ℝ) (f : κ → ℝ) : ℝ :=
  (∑ j ∈ arrivals t L, f j) + ∑ i ∈ departures s L, e i
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.selection`

Contribution of the unmatched entries to a change in mean. Their
scores are centred on the earlier mean and divided by the final count.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.selection.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ)
  (w : κ → ℝ) : ℝ
```

Definition:

```lean
def selection [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  (residual s t L z w + ((#s : ℝ) - #t) * mean s z) / #t
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.movement_bound`

A motion interval for the fixed, partial matching. The radii may
vary from one endpoint to the next.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.movement_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  {z Z e : ι → ℝ} {w W f : κ → ℝ} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w -
        PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.survivor_bound`

For a nonempty matched set, divide by the number of links for
the survivor mean displacement. Empty sums give a vacuous zero bound.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.survivor_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  {z Z e : ι → ℝ} {w W f : κ → ℝ} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w / ↑L.card -
        PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W / ↑L.card| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f / ↑L.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.residual_bound`

The unmatched residual uses only the errors of the unmatched entries.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.residual_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  {z Z e : ι → ℝ} {w W f : κ → ℝ}
  (_h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.residual s t L z w -
        PhyslibColdAtoms.Simulation.PopulationBalance.residual s t L Z W| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.residualError s t L e f
```

Hypotheses:

- `_h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.error_split`

Each radius enters once. The equality uses injectivity at both ends.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.error_split.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (e : ι → ℝ) (f : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f +
      PhyslibColdAtoms.Simulation.PopulationBalance.residualError s t L e f =
    ∑ i ∈ s, e i + ∑ j ∈ t, f j
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_split`

Separate total matched motion divided by the final count from the
centred residual. This still applies when there are no confirmed links.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_split.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (hs : s.Nonempty)
  (ht : t.Nonempty) (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.mean t w -
      PhyslibColdAtoms.Simulation.PopulationBalance.mean s z =
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w / ↑t.card +
      PhyslibColdAtoms.Simulation.PopulationBalance.selection s t L z w
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hs : s.Nonempty`
- `ht : t.Nonempty`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.selection_bound`

The common centring error is multiplied by the absolute difference
of counts. It cancels exactly for equal counts.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.selection_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  {z Z e : ι → ℝ} {w W f : κ → ℝ} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.selection s t L z w -
        PhyslibColdAtoms.Simulation.PopulationBalance.selection s t L Z W| ≤
    (PhyslibColdAtoms.Simulation.PopulationBalance.residualError s t L e f +
        |↑s.card - ↑t.card| * PhyslibColdAtoms.Simulation.PopulationBalance.mean s e) /
      ↑t.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extra_count`

The number of further links cannot exceed the smaller of the two
unmatched counts.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extra_count.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M) (sub : L ⊆ M) :
  (M \ L).card ≤
    min (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card
      (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`
- `sub : L ⊆ M`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.reallocate`

Changing a matching reallocates a fixed total between motion and
the unmatched residual. In particular, altering which pairs are linked
cannot change total motion if the sets of unmatched entries are fixed.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.reallocate.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (other : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M) (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w -
      PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w =
    PhyslibColdAtoms.Simulation.PopulationBalance.residual s t L z w -
      PhyslibColdAtoms.Simulation.PopulationBalance.residual s t M z w
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `other : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.same_survivors`

A different pairing of the same survivors cannot change their total
displacement for a scalar score.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.same_survivors.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (other : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M)
  (left :
    PhyslibColdAtoms.Simulation.PopulationBalance.departures s L =
      PhyslibColdAtoms.Simulation.PopulationBalance.departures s M)
  (right :
    PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L =
      PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t M)
  (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w =
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `other : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`
- `left : PhyslibColdAtoms.Simulation.PopulationBalance.departures s L = PhyslibColdAtoms.Simulation.PopulationBalance.departures s M`
- `right : PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L = PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t M`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_error`

If the number of additional links is specified, charge one
displacement bound per additional link.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_error.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} {z Z e : ι → ℝ} {w W f : κ → ℝ} {D : ℝ}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) (sub : L ⊆ M)
  (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w -
        PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f + ↑(M \ L).card * D
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`
- `sub : L ⊆ M`
- `limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_bound`

All possible extensions of a confirmed matching are covered if each
additional link has displacement at most D in absolute value.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_bound.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} {z Z e : ι → ℝ} {w W f : κ → ℝ} {D : ℝ}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
  (more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M) (sub : L ⊆ M) (hd : 0 ≤ D)
  (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
  |PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w -
        PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W| ≤
    PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f +
      ↑(min (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card
            (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card) *
        D
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`
- `more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`
- `sub : L ⊆ M`
- `hd : 0 ≤ D`
- `limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.positive_extension`

Strictly positive displacement survives every admissible extension
when the confirmed estimate exceeds both sources of uncertainty.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.positive_extension.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} {z Z e : ι → ℝ} {w W f : κ → ℝ} {D : ℝ}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j) (hd : 0 ≤ D)
  (margin :
    PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f +
        ↑(min (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card
              (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card) *
          D <
      PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W)
  (more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M) (sub : L ⊆ M)
  (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
  0 < PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`
- `hd : 0 ≤ D`
- `margin : PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f + ↑(min (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card) * D < PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W`
- `more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`
- `sub : L ⊆ M`
- `limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_mean`

Bound the mean displacement of any surviving cohort that extends
the confirmed links. The two endpoints correspond to no extra links and
as many extra links as possible. The actual cohort size is unknown.
At least one confirmed link is required.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.extension_mean.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ}
  {L M : Finset (ι × κ)} {z Z e : ι → ℝ} {w W f : κ → ℝ} {D : ℝ}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (nonempty : L.Nonempty)
  (hz : ∀ i ∈ s, |z i - Z i| ≤ e i) (hw : ∀ j ∈ t, |w j - W j| ≤ f j)
  (more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M) (sub : L ⊆ M)
  (limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D) :
  have x := PhyslibColdAtoms.Simulation.PopulationBalance.movement L Z W;
  have E := PhyslibColdAtoms.Simulation.PopulationBalance.movementError L e f;
  have l := ↑L.card;
  have k :=
    min ↑(PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card
      ↑(PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card;
  min ((x - E) / l) ((x - E - k * D) / (l + k)) ≤
      PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w / ↑M.card ∧
    PhyslibColdAtoms.Simulation.PopulationBalance.movement M z w / ↑M.card ≤
      max ((x + E) / l) ((x + E + k * D) / (l + k))
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `nonempty : L.Nonempty`
- `hz : ∀ i ∈ s, |z i - Z i| ≤ e i`
- `hw : ∀ j ∈ t, |w j - W j| ≤ f j`
- `more : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t M`
- `sub : L ⊆ M`
- `limit : ∀ p ∈ M \ L, |w p.2 - z p.1| ≤ D`

### `PhyslibColdAtoms.Simulation.PopulationBalance.opposite_extensions`

The confirmed displacement is one. The remaining source can link to
a score of two or minus two, so the two possible totals are three and
minus one. Each attains an endpoint of the uncertainty interval for
D = 2 with exact readings.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.opposite_extensions :
  have s := {0, 1};
  have t := {0, 1, 2};
  have L := {(0, 0)};
  have A := {(0, 0), (1, 1)};
  have B := {(0, 0), (1, 2)};
  have z := fun x => 0;
  have w := fun j => if j = 0 then 1 else if j = 1 then 2 else -2;
  PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L ∧
    PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t A ∧
      PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t B ∧
        L ⊆ A ∧
          L ⊆ B ∧
            min (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card
                  (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card =
                1 ∧
              (∀ p ∈ A \ L, |w p.2 - z p.1| ≤ 2) ∧
                (∀ p ∈ B \ L, |w p.2 - z p.1| ≤ 2) ∧
                  PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w = 1 ∧
                    PhyslibColdAtoms.Simulation.PopulationBalance.movement A z w = 3 ∧
                      PhyslibColdAtoms.Simulation.PopulationBalance.movement B z w = -1
```
