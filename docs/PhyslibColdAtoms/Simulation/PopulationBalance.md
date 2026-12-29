# Changes of a score in two observations of a population

Module `PhyslibColdAtoms.Simulation.PopulationBalance`, source [`PhyslibColdAtoms/Simulation/PopulationBalance.lean`](../../../PhyslibColdAtoms/Simulation/PopulationBalance.lean).

## Overview

A mean position can move even if every particle that can be followed stays
still. Match some entries in an earlier observation to some entries in a
later one. No entry may occur twice. Give each entry a scalar score, for
example the position of a vortex multiplied by its sign.

The change in total score is the sum of the changes along the matched pairs,
plus the scores of the unmatched later entries, minus the scores of the
unmatched earlier entries. This holds even for empty observations. For a
change of mean, centre the unmatched scores on the initial mean and divide
the combined change by the final count.

An unmatched entry may simply have been masked or difficult to follow.
The identity assigns no physical cause to an arrival or a departure.

## Key results

* `Matching.counts` and `Matching.total_change` account for every entry once.
* `Matching.mean_change` keeps the change of population size explicit.
* `Matching.mean_change_centred` separates motion from changes of membership.
* `Matching.fixed_cohort`, `complete_replacement` and `membership_only`
  illustrate the limits and the effect of losing one entry.

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching`

An injective partial correspondence. Both endpoints belong to their
respective observations. Two pairs agree at either end exactly when they
agree at the other.

```lean
structure PhyslibColdAtoms.Simulation.PopulationBalance.Matching.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) : Prop
```

Definition:

```lean
structure Matching (s : Finset ι) (t : Finset κ) (L : Finset (ι × κ)) : Prop where
  source : L.image Prod.fst ⊆ s
  target : L.image Prod.snd ⊆ t
  unique : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 ↔ p.2 = q.2
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.departures`

Earlier entries with no later partner.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.departures.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] (s : Finset ι) (L : Finset (ι × κ)) : Finset ι
```

Definition:

```lean
def departures (s : Finset ι) (L : Finset (ι × κ)) : Finset ι := s \ L.image Prod.fst
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.arrivals`

Later entries with no earlier partner.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.arrivals.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq κ] (t : Finset κ) (L : Finset (ι × κ)) : Finset κ
```

Definition:

```lean
def arrivals (t : Finset κ) (L : Finset (ι × κ)) : Finset κ := t \ L.image Prod.snd
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.movement`

Total change along the pairs, each counted once.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.movement.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ
```

Definition:

```lean
def movement (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  ∑ p ∈ L, (w p.2 - z p.1)
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.mean`

Arithmetic mean, used only on nonempty observations.

```lean
def PhyslibColdAtoms.Simulation.PopulationBalance.mean.{u_1} {ι : Type u_1} (s : Finset ι) (z : ι → ℝ) :
  ℝ
```

Definition:

```lean
def mean (s : Finset ι) (z : ι → ℝ) : ℝ := (∑ i ∈ s, z i) / #s
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.counts`

The matched population has the same size in both observations.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.counts.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) :
  (PhyslibColdAtoms.Simulation.PopulationBalance.departures s L).card + L.card = s.card ∧
    (PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L).card + L.card = t.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.total_change`

Change in total score, valid also when either observation or the
correspondence is empty.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.total_change.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (z : ι → ℝ) (w : κ → ℝ) :
  ∑ j ∈ t, w j - ∑ i ∈ s, z i =
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w +
        ∑ j ∈ PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L, w j -
      ∑ i ∈ PhyslibColdAtoms.Simulation.PopulationBalance.departures s L, z i
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`

### `PhyslibColdAtoms.Simulation.PopulationBalance.movement_centred`

A common shift of the scores does not change the motion of matched entries.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.movement_centred.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} (L : Finset (ι × κ)) (z : ι → ℝ) (w : κ → ℝ) (c : ℝ) :
  (PhyslibColdAtoms.Simulation.PopulationBalance.movement L (fun i => z i - c) fun j => w j - c) =
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_change`

Divide by the final count and correct for the change of denominator
using the initial mean. Both observations must be nonempty.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_change.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (hs : s.Nonempty)
  (ht : t.Nonempty) (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.mean t w -
      PhyslibColdAtoms.Simulation.PopulationBalance.mean s z =
    (PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w +
            ∑ j ∈ PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L, w j -
          ∑ i ∈ PhyslibColdAtoms.Simulation.PopulationBalance.departures s L, z i) /
        ↑t.card +
      (↑s.card - ↑t.card) * PhyslibColdAtoms.Simulation.PopulationBalance.mean s z / ↑t.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hs : s.Nonempty`
- `ht : t.Nonempty`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_change_centred`

Changes of membership enter through the deviations from the initial
mean. No division by the number of matched entries is needed.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.mean_change_centred.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (hs : s.Nonempty)
  (ht : t.Nonempty) (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.mean t w -
      PhyslibColdAtoms.Simulation.PopulationBalance.mean s z =
    (PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w +
          ∑ j ∈ PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L,
            (w j - PhyslibColdAtoms.Simulation.PopulationBalance.mean s z) -
        ∑ i ∈ PhyslibColdAtoms.Simulation.PopulationBalance.departures s L,
          (z i - PhyslibColdAtoms.Simulation.PopulationBalance.mean s z)) /
      ↑t.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hs : s.Nonempty`
- `ht : t.Nonempty`

### `PhyslibColdAtoms.Simulation.PopulationBalance.Matching.fixed_cohort`

If every entry in both observations has a partner, only motion remains.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.Matching.fixed_cohort.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L) (hs : s.Nonempty)
  (ht : t.Nonempty) (ho : PhyslibColdAtoms.Simulation.PopulationBalance.departures s L = ∅)
  (hi : PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L = ∅) (z : ι → ℝ) (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.mean t w -
      PhyslibColdAtoms.Simulation.PopulationBalance.mean s z =
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z w / ↑t.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L`
- `hs : s.Nonempty`
- `ht : t.Nonempty`
- `ho : PhyslibColdAtoms.Simulation.PopulationBalance.departures s L = ∅`
- `hi : PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t L = ∅`

### `PhyslibColdAtoms.Simulation.PopulationBalance.same_labels`

A full correspondence within one set, with every entry keeping its label.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.same_labels.{u_1} {ι : Type u_1} [DecidableEq ι]
  (s : Finset ι) :
  PhyslibColdAtoms.Simulation.PopulationBalance.Matching s s (Finset.image (fun i => (i, i)) s) ∧
    PhyslibColdAtoms.Simulation.PopulationBalance.departures s (Finset.image (fun i => (i, i)) s) =
        ∅ ∧
      PhyslibColdAtoms.Simulation.PopulationBalance.arrivals s (Finset.image (fun i => (i, i)) s) =
        ∅
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.complete_replacement`

With no links, the earlier observation departs in full and the later
one arrives in full. This includes an empty observation.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.complete_replacement.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ) (z : ι → ℝ)
  (w : κ → ℝ) :
  PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t ∅ ∧
    PhyslibColdAtoms.Simulation.PopulationBalance.departures s ∅ = s ∧
      PhyslibColdAtoms.Simulation.PopulationBalance.arrivals t ∅ = t ∧
        PhyslibColdAtoms.Simulation.PopulationBalance.movement ∅ z w = 0
```

### `PhyslibColdAtoms.Simulation.PopulationBalance.membership_only`

A pair of scores zero and two loses the zero. The sole surviving entry
does not move, the total is unchanged, yet the mean rises by one.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationBalance.membership_only :
  have s := {0, 2};
  have t := {2};
  have L := {(2, 2)};
  have z := fun i => ↑i;
  PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L ∧
    PhyslibColdAtoms.Simulation.PopulationBalance.movement L z z = 0 ∧
      ∑ i ∈ t, z i = ∑ i ∈ s, z i ∧
        PhyslibColdAtoms.Simulation.PopulationBalance.mean t z -
            PhyslibColdAtoms.Simulation.PopulationBalance.mean s z =
          1
```
