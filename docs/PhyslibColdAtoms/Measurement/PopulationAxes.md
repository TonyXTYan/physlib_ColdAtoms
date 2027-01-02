# Which populations may control the analyser axes?

Module `PhyslibColdAtoms.Measurement.PopulationAxes`, source [`PhyslibColdAtoms/Measurement/PopulationAxes.lean`](../../../PhyslibColdAtoms/Measurement/PopulationAxes.lean).

## Overview

A programme specifies both local axes, one for each possible setting.
A family of fixed-population experiments takes the two programmes to
a binary table. This allows different populations to have different
states, contrasts and responses. We compare three choices of information
available before the independent setting bits are drawn.

## Key results

* `Source.blind_subset_adapted` and `Source.adapted_subset_announced`
  compare fixed axes, local count feed-forward and public announcement
  of the pair of counts.
* `Source.announced_le` bounds even the last experiment by the average of
  the sector bounds.
* `Source.adapted_max_iff` gives an exact compatibility test for reaching
  that bound using just the local populations.

These comparisons assume the same source and family of experiments.
Providing the counts must leave the stipulated conditional tables intact.

### `PhyslibColdAtoms.PopulationBell.Source.blind`

Both programmes are fixed without knowing either population.

```lean
def PhyslibColdAtoms.PopulationBell.Source.blind.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (A : α) (B : β) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def blind (A : α) (B : β) : Table := S.mix fun i => K i A B
```

### `PhyslibColdAtoms.PopulationBell.Source.adapted`

Each programme uses just the atom count on its own side.

```lean
def PhyslibColdAtoms.PopulationBell.Source.adapted.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (A : ℕ → α) (B : ℕ → β) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def adapted (A : ℕ → α) (B : ℕ → β) : Table :=
  S.mix fun i => K i (A (S.left i)) (B (S.right i))
```

### `PhyslibColdAtoms.PopulationBell.Source.announced`

Both counts are public before either setting is chosen. Extra source
information at a given pair of counts remains hidden.

```lean
def PhyslibColdAtoms.PopulationBell.Source.announced.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (A : ℕ × ℕ → α) (B : ℕ × ℕ → β) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def announced (A : ℕ × ℕ → α) (B : ℕ × ℕ → β) : Table :=
  S.mix fun i => K i (A (S.left i, S.right i)) (B (S.left i, S.right i))
```

### `PhyslibColdAtoms.PopulationBell.Source.blindScores`

Magnitudes attained without using the counts.

```lean
def PhyslibColdAtoms.PopulationBell.Source.blindScores.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (x y : Bool) : Set ℝ
```

Definition:

```lean
def blindScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.blind K A B) x y|}
```

### `PhyslibColdAtoms.PopulationBell.Source.adaptedScores`

Magnitudes attained using just the local count at each station.

```lean
def PhyslibColdAtoms.PopulationBell.Source.adaptedScores.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (x y : Bool) : Set ℝ
```

Definition:

```lean
def adaptedScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.adapted K A B) x y|}
```

### `PhyslibColdAtoms.PopulationBell.Source.announcedScores`

Magnitudes attained with the two counts announced.

```lean
def PhyslibColdAtoms.PopulationBell.Source.announcedScores.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (x y : Bool) : Set ℝ
```

Definition:

```lean
def announcedScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.announced K A B) x y|}
```

### `PhyslibColdAtoms.PopulationBell.Source.blind_subset_adapted`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.blind_subset_adapted.{u_1, u_2, u_3} {ι : Type u_1}
  {α : Type u_2} {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (x y : Bool) :
  S.blindScores K x y ⊆ S.adaptedScores K x y
```

### `PhyslibColdAtoms.PopulationBell.Source.adapted_subset_announced`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.adapted_subset_announced.{u_1, u_2, u_3} {ι : Type u_1}
  {α : Type u_2} {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (K : ι → α → β → PhyslibQuantumMechanics.Fine.Table) (x y : Bool) :
  S.adaptedScores K x y ⊆ S.announcedScores K x y
```

### `PhyslibColdAtoms.PopulationBell.Source.announced_le`

The same upper bound works if optimising the axes separately at
each announced pair of counts. No independence of populations is used.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.announced_le.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  {K : ι → α → β → PhyslibQuantumMechanics.Fine.Table} {m : ι → ℝ} {x y : Bool}
  (h :
    ∀ (i : ι),
      0 < S.weight i → ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i)
  (s : ℝ) : s ∈ S.announcedScores K x y → s ≤ ∑ i, S.weight i * m i
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i`
- `s ∈ S.announcedScores K x y`

### `PhyslibColdAtoms.PopulationBell.Source.adapted_max`

A local count programme that attains each positive signed maximum
also maximises the absolute score, even among publicly informed choices.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.adapted_max.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  {K : ι → α → β → PhyslibQuantumMechanics.Fine.Table} {m : ι → ℝ} {x y : Bool}
  (h :
    ∀ (i : ι),
      0 < S.weight i → ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i)
  (A : ℕ → α) (B : ℕ → β)
  (ht :
    ∀ (i : ι),
      0 < S.weight i →
        PhyslibQuantumMechanics.Fine.score (K i (A (S.left i)) (B (S.right i))) x y = m i) :
  IsGreatest (S.adaptedScores K x y) (∑ i, S.weight i * m i) ∧
    IsGreatest (S.announcedScores K x y) (∑ i, S.weight i * m i)
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i`
- `ht : ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.score (K i (A (S.left i)) (B (S.right i))) x y = m i`

### `PhyslibColdAtoms.PopulationBell.Source.adapted_max_iff`

Local attainability is equivalent to simultaneous sector optima of
one sign with compatible axes. Alice's programme must agree on labels
with equal left counts, and Bob's on labels with equal right counts.
Unused labels can be assigned the same programme at no cost.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.adapted_max_iff.{u_1, u_2, u_3} {ι : Type u_1} {α : Type u_2}
  {β : Type u_3} [Fintype ι] (S : PhyslibColdAtoms.PopulationBell.Source ι)
  {K : ι → α → β → PhyslibQuantumMechanics.Fine.Table} {m : ι → ℝ} {x y : Bool} [Nonempty α]
  [Nonempty β]
  (h :
    ∀ (i : ι),
      0 < S.weight i →
        ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i) :
  IsGreatest (S.adaptedScores K x y) (∑ i, S.weight i * m i) ↔
    ∃ A B,
      Function.FactorsThrough A S.left ∧
        Function.FactorsThrough B S.right ∧
          ((∀ (i : ι),
              0 < S.weight i → PhyslibQuantumMechanics.Fine.score (K i (A i) (B i)) x y = m i) ∨
            ∀ (i : ι),
              0 < S.weight i → PhyslibQuantumMechanics.Fine.score (K i (A i) (B i)) x y = -m i)
```

Hypotheses:

- `[Nonempty α]`
- `[Nonempty β]`
- `h : ∀ (i : ι), 0 < S.weight i → ∀ (A : α) (B : β), |PhyslibQuantumMechanics.Fine.score (K i A B) x y| ≤ m i`
