# Momentum strips with variable flight time, width and count

Module `PhyslibColdAtoms.Scattering.StripDesign`, source [`PhyslibColdAtoms/Scattering/StripDesign.lean`](../../../PhyslibColdAtoms/Scattering/StripDesign.lean).

## Overview

With a fixed kick, the difference of squared momenta is affine in the
sheared coordinate. At flight time t each full turn of the relative free
phase shifts the centre along the first axis by 4π/t. A phase tolerance
h gives a strip of full width 4h/t in that coordinate. The other two
widths stay at 1/50. A single inequality on the outermost edge keeps all
the selected inputs within the pulse's detuning range.

## Key results

* `StripDesign.detuning_iff` proves that the outer-edge constraint is exact.
* `StripDesign.peak_detuning` shows the greatest detuning is attained.
* `StripDesign.selection` supplies a filter for the calibrated pulse.
* `StripDesign.mem_iff` describes the integer turn and phase error.
* `StripDesign.energy` bounds the kinetic difference over every strip.
* `StripDesign.volume_eq` counts all strips, including the central one.

## Hypotheses

The residual phase half-width is positive and at most 0.3 radians.
The turn range is symmetric about zero. The kinetic coefficient is one. The detuning condition includes
both edges of the outermost strips.

### `PhyslibColdAtoms.Scattering.StripDesign`

Parameters of a finite collection of parallel strips at full turns
of the relative free phase.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign : Type
```

Definition:

```lean
structure StripDesign where
  /-- Time between release and the start of the pulse. -/
  time : ℝ
  /-- Largest allowed absolute residual phase, in radians. -/
  width : ℝ
  /-- Largest allowed absolute turn number. There are 2r + 1 strips. -/
  radius : ℕ
  /-- Nonempty interior in the phase coordinate. -/
  positive : 0 < width
  /-- The half-width is small compared with a full turn. -/
  narrow : width ≤ 0.3
  /-- Even the outer edge has scaled detuning at most 0.0001. -/
  fits : 2 * Real.pi * (radius : ℝ) + width ≤ time / 320000
```

### `PhyslibColdAtoms.Scattering.StripDesign.time_pos`

The flight time is strictly positive.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.time_pos (D : PhyslibColdAtoms.Scattering.StripDesign) :
  0 < D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.width_le`

The upper edge may never exceed the pulse tolerance, even in the
absence of side strips.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.width_le (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.width ≤ D.time / 320000
```

### `PhyslibColdAtoms.Scattering.StripDesign.turns`

The chosen turn numbers, including both endpoints.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.turns (D : PhyslibColdAtoms.Scattering.StripDesign) :
  Finset ℤ
```

Definition:

```lean
def turns : Finset ℤ := Finset.Icc (-(D.radius : ℤ)) (D.radius : ℤ)
```

### `PhyslibColdAtoms.Scattering.StripDesign.strip`

First-input strip centred on the m-th full turn.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.strip (D : PhyslibColdAtoms.Scattering.StripDesign)
  (m : ℤ) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def strip (m : ℤ) : Set Space3 :=
  kickCell (4 * Real.pi * (m : ℝ) / D.time) (2 * D.width / D.time) (1 / 100)
```

### `PhyslibColdAtoms.Scattering.StripDesign.measurable_strip`

The strip is a measurable set of labels.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.measurable_strip
  (D : PhyslibColdAtoms.Scattering.StripDesign) (m : ℤ) : MeasurableSet (D.strip m)
```

### `PhyslibColdAtoms.Scattering.StripDesign.mem_strip`

The phase condition on one turn in the sheared coordinates.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.mem_strip (D : PhyslibColdAtoms.Scattering.StripDesign)
  {k : PhyslibColdAtoms.Scattering.Space3} {m : ℤ} :
  k ∈ D.strip m ↔
    |D.time * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤
        D.width ∧
      |k.ofLp 1| ≤ 1 / 100 ∧ |k.ofLp 2| ≤ 1 / 100
```

### `PhyslibColdAtoms.Scattering.StripDesign.turn_unique`

One radian around each full turn still separates the turns.
This leaves room for opposite shifts of the local filters.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.turn_unique {m n : ℤ} {x : ℝ}
  (hm : |x - 2 * Real.pi * ↑m| ≤ 1) (hn : |x - 2 * Real.pi * ↑n| ≤ 1) : m = n
```

Hypotheses:

- `hm : |x - 2 * Real.pi * ↑m| ≤ 1`
- `hn : |x - 2 * Real.pi * ↑n| ≤ 1`

### `PhyslibColdAtoms.Scattering.StripDesign.disjoint`

A shared momentum label cannot describe separate turns.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.disjoint (D : PhyslibColdAtoms.Scattering.StripDesign) :
  Pairwise (Function.onFun Disjoint D.strip)
```

### `PhyslibColdAtoms.Scattering.StripDesign.candidates`

Candidate labels before imposing the pulse's detuning limit.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.candidates (t h : ℝ) (r : ℕ) :
  Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def candidates (t h : ℝ) (r : ℕ) : Set Space3 :=
  {k | ∃ m : ℤ, (-(r : ℤ) ≤ m ∧ m ≤ (r : ℤ)) ∧
    |t * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ h ∧
    |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100}
```

### `PhyslibColdAtoms.Scattering.StripDesign.detuning_iff`

The outer-edge constraint is both necessary and sufficient for
every candidate label to lie in the certified detuning range.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.detuning_iff {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (r : ℕ) :
  (∀ k ∈ PhyslibColdAtoms.Scattering.StripDesign.candidates t h r,
      |PhyslibColdAtoms.Scattering.kickDetuning k| ≤ 1e-4) ↔
    2 * Real.pi * ↑r + h ≤ t / 320000
```

Hypotheses:

- `ht : 0 < t`
- `hh : 0 ≤ h`

### `PhyslibColdAtoms.Scattering.StripDesign.strip_subset`

Each selected turn is inside the original transverse ball.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.strip_subset (D : PhyslibColdAtoms.Scattering.StripDesign)
  {m : ℤ} (hm : m ∈ D.turns) : D.strip m ⊆ PhyslibColdAtoms.Scattering.transverseRegion
```

Hypotheses:

- `hm : m ∈ D.turns`

### `PhyslibColdAtoms.Scattering.StripDesign.selection`

The filter selects all the chosen turns with the same local kick.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.selection (D : PhyslibColdAtoms.Scattering.StripDesign) :
  PhyslibColdAtoms.Scattering.KickSelection
```

Definition:

```lean
def selection : KickSelection where
  labels := ⋃ m ∈ D.turns, D.strip m
  measurable := Finset.measurableSet_biUnion _ fun m _ => D.measurable_strip m
  subset := iUnion₂_subset fun _ hm => D.strip_subset hm
  detuning := by
    intro k hk
    obtain ⟨m, hm, hk⟩ := mem_iUnion₂.mp hk
    exact D.turn_detuning hm hk
```

### `PhyslibColdAtoms.Scattering.StripDesign.mem_iff`

Membership is equivalent to a residual phase condition at a chosen
turn and the two transverse bounds.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.mem_iff (D : PhyslibColdAtoms.Scattering.StripDesign)
  {k : PhyslibColdAtoms.Scattering.Space3} :
  k ∈ D.selection.labels ↔
    ∃ m,
      (-↑D.radius ≤ m ∧ m ≤ ↑D.radius) ∧
        |D.time * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤
            D.width ∧
          |k.ofLp 1| ≤ 1 / 100 ∧ |k.ofLp 2| ≤ 1 / 100
```

### `PhyslibColdAtoms.Scattering.StripDesign.peak_detuning`

The outer edge of the highest turn realises the maximum absolute
detuning, including when the design saturates the pulse tolerance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.peak_detuning
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  IsGreatest ((fun k => |PhyslibColdAtoms.Scattering.kickDetuning k|) '' D.selection.labels)
    (32 * ((2 * Real.pi * ↑D.radius + D.width) / D.time))
```

### `PhyslibColdAtoms.Scattering.StripDesign.energy`

Uniform bound on kinetic energy differences, including both edges.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.energy (D : PhyslibColdAtoms.Scattering.StripDesign)
  {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ D.selection.labels) :
  |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 1 / 320000
```

Hypotheses:

- `hk : k ∈ D.selection.labels`

### `PhyslibColdAtoms.Scattering.StripDesign.sum_volume`

Equal-volume subsets of the selected strips add without overlap.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sum_volume (D : PhyslibColdAtoms.Scattering.StripDesign)
  (U : ℤ → Set PhyslibColdAtoms.Scattering.Space3) (hu : ∀ (m : ℤ), U m ⊆ D.strip m)
  (hm : ∀ (m : ℤ), MeasurableSet (U m)) {v : ℝ}
  (hv : ∀ (m : ℤ), MeasureTheory.volume.real (U m) = v) :
  MeasureTheory.volume.real (⋃ m ∈ D.turns, U m) = (2 * ↑D.radius + 1) * v
```

Hypotheses:

- `hu : ∀ (m : ℤ), U m ⊆ D.strip m`
- `hm : ∀ (m : ℤ), MeasurableSet (U m)`
- `hv : ∀ (m : ℤ), MeasureTheory.volume.real (U m) = v`

### `PhyslibColdAtoms.Scattering.StripDesign.strip_volume`

Each strip has the same label volume, independent of the turn.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.strip_volume (D : PhyslibColdAtoms.Scattering.StripDesign)
  (m : ℤ) : MeasureTheory.volume.real (D.strip m) = 16e-4 * D.width / D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.volume_eq`

The volume is proportional to the number of strips and their phase
half-width, and inversely proportional to flight time.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.volume_eq (D : PhyslibColdAtoms.Scattering.StripDesign) :
  MeasureTheory.volume.real D.selection.labels = 16e-4 * D.width * (2 * ↑D.radius + 1) / D.time
```
