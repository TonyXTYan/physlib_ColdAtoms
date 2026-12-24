# How fast every axis of a released condensate expands

Module `PhyslibColdAtoms.TimeOfFlight.ExpansionRates`, source [`PhyslibColdAtoms/TimeOfFlight/ExpansionRates.lean`](../../../PhyslibColdAtoms/TimeOfFlight/ExpansionRates.lean).

## Overview

`TimeOfFlight/MomentEquations` bounds what the quantum pressure does to a released condensate. The bound
is as good as the slowest axis allows, so it needs a function that no axis falls behind. Let `W` be the
tightest axis, and `κ` the smallest over the largest trap frequency. Then

`G(t) = 1 + κ² (b_W(t) - 1)`

has `G ≤ bⱼ` and `Ġ/G ≤ ḃⱼ/bⱼ` for every axis `j`, in every harmonic trap. In a round trap `G = b`.
The other quantity that enters is `∫ ωⱼ/(bⱼ G) dt`, for the worst axis. It is at most

`L(t) = (√6/κ) arctan(κ √(b_W(t) - 1))`,

which is below `√6 √(b_W - 1)`, whatever the shape of the trap, and below `√(3/2) π/κ` at all times.

## Key results

* `IsScaling.speed_ge`, `IsScaling.stretch_ge`, `IsScaling.stretch_le` : the growth of any axis compared
  with that of the tightest one.
* `Comparison`, `comparison` : `G` and `L` have the properties that the bounds use.
* `expansionLength_le_sqrt`, `expansionLength_le` : the two bounds on `L`.

### `PhyslibColdAtoms.TimeOfFlight.le_of_slope`

A function with a non-negative slope inside an interval does not decrease.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.le_of_slope {f f' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
  (hf : ContinuousOn f (Set.Icc a c)) (h : ∀ t ∈ Set.Ioo a c, HasDerivAt f (f' t) t)
  (h0 : ∀ t ∈ Set.Ioo a c, 0 ≤ f' t) : f a ≤ f c
```

Hypotheses:

- `hac : a ≤ c`
- `hf : ContinuousOn f (Set.Icc a c)`
- `h : ∀ t ∈ Set.Ioo a c, HasDerivAt f (f' t) t`
- `h0 : ∀ t ∈ Set.Ioo a c, 0 ≤ f' t`

### `PhyslibColdAtoms.TimeOfFlight.Comparison`

What the bounds need of the functions `G` and `L`, with slopes `G'` and `L'`.

```lean
structure PhyslibColdAtoms.TimeOfFlight.Comparison (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (G G' L L' : ℝ → ℝ) :
  Prop
```

Definition:

```lean
structure Comparison (ω : Fin 3 → ℝ) (b v : ℝ → Fin 3 → ℝ) (G G' L L' : ℝ → ℝ) : Prop where
  contG : ContinuousOn G (Ici 0)
  contL : ContinuousOn L (Ici 0)
  derivG : ∀ t, 0 < t → HasDerivAt G (G' t) t
  derivL : ∀ t, 0 < t → HasDerivAt L (L' t) t
  G_zero : G 0 = 1
  L_zero : L 0 = 0
  G_pos : ∀ t, 0 ≤ t → 0 < G t
  slow : ∀ t, 0 < t → ∀ j, G' t ≤ v t j / b t j * G t
  rate : ∀ t, 0 < t → ∀ j, ω j / b t j ≤ L' t * G t
```

## A. All axes against the tightest one

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.continuous_stretch`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.continuous_stretch {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (j : Fin 3) : Continuous fun t => b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.continuous_speed`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.continuous_speed {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (j : Fin 3) : Continuous fun t => v t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_le`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : v t j ≤ ω j / ω i₀ * v t i₀
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_le`

No axis stretches more than in proportion to its frequency.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
  b t j ≤ 1 + ω j / ω i₀ * (b t i₀ - 1)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_le_tight`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_le_tight {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) : b t j ≤ b t i₀
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_ge`

Every axis has at least the share `(ωⱼ/ω_W)²` of the speed of the tightest one.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_ge {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
  (ω j / ω i₀) ^ 2 * v t i₀ ≤ v t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_ge`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.stretch_ge {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
  1 + (ω j / ω i₀) ^ 2 * (b t i₀ - 1) ≤ b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_tight_ge`

The tightest axis carries at least a third of the energy of the expansion.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_tight_ge {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) {t : ℝ} (ht : 0 ≤ t) :
  2 * ω i₀ ^ 2 * (b t i₀ - 1) ≤ 3 * v t i₀ ^ 2 * b t i₀
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.one_lt_stretch`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.one_lt_stretch {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {t : ℝ}
  (ht : 0 < t) (j : Fin 3) : 1 < b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `ht : 0 < t`

## B. The slowest factor and the length

### `PhyslibColdAtoms.TimeOfFlight.slowFactor`

`G = 1 + κ² (b_W - 1)`.

```lean
def PhyslibColdAtoms.TimeOfFlight.slowFactor (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def slowFactor (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ := 1 + κ ^ 2 * (β t - 1)
```

### `PhyslibColdAtoms.TimeOfFlight.expansionLength`

`L = (√6/κ) arctan(κ √(b_W - 1))`.

```lean
def PhyslibColdAtoms.TimeOfFlight.expansionLength (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def expansionLength (κ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  √6 / κ * Real.arctan (κ * √(β t - 1))
```

### `PhyslibColdAtoms.TimeOfFlight.expansionLength_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.expansionLength_nonneg {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) :
  0 ≤ PhyslibColdAtoms.TimeOfFlight.expansionLength κ β t
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.TimeOfFlight.expansionLength_le_sqrt`

A bound that does not see the shape of the trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.expansionLength_le_sqrt {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.expansionLength κ β t ≤ √6 * √(β t - 1)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.TimeOfFlight.expansionLength_le`

A bound that does not see the time.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.expansionLength_le {κ : ℝ} (hκ : 0 < κ) (β : ℝ → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.expansionLength κ β t ≤ √6 / κ * (Real.pi / 2)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.hasDerivAt_slowFactor`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.hasDerivAt_slowFactor {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {i₀ : Fin 3} (κ t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.TimeOfFlight.slowFactor κ fun t => b t i₀) (κ ^ 2 * v t i₀) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.one_le_slowFactor`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.one_le_slowFactor {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {i₀ : Fin 3} (κ t : ℝ) :
  1 ≤ PhyslibColdAtoms.TimeOfFlight.slowFactor κ (fun t => b t i₀) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.slowFactor_le`

`G ≤ bⱼ`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.slowFactor_le {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) (hj : ∀ (j : Fin 3), ω j₀ ≤ ω j) {t : ℝ} (ht : 0 ≤ t)
  (j : Fin 3) : PhyslibColdAtoms.TimeOfFlight.slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t ≤ b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `hj : ∀ (j : Fin 3), ω j₀ ≤ ω j`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.slowFactor_rate`

`Ġ/G ≤ ḃⱼ/bⱼ`: no axis grows at a lower relative rate than `G`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.slowFactor_rate {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) (hj : ∀ (j : Fin 3), ω j₀ ≤ ω j) {t : ℝ} (ht : 0 ≤ t)
  (j : Fin 3) :
  (ω j₀ / ω i₀) ^ 2 * v t i₀ ≤
    v t j / b t j * PhyslibColdAtoms.TimeOfFlight.slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `hj : ∀ (j : Fin 3), ω j₀ ≤ ω j`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.comparison`

**Both comparison functions exist for every harmonic trap.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.comparison {ω : Fin 3 → ℝ} {b v : ℝ → Fin 3 → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin 3), 0 < ω i) {i₀ j₀ : Fin 3}
  (hi : ∀ (j : Fin 3), ω j ≤ ω i₀) (hj : ∀ (j : Fin 3), ω j₀ ≤ ω j) :
  PhyslibColdAtoms.TimeOfFlight.Comparison ω b v
    (PhyslibColdAtoms.TimeOfFlight.slowFactor (ω j₀ / ω i₀) fun t => b t i₀)
    (fun t => (ω j₀ / ω i₀) ^ 2 * v t i₀)
    (PhyslibColdAtoms.TimeOfFlight.expansionLength (ω j₀ / ω i₀) fun t => b t i₀) fun t =>
    √6 / 2 *
      (v t i₀ /
        (√(b t i₀ - 1) *
          PhyslibColdAtoms.TimeOfFlight.slowFactor (ω j₀ / ω i₀) (fun t => b t i₀) t))
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin 3), 0 < ω i`
- `hi : ∀ (j : Fin 3), ω j ≤ ω i₀`
- `hj : ∀ (j : Fin 3), ω j₀ ≤ ω j`
