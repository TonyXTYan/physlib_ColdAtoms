# The scaling equations of a released condensate

Module `PhyslibColdAtoms.TimeOfFlight.ScalingEquations`, source [`PhyslibColdAtoms/TimeOfFlight/ScalingEquations.lean`](../../../PhyslibColdAtoms/TimeOfFlight/ScalingEquations.lean).

## Overview

A condensate in the Thomas-Fermi regime that is released from a trap with frequencies `ωᵢ` keeps its
shape, and its length along axis `i` grows by a factor `bᵢ(t)` with

`b̈ᵢ = ωᵢ² / (bᵢ ∏ⱼ bⱼ)`, `bᵢ(0) = 1`, `ḃᵢ(0) = 0`.

Why these are the equations is the subject of `TimeOfFlight/CondensateExpansion`. This file is about
their solution, in any number of dimensions. No smallness of an aspect ratio is assumed.

## Key results

* `exists_isScaling`, `IsScaling.unique` : there is one solution, and it exists for all times.
* `IsScaling.sum_sq_eq` : energy, `∑ (ḃᵢ/ωᵢ)² = 2 (1 - 1/∏ bⱼ)`.
* `IsScaling.exists_velocity` : the expansion speeds settle, `ḃᵢ → vᵢ > 0` and `bᵢ/t → vᵢ`, with
  `∑ (vᵢ/ωᵢ)² = 2`.
* `IsScaling.inversion` : **the aspect ratio inverts**. If `ωⱼ < ωᵢ`, the cloud starts out shorter along
  `i`, the two lengths `bᵢ/ωᵢ` and `bⱼ/ωⱼ` are equal at exactly one time, and from then on the cloud
  is longer along `i`. `IsScaling.limit_ratio` : their ratio tends to a limit above one.
* `IsScaling.speed_div_mono` : the speeds `ḃᵢ/ωᵢ` are ordered like the frequencies at all times.
* `isScaling_tube` : for an infinitely long tube, `b = √(1 + ω²t²)` across and `1` along.

## A. Two tools: monotone functions from a derivative

## B. Two lengths driven by one pressure

`u` and `w` stand for the lengths along two axes, in units in which `ü = P/u` and `ẅ = P/w` with the
same factor `P`.

## C. The scaling equations

### `PhyslibColdAtoms.TimeOfFlight.IsScaling`

`b t i` is the factor by which the cloud has grown along axis `i` and `v t i` its rate of change:
`b̈ᵢ = ωᵢ² / (bᵢ ∏ⱼ bⱼ)`, starting from `bᵢ = 1` at rest.

```lean
structure PhyslibColdAtoms.TimeOfFlight.IsScaling {d : ℕ} (ω : Fin d → ℝ) (b v : ℝ → Fin d → ℝ) : Prop
```

Definition:

```lean
structure IsScaling (ω : Fin d → ℝ) (b v : ℝ → Fin d → ℝ) : Prop where
  deriv : ∀ t i, HasDerivAt (fun t => b t i) (v t i) t
  deriv_speed : ∀ t i, HasDerivAt (fun t => v t i) (ω i ^ 2 / (b t i * ∏ j, b t j)) t
  one : ∀ i, b 0 i = 1
  rest : ∀ i, v 0 i = 0
  pos : ∀ t i, 0 < b t i
```

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.volume_pos`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.volume_pos {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) : 0 < ∏ j, b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.accel_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.accel_nonneg {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin d) :
  0 ≤ ω i ^ 2 / (b t i * ∏ j, b t j)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.accel_pos`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.accel_pos {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {i : Fin d} (hi : 0 < ω i) (t : ℝ) :
  0 < ω i ^ 2 / (b t i * ∏ j, b t j)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hi : 0 < ω i`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.one_le`

The cloud never gets smaller than it was in the trap.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.one_le {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin d) : 1 ≤ b t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_mono`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_mono {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {s t : ℝ} (hst : s ≤ t) (i : Fin d) :
  v s i ≤ v t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hst : s ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_nonneg`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_nonneg {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) : 0 ≤ v t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_pos`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_pos {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {t : ℝ} (ht : 0 < t) {i : Fin d}
  (hi : 0 < ω i) : 0 < v t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `ht : 0 < t`
- `hi : 0 < ω i`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.mono`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.mono {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
  (i : Fin d) : b s i ≤ b t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hs : 0 ≤ s`
- `hst : s ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.ge_linear`

The cloud outruns uniform motion at the speed it has at time `s`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.ge_linear {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {s t : ℝ} (hst : s ≤ t) (i : Fin d) :
  b s i + v s i * (t - s) ≤ b t i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hst : s ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.volume_mono`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.volume_mono {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
  ∏ j, b s j ≤ ∏ j, b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hs : 0 ≤ s`
- `hst : s ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.le_volume`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.le_volume {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) (i : Fin d) : b t i ≤ ∏ j, b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.hasDerivAt_volume`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.hasDerivAt_volume {d : ℕ} {ω : Fin d → ℝ}
  {b v : ℝ → Fin d → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (t : ℝ) :
  HasDerivAt (fun t => ∏ j, b t j) ((∏ j, b t j) * ∑ i, v t i / b t i) t
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.sum_sq_eq`

**Energy.** The interaction energy, which falls as `1/∏ bⱼ`, turns into motion:
`∑ (ḃᵢ/ωᵢ)² = 2 (1 - 1/∏ bⱼ)`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.sum_sq_eq {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin d), 0 < ω i) (t : ℝ) :
  ∑ i, (v t i / ω i) ^ 2 = 2 * (1 - 1 / ∏ j, b t j)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_sq_le`

No axis expands faster than `√2 ωᵢ`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_sq_le {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin d), 0 < ω i) (t : ℝ)
  (i : Fin d) : (v t i / ω i) ^ 2 ≤ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.exists_velocity`

**The speeds settle.** Each `ḃᵢ` rises to a limit `Vᵢ > 0`, the cloud grows as `Vᵢ t`, and in the
end all of the interaction energy is motion, `∑ (Vᵢ/ωᵢ)² = 2`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.exists_velocity {d : ℕ} {ω : Fin d → ℝ}
  {b v : ℝ → Fin d → ℝ} (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v)
  (hω : ∀ (i : Fin d), 0 < ω i) (hd : 0 < d) :
  ∃ V,
    (∀ (i : Fin d), 0 < V i) ∧
      (∀ (i : Fin d), Filter.Tendsto (fun t => v t i) Filter.atTop (nhds (V i))) ∧
        (∀ (i : Fin d), Filter.Tendsto (fun t => b t i / t) Filter.atTop (nhds (V i))) ∧
          ∑ i, (V i / ω i) ^ 2 = 2
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`
- `hd : 0 < d`

## D. Inversion of the aspect ratio

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.inversion`

**The aspect ratio inverts, once and for good.** The half lengths of the cloud are proportional to
`bᵢ/ωᵢ`. If the trap is tighter along `i` than along `j`, the cloud starts out shorter along `i`, the
two lengths are equal at a time `t₁ > 0`, and at every later time the cloud is longer along `i`. This
holds for any two axes of any harmonic trap, however close their frequencies are.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.inversion {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin d), 0 < ω i) {i j : Fin d}
  (hij : ω j < ω i) :
  ∃ t₁,
    0 < t₁ ∧
      (∀ t ∈ Set.Ico 0 t₁, b t i / ω i < b t j / ω j) ∧
        b t₁ i / ω i = b t₁ j / ω j ∧ ∀ (t : ℝ), t₁ < t → b t j / ω j < b t i / ω i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`
- `hij : ω j < ω i`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.limit_ratio`

**The final aspect ratio** has a limit above one: far away the cloud is still longer along the axis
that was tight. A thermal cloud ends up round instead (`tendsto_thermal_ratio`).

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.limit_ratio {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin d), 0 < ω i) {i j : Fin d}
  (hij : ω j < ω i) :
  ∃ r, 1 < r ∧ Filter.Tendsto (fun t => b t i / ω i / (b t j / ω j)) Filter.atTop (nhds r)
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`
- `hij : ω j < ω i`

## E. The solution exists and is unique

### `PhyslibColdAtoms.TimeOfFlight.exists_isScaling`

**The scaling equations have a solution for all times.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.exists_isScaling {d : ℕ} (ω : Fin d → ℝ) :
  ∃ b v, PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v
```

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.unique`

**There is only one solution.**

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.unique {d : ℕ} {ω : Fin d → ℝ} {b v b₁ v₁ : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v)
  (h₁ : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b₁ v₁) : b = b₁ ∧ v = v₁
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `h₁ : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b₁ v₁`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.eq_of_eq`

Axes with the same frequency stay equally long.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.eq_of_eq {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) {i j : Fin d} (hij : ω i = ω j) (t : ℝ) :
  b t i = b t j
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hij : ω i = ω j`

### `PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_div_mono`

**The tight axis is the fast one**: in units of the trap frequencies the speeds `ḃᵢ/ωᵢ` are ordered
like the frequencies at every time, before and after the lengths have crossed.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.IsScaling.speed_div_mono {d : ℕ} {ω : Fin d → ℝ} {b v : ℝ → Fin d → ℝ}
  (h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v) (hω : ∀ (i : Fin d), 0 < ω i) {i j : Fin d}
  (hij : ω j ≤ ω i) {t : ℝ} (ht : 0 ≤ t) : v t j / ω j ≤ v t i / ω i
```

Hypotheses:

- `h : PhyslibColdAtoms.TimeOfFlight.IsScaling ω b v`
- `hω : ∀ (i : Fin d), 0 < ω i`
- `hij : ω j ≤ ω i`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.TimeOfFlight.isScaling_tube`

**An infinitely long tube**, with no confinement along the third axis, expands across as
`√(1 + ω²t²)` and not at all along.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.isScaling_tube (w : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.IsScaling ![w, w, 0]
    (fun t => ![√(1 + w ^ 2 * t ^ 2), √(1 + w ^ 2 * t ^ 2), 1]) fun t =>
    ![w ^ 2 * t / √(1 + w ^ 2 * t ^ 2), w ^ 2 * t / √(1 + w ^ 2 * t ^ 2), 0]
```
