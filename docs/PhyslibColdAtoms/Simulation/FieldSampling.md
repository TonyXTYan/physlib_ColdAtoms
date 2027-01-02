# Interpolating two measured field components

Module `PhyslibColdAtoms.Simulation.FieldSampling`, source [`PhyslibColdAtoms/Simulation/FieldSampling.lean`](../../../PhyslibColdAtoms/Simulation/FieldSampling.lean).

## Overview

Interpolate the real and imaginary parts of a field from the eight corners
of a space-time box. The coordinates and the second derivative bounds are
in physical units. Bounds for the pure second derivatives suffice because
the interpolation is carried out along one coordinate at a time. No
independence of the measurement errors is needed.

## Key results

* `Span.error` gives the error along one coordinate. The coefficient
  of the second derivative bound is one eighth of the squared width.
* `Box.error` adds the three allowances and counts the noise just once.
* `Grid.error` uses the same bound for any point covered by the measurements.

### `PhyslibColdAtoms.Simulation.FieldSampling.Span`

One interpolation interval and the requested fraction along it.
Zero width is allowed, for example at a measured time.

```lean
structure PhyslibColdAtoms.Simulation.FieldSampling.Span : Type
```

Definition:

```lean
structure Span where
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  weight : ℝ
  inside : weight ∈ Icc (0:ℝ) 1
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.point`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Span.point
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span) : ℝ
```

Definition:

```lean
def point (a : Span) : ℝ := (1-a.weight) * a.left + a.weight * a.right
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.edge`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Span.edge
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span) (i : Bool) : ℝ
```

Definition:

```lean
def edge (a : Span) (i : Bool) : ℝ := if i then a.right else a.left
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.blend`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Span.blend
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span)
  (u : Bool → PhyslibColdAtoms.ZeroMotion.Plane) : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def blend (a : Span) (u : Bool → Plane) : Plane :=
  (1-a.weight) • u false + a.weight • u true
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.Smooth`

An ordinary second derivative bound along a line, including its endpoints.

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Span.Smooth
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span) (f : ℝ → ℝ) (M : ℝ) : Prop
```

Definition:

```lean
def Smooth (a : Span) (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ Icc a.left a.right, ContDiffAt ℝ 2 f x ∧ |iteratedDeriv 2 f x| ≤ M
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.Regular`

Both coordinates must satisfy the line bound.

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Span.Regular
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span) (f : ℝ → PhyslibColdAtoms.ZeroMotion.Plane)
  (M : ℝ) : Prop
```

Definition:

```lean
def Regular (a : Span) (f : ℝ → Plane) (M : ℝ) : Prop :=
  a.Smooth (fun x => (f x).1) M ∧ a.Smooth (fun x => (f x).2) M
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.point_mem`

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.Span.point_mem
  (a : PhyslibColdAtoms.Simulation.FieldSampling.Span) : a.point ∈ Set.Icc a.left a.right
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Span.error`

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.Span.error
  {a : PhyslibColdAtoms.Simulation.FieldSampling.Span} {M η : ℝ}
  {g : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {u : Bool → PhyslibColdAtoms.ZeroMotion.Plane}
  (h : a.Regular g M) (read : ∀ (i : Bool), dist (u i) (g (a.edge i)) ≤ η) :
  dist (a.blend u) (g a.point) ≤ η + M * (a.right - a.left) ^ 2 / 8
```

Hypotheses:

- `h : a.Regular g M`
- `read : ∀ (i : Bool), dist (u i) (g (a.edge i)) ≤ η`

### `PhyslibColdAtoms.Simulation.FieldSampling.Limits`

Maximum spacings, pure second derivative bounds and per-reading
error in maximum norm. All three widths can be zero.

```lean
structure PhyslibColdAtoms.Simulation.FieldSampling.Limits : Type
```

Definition:

```lean
structure Limits where
  hx : ℝ
  hy : ℝ
  ht : ℝ
  mx : ℝ
  my : ℝ
  mt : ℝ
  noise : ℝ
  mx_nonneg : 0 ≤ mx
  my_nonneg : 0 ≤ my
  mt_nonneg : 0 ≤ mt
  noise_nonneg : 0 ≤ noise
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Limits.allowance`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Limits.allowance
  (l : PhyslibColdAtoms.Simulation.FieldSampling.Limits) : ℝ
```

Definition:

```lean
def Limits.allowance (l : Limits) : ℝ :=
  l.noise + l.mx*l.hx^2/8 + l.my*l.hy^2/8 + l.mt*l.ht^2/8
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Limits.allowance_nonneg`

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.Limits.allowance_nonneg
  (l : PhyslibColdAtoms.Simulation.FieldSampling.Limits) : 0 ≤ l.allowance
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Box`

Each coordinate has its own fractional position between the two faces.

```lean
structure PhyslibColdAtoms.Simulation.FieldSampling.Box : Type
```

Definition:

```lean
structure Box where
  x : Span
  y : Span
  t : Span
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Field`

```lean
abbrev PhyslibColdAtoms.Simulation.FieldSampling.Field : Type
```

Definition:

```lean
abbrev Field := ℝ → Plane → Plane
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Box.interpolate`

The same reading is used whenever two boxes refer to the same vertex.

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Box.interpolate
  (b : PhyslibColdAtoms.Simulation.FieldSampling.Box)
  (read : PhyslibColdAtoms.Simulation.FieldSampling.Field) : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def interpolate (b : Box) (read : Field) : Plane :=
  b.t.blend fun i => b.y.blend fun j => b.x.blend fun k =>
    read (b.t.edge i) (b.x.edge k, b.y.edge j)
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Box.Valid`

Regularity only along the seven lines used by the interpolant. The
first four lie on edges, the next two on faces, the last inside the box.

```lean
structure PhyslibColdAtoms.Simulation.FieldSampling.Box.Valid
  (b : PhyslibColdAtoms.Simulation.FieldSampling.Box)
  (l : PhyslibColdAtoms.Simulation.FieldSampling.Limits)
  (f read : PhyslibColdAtoms.Simulation.FieldSampling.Field) : Prop
```

Definition:

```lean
structure Valid (b : Box) (l : Limits) (f read : Field) : Prop where
  dx : b.x.right - b.x.left ≤ l.hx
  dy : b.y.right - b.y.left ≤ l.hy
  dt : b.t.right - b.t.left ≤ l.ht
  alongX : ∀ i j, b.x.Regular (fun x => f (b.t.edge i) (x, b.y.edge j)) l.mx
  alongY : ∀ i, b.y.Regular (fun y => f (b.t.edge i) (b.x.point, y)) l.my
  alongT : b.t.Regular (fun t => f t (b.x.point, b.y.point)) l.mt
  noise : ∀ i j k, dist (read (b.t.edge i) (b.x.edge k, b.y.edge j))
    (f (b.t.edge i) (b.x.edge k, b.y.edge j)) ≤ l.noise
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Box.error`

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.Box.error
  {b : PhyslibColdAtoms.Simulation.FieldSampling.Box}
  {l : PhyslibColdAtoms.Simulation.FieldSampling.Limits}
  {f read : PhyslibColdAtoms.Simulation.FieldSampling.Field} (h : b.Valid l f read) :
  dist (b.interpolate read) (f b.t.point (b.x.point, b.y.point)) ≤ l.allowance
```

Hypotheses:

- `h : b.Valid l f read`

### `PhyslibColdAtoms.Simulation.FieldSampling.Grid`

A source of readings and a box selection rule. The rule can vary
with the evaluation point. Validity is required only where used.

```lean
structure PhyslibColdAtoms.Simulation.FieldSampling.Grid : Type
```

Definition:

```lean
structure Grid where
  read : Field
  box : ℝ → Plane → Box
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Grid.field`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Grid.field
  (g : PhyslibColdAtoms.Simulation.FieldSampling.Grid) (t : ℝ)
  (x : PhyslibColdAtoms.ZeroMotion.Plane) : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def field (g : Grid) (t : ℝ) (x : Plane) : Plane := (g.box t x).interpolate g.read
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Grid.Covers`

```lean
def PhyslibColdAtoms.Simulation.FieldSampling.Grid.Covers
  (g : PhyslibColdAtoms.Simulation.FieldSampling.Grid)
  (l : PhyslibColdAtoms.Simulation.FieldSampling.Limits)
  (f : PhyslibColdAtoms.Simulation.FieldSampling.Field) (t : ℝ)
  (x : PhyslibColdAtoms.ZeroMotion.Plane) : Prop
```

Definition:

```lean
def Covers (g : Grid) (l : Limits) (f : Field) (t : ℝ) (x : Plane) : Prop :=
  let b := g.box t x
  b.t.point = t ∧ (b.x.point, b.y.point) = x ∧ b.Valid l f g.read
```

### `PhyslibColdAtoms.Simulation.FieldSampling.Grid.error`

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.Grid.error
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid}
  {l : PhyslibColdAtoms.Simulation.FieldSampling.Limits}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field} {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (h : g.Covers l f t x) :
  dist (g.field t x) (f t x) ≤ l.allowance
```

Hypotheses:

- `h : g.Covers l f t x`

### `PhyslibColdAtoms.Simulation.FieldSampling.sharp`

A quadratic reaches the one-eighth constant, even with two
identical component errors at both ends of a unit interval.

```lean
theorem PhyslibColdAtoms.Simulation.FieldSampling.sharp (η : ℝ) (he : 0 ≤ η) :
  have a := { left := 0, right := 1, ordered := ⋯, weight := 1 / 2, inside := ⋯ };
  have f := fun x => x ^ 2;
  a.Smooth f 2 ∧
    |(1 - a.weight) * (f a.left + η) + a.weight * (f a.right + η) - f a.point| =
      η + 2 * (a.right - a.left) ^ 2 / 8
```

Hypotheses:

- `he : 0 ≤ η`
