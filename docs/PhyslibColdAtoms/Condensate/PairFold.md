# A pair of zeros at contact

Module `PhyslibColdAtoms.Condensate.PairFold`, source [`PhyslibColdAtoms/Condensate/PairFold.lean`](../../../PhyslibColdAtoms/Condensate/PairFold.lean).

## Overview

In the complex field with components `(x² - a(t), y)`, the sign of the level
`a(t)` determines the complete zero set. When positive, it gives two simple
zeros of opposite orientation separated by twice its square root. The two
meet at the origin when the level reaches zero. The determinant of the spatial
derivative vanishes there. A negative level leaves no zeros.

Taking `a(t) = k t` with `k > 0` gives a model of pair creation. Reversing
time gives disappearance. These are explicit fields. The calculation does
not classify arbitrary contacts or assert that a condensate follows this law.

## Key results

* `creation`, `time_reverse` and `disappearance` give exact counts.
* `opposite`, `separation` and `contact` give the spatial derivatives
  and geometry of the pair. `branch_velocity` differentiates its right branch.
* `close_miss` and `hidden_contacts` show why even complete field values at
  two times cannot in general establish the fate of the zeros in between.

### `PhyslibColdAtoms.PairFold.field`

A prescribed level as a function of time controls the contact.

```lean
def PhyslibColdAtoms.PairFold.field (a : ℝ → ℝ) (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def field (a : ℝ → ℝ) (z : ℝ × Plane) : Plane := (z.2.1 ^ 2 - a z.1, z.2.2)
```

### `PhyslibColdAtoms.PairFold.zeros`

All spatial zeros at the specified time.

```lean
def PhyslibColdAtoms.PairFold.zeros (a : ℝ → ℝ) (t : ℝ) : Set PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def zeros (a : ℝ → ℝ) (t : ℝ) : Set Plane := {p | field a (t, p) = 0}
```

### `PhyslibColdAtoms.PairFold.orientationDet`

The signed determinant of the derivative in the two spatial coordinates.

```lean
def PhyslibColdAtoms.PairFold.orientationDet (a : ℝ → ℝ) (t : ℝ)
  (p : PhyslibColdAtoms.ZeroMotion.Plane) : ℝ
```

Definition:

```lean
def orientationDet (a : ℝ → ℝ) (t : ℝ) (p : Plane) : ℝ :=
  jacobian (fderiv ℝ (fun q => field a (t, q)) p)
```

### `PhyslibColdAtoms.PairFold.no_zeros`

Below contact the zero set is empty.

```lean
theorem PhyslibColdAtoms.PairFold.no_zeros {a : ℝ → ℝ} {t : ℝ} (h : a t < 0) :
  PhyslibColdAtoms.PairFold.zeros a t = ∅
```

Hypotheses:

- `h : a t < 0`

### `PhyslibColdAtoms.PairFold.single_zero`

At contact the origin is the only zero.

```lean
theorem PhyslibColdAtoms.PairFold.single_zero {a : ℝ → ℝ} {t : ℝ} (h : a t = 0) :
  PhyslibColdAtoms.PairFold.zeros a t = {0}
```

Hypotheses:

- `h : a t = 0`

### `PhyslibColdAtoms.PairFold.two_zeros`

The two zeros at positive level lie on the horizontal axis.

```lean
theorem PhyslibColdAtoms.PairFold.two_zeros {a : ℝ → ℝ} {t : ℝ} (h : 0 < a t) :
  PhyslibColdAtoms.PairFold.zeros a t = {(√(a t), 0), (-√(a t), 0)}
```

Hypotheses:

- `h : 0 < a t`

### `PhyslibColdAtoms.PairFold.count`

The count includes the degenerate zero just once.

```lean
theorem PhyslibColdAtoms.PairFold.count (a : ℝ → ℝ) (t : ℝ) :
  (PhyslibColdAtoms.PairFold.zeros a t).ncard = if a t < 0 then 0 else if a t = 0 then 1 else 2
```

### `PhyslibColdAtoms.PairFold.creation`

At a positive rate the linear level has no zeros before time zero, a
single zero at that time and two afterwards.

```lean
theorem PhyslibColdAtoms.PairFold.creation {k : ℝ} (hk : 0 < k) (t : ℝ) :
  (PhyslibColdAtoms.PairFold.zeros (fun u => k * u) t).ncard =
    if t < 0 then 0 else if t = 0 then 1 else 2
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.PairFold.time_reverse`

Reversing time reverses the sign of the rate everywhere in the field.

```lean
theorem PhyslibColdAtoms.PairFold.time_reverse (k t : ℝ) (p : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.PairFold.field (fun u => -k * u) (t, p) =
    PhyslibColdAtoms.PairFold.field (fun u => k * u) (-t, p)
```

### `PhyslibColdAtoms.PairFold.disappearance`

A pair disappears when the linear level decreases through zero.

```lean
theorem PhyslibColdAtoms.PairFold.disappearance {k : ℝ} (hk : 0 < k) (t : ℝ) :
  (PhyslibColdAtoms.PairFold.zeros (fun u => -k * u) t).ncard =
    if 0 < t then 0 else if t = 0 then 1 else 2
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.PairFold.determinant`

The spatial derivative of the actual field has determinant twice the
horizontal coordinate, even for a level with no time derivative.

```lean
theorem PhyslibColdAtoms.PairFold.determinant (a : ℝ → ℝ) (t : ℝ) (p : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.PairFold.orientationDet a t p = 2 * p.1
```

### `PhyslibColdAtoms.PairFold.opposite`

Both zeros are simple at a positive level. Their orientations are opposite.

```lean
theorem PhyslibColdAtoms.PairFold.opposite {a : ℝ → ℝ} {t : ℝ} (h : 0 < a t) :
  0 < PhyslibColdAtoms.PairFold.orientationDet a t (√(a t), 0) ∧
    PhyslibColdAtoms.PairFold.orientationDet a t (-√(a t), 0) < 0
```

Hypotheses:

- `h : 0 < a t`

### `PhyslibColdAtoms.PairFold.contact`

The sole zero at contact fails the invertibility test for a simple zero.

```lean
theorem PhyslibColdAtoms.PairFold.contact {a : ℝ → ℝ} {t : ℝ} (h : a t = 0) :
  PhyslibColdAtoms.PairFold.zeros a t = {0} ∧ PhyslibColdAtoms.PairFold.orientationDet a t 0 = 0
```

Hypotheses:

- `h : a t = 0`

### `PhyslibColdAtoms.PairFold.separation`

Euclidean separation along the horizontal axis for a linearly growing level.

```lean
theorem PhyslibColdAtoms.PairFold.separation {t k : ℝ} (hk : 0 < k) (ht : 0 < t) :
  ∃ p q,
    PhyslibColdAtoms.PairFold.zeros (fun u => k * u) t = {p, q} ∧
      √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 2 * √(k * t)
```

Hypotheses:

- `hk : 0 < k`
- `ht : 0 < t`

### `PhyslibColdAtoms.PairFold.branch_velocity`

Instantaneous velocity of the positive branch away from contact.

```lean
theorem PhyslibColdAtoms.PairFold.branch_velocity {t k : ℝ} (hk : 0 < k) (ht : 0 < t) :
  HasDerivAt (fun u => (√(k * u), 0)) (k / (2 * √(k * t)), 0) t
```

Hypotheses:

- `hk : 0 < k`
- `ht : 0 < t`

### `PhyslibColdAtoms.PairFold.missLevel`

At observation times `-1` and `1` the zeros of this field are at
`x = ±1`. This level keeps the pair separate by at least `2√δ`.

```lean
def PhyslibColdAtoms.PairFold.missLevel («δ» t : ℝ) : ℝ
```

Definition:

```lean
def missLevel (δ t : ℝ) := δ + (1 - δ) * t^2
```

### `PhyslibColdAtoms.PairFold.hiddenLevel`

These two contacts enclose an interval with no zeros.

```lean
def PhyslibColdAtoms.PairFold.hiddenLevel (t : ℝ) : ℝ
```

Definition:

```lean
def hiddenLevel (t : ℝ) := 2 * t^2 - 1
```

### `PhyslibColdAtoms.PairFold.close_miss`

The closest approach of this pair occurs at time zero. The two
orientations remain distinct however small the positive parameter.

```lean
theorem PhyslibColdAtoms.PairFold.close_miss {«δ» : ℝ} (hδ : 0 < «δ») (h1 : «δ» < 1) :
  (∀ (t : ℝ),
      «δ» ≤ PhyslibColdAtoms.PairFold.missLevel «δ» t ∧
        (PhyslibColdAtoms.PairFold.zeros (PhyslibColdAtoms.PairFold.missLevel «δ») t).ncard = 2) ∧
    PhyslibColdAtoms.PairFold.zeros (PhyslibColdAtoms.PairFold.missLevel «δ») 0 =
      {(√«δ», 0), (-√«δ», 0)}
```

Hypotheses:

- `hδ : 0 < «δ»`
- `h1 : «δ» < 1`

### `PhyslibColdAtoms.PairFold.hidden_contacts`

The entire fields coincide at both observation times. One pair stays
apart for `0 < δ < 1` by `close_miss`. The other meets twice in the gap
and is absent in the middle.

```lean
theorem PhyslibColdAtoms.PairFold.hidden_contacts («δ» : ℝ) :
  (∀ (p : PhyslibColdAtoms.ZeroMotion.Plane),
      PhyslibColdAtoms.PairFold.field PhyslibColdAtoms.PairFold.hiddenLevel (-1, p) =
        PhyslibColdAtoms.PairFold.field (PhyslibColdAtoms.PairFold.missLevel «δ») (-1, p)) ∧
    (∀ (p : PhyslibColdAtoms.ZeroMotion.Plane),
        PhyslibColdAtoms.PairFold.field PhyslibColdAtoms.PairFold.hiddenLevel (1, p) =
          PhyslibColdAtoms.PairFold.field (PhyslibColdAtoms.PairFold.missLevel «δ») (1, p)) ∧
      PhyslibColdAtoms.PairFold.zeros PhyslibColdAtoms.PairFold.hiddenLevel 0 = ∅ ∧
        ∃ u,
          0 < u ∧
            u < 1 ∧
              PhyslibColdAtoms.PairFold.zeros PhyslibColdAtoms.PairFold.hiddenLevel (-u) = {0} ∧
                PhyslibColdAtoms.PairFold.zeros PhyslibColdAtoms.PairFold.hiddenLevel u = {0} ∧
                  (∀ (t : ℝ),
                      |t| < u →
                        PhyslibColdAtoms.PairFold.zeros PhyslibColdAtoms.PairFold.hiddenLevel t =
                          ∅) ∧
                    ∀ (t : ℝ),
                      u < |t| →
                        (PhyslibColdAtoms.PairFold.zeros PhyslibColdAtoms.PairFold.hiddenLevel
                              t).ncard =
                          2
```
