# Counting zeros in a covered region

Module `PhyslibColdAtoms.Condensate.ZeroCoverage`, source [`PhyslibColdAtoms/Condensate/ZeroCoverage.lean`](../../../PhyslibColdAtoms/Condensate/ZeroCoverage.lean).

## Overview

A trajectory gives a zero in a moving square. Its uniqueness region can
be larger, for example a whole convex cell with the same derivative bound.
Cover the region of interest by such patches and boxes on which a signed
component cannot vanish. Each zero is then on a certified path. With a
partial cover, any missed zero lies in the unresolved part.

Patches may overlap and several paths may describe the same zero. On a
connected time interval, if each representative lies strictly inside a
moving square of uniqueness with continuous centre, agreement with another
continuous path at one time persists. One can then count distinct paths
once at a reference time. The count requires the listed zeros to stay in
the region throughout the interval.

## Key results

* `exclude_interpolated` gives a strict exclusion test for corner data.
* `Trajectory.cell_unique` extends uniqueness to a common convex cell.
* `continuous_zero` handles compact patches of arbitrary shape in space and time.
* `segment_agreement` and `swept_distinct` compare paths from endpoint data.
* `regional_zeros` and `partial_count` describe what a partial cover proves.
* `full_count` counts distinct paths under a complete cover.
* `count_classes` removes duplicates at all times. `count_representatives`
  checks duplicate positions at just one reference time.

### `PhyslibColdAtoms.ZeroMotion.exclude_component`

A signed component with a strictly positive lower bound excludes zeros.
A negative upper bound is treated by negating the component.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exclude_component {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {S : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane} {g : PhyslibColdAtoms.ZeroMotion.Plane → ℝ}
  {m η : ℝ} (vanishes : g 0 = 0) (strict : η < m) (lower : ∀ t ∈ I, ∀ x ∈ S t, m - η ≤ g (F t x))
  (t : ℝ) : t ∈ I → ∀ x ∈ S t, F t x ≠ 0
```

Hypotheses:

- `vanishes : g 0 = 0`
- `strict : η < m`
- `lower : ∀ t ∈ I, ∀ x ∈ S t, m - η ≤ g (F t x)`
- `t ∈ I`
- `x ∈ S t`

### `PhyslibColdAtoms.ZeroMotion.exclude_interpolated`

Convex interpolation of a signed component, for instance at the eight
corners of a space-time box. The absolute error must cover both measurement
noise and the difference between the true field and the interpolant.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exclude_interpolated.{u_1} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {S : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane} {g : PhyslibColdAtoms.ZeroMotion.Plane → ℝ}
  {m η : ℝ} {α : Type u_1} [Fintype α] {reading : α → ℝ}
  {weight : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → α → ℝ} (vanishes : g 0 = 0) (strict : η < m)
  (margin : ∀ (i : α), m ≤ reading i) (positive : ∀ t ∈ I, ∀ x ∈ S t, ∀ (i : α), 0 ≤ weight t x i)
  (unit : ∀ t ∈ I, ∀ x ∈ S t, ∑ i, weight t x i = 1)
  (error : ∀ t ∈ I, ∀ x ∈ S t, |g (F t x) - ∑ i, weight t x i * reading i| ≤ η) (t : ℝ) :
  t ∈ I → ∀ x ∈ S t, F t x ≠ 0
```

Hypotheses:

- `vanishes : g 0 = 0`
- `strict : η < m`
- `margin : ∀ (i : α), m ≤ reading i`
- `positive : ∀ t ∈ I, ∀ x ∈ S t, ∀ (i : α), 0 ≤ weight t x i`
- `unit : ∀ t ∈ I, ∀ x ∈ S t, ∑ i, weight t x i = 1`
- `error : ∀ t ∈ I, ∀ x ∈ S t, |g (F t x) - ∑ i, weight t x i * reading i| ≤ η`
- `t ∈ I`
- `x ∈ S t`

### `PhyslibColdAtoms.ZeroMotion.exclusion_boundary`

At equality a reading of `m` with an error of `m` is compatible
with the zero field, even for an exact convex average of the readings.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exclusion_boundary {m : ℝ} (hm : 0 ≤ m) :
  have reading := fun x => m;
  |0 - ∑ i, 1 / 8 * reading i| ≤ m
```

Hypotheses:

- `hm : 0 ≤ m`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.cell_unique`

A uniform spatial derivative bound gives uniqueness throughout a
convex cell containing the path, even outside the moving square.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.cell_unique {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {S : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane} {c z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z) (hq : q < 1)
  (conv : ∀ t ∈ I, Convex ℝ (S t)) (inside : ∀ t ∈ I, z t ∈ S t)
  (diff : ∀ t ∈ I, ∀ x ∈ S t, DifferentiableAt ℝ (F t) x)
  (defect :
    ∀ t ∈ I,
      ∀ x ∈ S t,
        ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F t) x‖ ≤ q)
  (t : ℝ) : t ∈ I → ∀ x ∈ S t, F t x = 0 → x = z t
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z`
- `hq : q < 1`
- `conv : ∀ t ∈ I, Convex ℝ (S t)`
- `inside : ∀ t ∈ I, z t ∈ S t`
- `diff : ∀ t ∈ I, ∀ x ∈ S t, DifferentiableAt ℝ (F t) x`
- `defect : ∀ t ∈ I, ∀ x ∈ S t, ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F t) x‖ ≤ q`
- `t ∈ I`
- `x ∈ S t`
- `F t x = 0`

### `PhyslibColdAtoms.ZeroMotion.continuous_zero`

If the patch in space and time is compact, uniqueness and joint
continuity suffice to make the selected zero continuous. The patch need
not be a product of a time interval with a fixed spatial set.

```lean
theorem PhyslibColdAtoms.ZeroMotion.continuous_zero {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {S : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane} {z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  (compact : IsCompact {p | p.1 ∈ I ∧ p.2 ∈ S p.1})
  (cont : ContinuousOn (fun p => F p.1 p.2) {p | p.1 ∈ I ∧ p.2 ∈ S p.1})
  (valid : ∀ t ∈ I, z t ∈ S t ∧ F t (z t) = 0) (unique : ∀ t ∈ I, ∀ x ∈ S t, F t x = 0 → x = z t) :
  ContinuousOn z I
```

Hypotheses:

- `compact : IsCompact {p | p.1 ∈ I ∧ p.2 ∈ S p.1}`
- `cont : ContinuousOn (fun p => F p.1 p.2) {p | p.1 ∈ I ∧ p.2 ∈ S p.1}`
- `valid : ∀ t ∈ I, z t ∈ S t ∧ F t (z t) = 0`
- `unique : ∀ t ∈ I, ∀ x ∈ S t, F t x = 0 → x = z t`

### `PhyslibColdAtoms.ZeroMotion.segmentCentre`

Straight interpolation in the same spatial chart over a unit interval.

```lean
def PhyslibColdAtoms.ZeroMotion.segmentCentre (x y : PhyslibColdAtoms.ZeroMotion.Plane) (t : ℝ) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def segmentCentre (x y : Plane) (t : ℝ) : Plane :=
  ((1-t)*x.1 + t*y.1, (1-t)*x.2 + t*y.2)
```

### `PhyslibColdAtoms.ZeroMotion.segment_contained`

It is enough to check containment of the two end squares. A
straight moving centre stays in the fixed square shrunk by the radius.

```lean
theorem PhyslibColdAtoms.ZeroMotion.segment_contained {x y u : PhyslibColdAtoms.ZeroMotion.Plane} {r h : ℝ}
  (first : dist x u + r ≤ h) (last : dist y u + r ≤ h) (t : ℝ) :
  t ∈ Set.Icc 0 1 →
    Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r ⊆ Metric.closedBall u h
```

Hypotheses:

- `first : dist x u + r ≤ h`
- `last : dist y u + r ≤ h`
- `t ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.ZeroMotion.segment_agreement`

A path inside a moving square belongs to the representative in the
fixed cell if the two end squares fit and the zero there is unique.

```lean
theorem PhyslibColdAtoms.ZeroMotion.segment_agreement
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x y u : PhyslibColdAtoms.ZeroMotion.Plane} {r h : ℝ}
  {z w : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} (first : dist x u + r ≤ h) (last : dist y u + r ≤ h)
  (inside :
    ∀ t ∈ Set.Icc 0 1, z t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r)
  (zero : ∀ t ∈ Set.Icc 0 1, F t (z t) = 0)
  (unique : ∀ t ∈ Set.Icc 0 1, ∀ p ∈ Metric.closedBall u h, F t p = 0 → p = w t) :
  Set.EqOn z w (Set.Icc 0 1)
```

Hypotheses:

- `first : dist x u + r ≤ h`
- `last : dist y u + r ≤ h`
- `inside : ∀ t ∈ Set.Icc 0 1, z t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r`
- `zero : ∀ t ∈ Set.Icc 0 1, F t (z t) = 0`
- `unique : ∀ t ∈ Set.Icc 0 1, ∀ p ∈ Metric.closedBall u h, F t p = 0 → p = w t`

### `PhyslibColdAtoms.ZeroMotion.swept_projection`

On either axis the whole moving square stays between the extremal
endpoint projections enlarged by its radius.

```lean
theorem PhyslibColdAtoms.ZeroMotion.swept_projection {x y p : PhyslibColdAtoms.ZeroMotion.Plane} {r t : ℝ}
  {axis : PhyslibColdAtoms.ZeroMotion.Plane → ℝ} (coord : axis = Prod.fst ∨ axis = Prod.snd)
  (ht : t ∈ Set.Icc 0 1)
  (hp : p ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r) :
  axis p ∈ Set.Icc (min (axis x) (axis y) - r) (max (axis x) (axis y) + r)
```

Hypotheses:

- `coord : axis = Prod.fst ∨ axis = Prod.snd`
- `ht : t ∈ Set.Icc 0 1`
- `hp : p ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r`

### `PhyslibColdAtoms.ZeroMotion.swept_distinct`

Strict separation of the projected swept boxes proves distinctness
throughout the interval, even when the other coordinate ranges overlap.

```lean
theorem PhyslibColdAtoms.ZeroMotion.swept_distinct {x y a b : PhyslibColdAtoms.ZeroMotion.Plane} {r ρ : ℝ}
  {z w : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {axis : PhyslibColdAtoms.ZeroMotion.Plane → ℝ}
  (coord : axis = Prod.fst ∨ axis = Prod.snd)
  (gap : max (axis x) (axis y) + r < min (axis a) (axis b) - ρ)
  (left :
    ∀ t ∈ Set.Icc 0 1, z t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r)
  (right :
    ∀ t ∈ Set.Icc 0 1, w t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre a b t) ρ)
  (t : ℝ) : t ∈ Set.Icc 0 1 → z t ≠ w t
```

Hypotheses:

- `coord : axis = Prod.fst ∨ axis = Prod.snd`
- `gap : max (axis x) (axis y) + r < min (axis a) (axis b) - ρ`
- `left : ∀ t ∈ Set.Icc 0 1, z t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre x y t) r`
- `right : ∀ t ∈ Set.Icc 0 1, w t ∈ Metric.closedBall (PhyslibColdAtoms.ZeroMotion.segmentCentre a b t) ρ`
- `t ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.ZeroMotion.regional_zeros`

A gap in the cover leaves only the zeros in that gap unresolved.
The listed paths and the gap may overlap.

```lean
theorem PhyslibColdAtoms.ZeroMotion.regional_zeros.{u_1, u_2} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {κ : Type u_2} {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {R U : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {C : ι → ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {E : κ → ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  (valid : ∀ t ∈ I, ∀ (i : ι), z i t ∈ R t ∧ F t (z i t) = 0)
  (unique : ∀ (i : ι), ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t)
  (excluded : ∀ t ∈ I, ∀ (b : κ), ∀ x ∈ E b t, F t x ≠ 0)
  (cover : ∀ t ∈ I, ∀ x ∈ R t, x ∈ U t ∨ (∃ i, x ∈ C i t) ∨ ∃ b, x ∈ E b t) (t : ℝ) :
  t ∈ I → {x | x ∈ R t ∧ F t x = 0} = (Set.range fun i => z i t) ∪ {x | x ∈ R t ∩ U t ∧ F t x = 0}
```

Hypotheses:

- `valid : ∀ t ∈ I, ∀ (i : ι), z i t ∈ R t ∧ F t (z i t) = 0`
- `unique : ∀ (i : ι), ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t`
- `excluded : ∀ t ∈ I, ∀ (b : κ), ∀ x ∈ E b t, F t x ≠ 0`
- `cover : ∀ t ∈ I, ∀ x ∈ R t, x ∈ U t ∨ (∃ i, x ∈ C i t) ∨ ∃ b, x ∈ E b t`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.partial_count`

Separate the number of distinct tracked zeros from the unknown
remainder. Where the gap touches a tracked zero, count it only once.
Extended cardinalities also allow infinitely many unresolved zeros.

```lean
theorem PhyslibColdAtoms.ZeroMotion.partial_count.{u_1} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {R U : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  (partialCover :
    ∀ t ∈ I,
      {x | x ∈ R t ∧ F t x = 0} = (Set.range fun i => z i t) ∪ {x | x ∈ R t ∩ U t ∧ F t x = 0})
  (t : ℝ) :
  t ∈ I →
    {x | x ∈ R t ∧ F t x = 0}.encard =
      (Set.range fun i => z i t).encard +
        ({x | x ∈ R t ∩ U t ∧ F t x = 0} \ Set.range fun i => z i t).encard
```

Hypotheses:

- `partialCover : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = (Set.range fun i => z i t) ∪ {x | x ∈ R t ∩ U t ∧ F t x = 0}`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.full_coverage`

With no unresolved boxes the listed positions give exactly the set
of zeros. Several indices can still denote one position.

```lean
theorem PhyslibColdAtoms.ZeroMotion.full_coverage.{u_1, u_2} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {κ : Type u_2} {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {R : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {C : ι → ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {E : κ → ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  (valid : ∀ t ∈ I, ∀ (i : ι), z i t ∈ R t ∧ F t (z i t) = 0)
  (unique : ∀ (i : ι), ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t)
  (excluded : ∀ t ∈ I, ∀ (b : κ), ∀ x ∈ E b t, F t x ≠ 0)
  (cover : ∀ t ∈ I, ∀ x ∈ R t, (∃ i, x ∈ C i t) ∨ ∃ b, x ∈ E b t) (t : ℝ) :
  t ∈ I → {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t
```

Hypotheses:

- `valid : ∀ t ∈ I, ∀ (i : ι), z i t ∈ R t ∧ F t (z i t) = 0`
- `unique : ∀ (i : ι), ∀ t ∈ I, ∀ x ∈ C i t, F t x = 0 → x = z i t`
- `excluded : ∀ t ∈ I, ∀ (b : κ), ∀ x ∈ E b t, F t x ≠ 0`
- `cover : ∀ t ∈ I, ∀ x ∈ R t, (∃ i, x ∈ C i t) ∨ ∃ b, x ∈ E b t`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.full_count`

The count for a finite list of paths with distinct positions. Their
uniqueness patches need not be disjoint.

```lean
theorem PhyslibColdAtoms.ZeroMotion.full_count.{u_1} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {R : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  [Finite ι] (full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t)
  (distinct : ∀ t ∈ I, Function.Injective fun i => z i t) (t : ℝ) :
  t ∈ I → {x | x ∈ R t ∧ F t x = 0}.Finite ∧ {x | x ∈ R t ∧ F t x = 0}.ncard = Nat.card ι
```

Hypotheses:

- `[Finite ι]`
- `full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t`
- `distinct : ∀ t ∈ I, Function.Injective fun i => z i t`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.count_classes`

Count representative paths after identifying aliases throughout the
time set. For straight moving squares, containment and separation can be
checked using `segment_agreement` and `swept_distinct`.

```lean
theorem PhyslibColdAtoms.ZeroMotion.count_classes.{u_1, u_3} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {R : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {σ : Type u_3} [Finite σ] (full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t)
  (rep : σ → ι) (hits : ∀ (i : ι), ∃ j, Set.EqOn (z i) (z (rep j)) I)
  (distinct : ∀ t ∈ I, Function.Injective fun j => z (rep j) t) (t : ℝ) :
  t ∈ I → {x | x ∈ R t ∧ F t x = 0}.Finite ∧ {x | x ∈ R t ∧ F t x = 0}.ncard = Nat.card σ
```

Hypotheses:

- `[Finite σ]`
- `full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t`
- `hits : ∀ (i : ι), ∃ j, Set.EqOn (z i) (z (rep j)) I`
- `distinct : ∀ t ∈ I, Function.Injective fun j => z (rep j) t`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.agree_on_interval`

A continuous zero path agreeing at one time with a representative
strictly inside its moving square agrees everywhere on the connected
time set. Its first contact with the boundary would contradict uniqueness.

```lean
theorem PhyslibColdAtoms.ZeroMotion.agree_on_interval {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {p w c : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {r s : ℝ} (connected : IsPreconnected I)
  (hc : ContinuousOn c I) (strict : ∀ t ∈ I, dist (p t) (c t) < r)
  (unique : ∀ t ∈ I, ∀ x ∈ Metric.closedBall (c t) r, F t x = 0 → x = p t) (hw : ContinuousOn w I)
  (zero : ∀ t ∈ I, F t (w t) = 0) (hs : s ∈ I) (meet : w s = p s) : Set.EqOn w p I
```

Hypotheses:

- `connected : IsPreconnected I`
- `hc : ContinuousOn c I`
- `strict : ∀ t ∈ I, dist (p t) (c t) < r`
- `unique : ∀ t ∈ I, ∀ x ∈ Metric.closedBall (c t) r, F t x = 0 → x = p t`
- `hw : ContinuousOn w I`
- `zero : ∀ t ∈ I, F t (w t) = 0`
- `hs : s ∈ I`
- `meet : w s = p s`

### `PhyslibColdAtoms.ZeroMotion.count_representatives`

It suffices to choose one representative of each distinct position at
a single time. Each representative must have room inside its continuous
moving square of uniqueness. Duplicate paths need only be continuous zeros.

```lean
theorem PhyslibColdAtoms.ZeroMotion.count_representatives.{u_1, u_3} {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {ι : Type u_1}
  {z : ι → ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {R : ℝ → Set PhyslibColdAtoms.ZeroMotion.Plane}
  {σ : Type u_3} [Finite σ] {s : ℝ}
  (full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t)
  (connected : IsPreconnected I) (move : ∀ (i : ι), ContinuousOn (z i) I) (rep : σ → ι) (hs : s ∈ I)
  (hits : ∀ (i : ι), ∃ j, z i s = z (rep j) s) (distinct : Function.Injective fun j => z (rep j) s)
  {c : σ → ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {r : σ → ℝ} (hc : ∀ (j : σ), ContinuousOn (c j) I)
  (strict : ∀ (j : σ), ∀ t ∈ I, dist (z (rep j) t) (c j t) < r j)
  (unique : ∀ (j : σ), ∀ t ∈ I, ∀ x ∈ Metric.closedBall (c j t) (r j), F t x = 0 → x = z (rep j) t)
  (t : ℝ) : t ∈ I → {x | x ∈ R t ∧ F t x = 0}.Finite ∧ {x | x ∈ R t ∧ F t x = 0}.ncard = Nat.card σ
```

Hypotheses:

- `[Finite σ]`
- `full : ∀ t ∈ I, {x | x ∈ R t ∧ F t x = 0} = Set.range fun i => z i t`
- `connected : IsPreconnected I`
- `move : ∀ (i : ι), ContinuousOn (z i) I`
- `hs : s ∈ I`
- `hits : ∀ (i : ι), ∃ j, z i s = z (rep j) s`
- `distinct : Function.Injective fun j => z (rep j) s`
- `hc : ∀ (j : σ), ContinuousOn (c j) I`
- `strict : ∀ (j : σ), ∀ t ∈ I, dist (z (rep j) t) (c j t) < r j`
- `unique : ∀ (j : σ), ∀ t ∈ I, ∀ x ∈ Metric.closedBall (c j t) (r j), F t x = 0 → x = z (rep j) t`
- `t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.duplicate_patches`

Two vertical paths in the field (x² − 1, y − t). Give each path
two overlapping patches. The middle strip is excluded by the negative
first component, and the four patches count as just two zeros.

```lean
theorem PhyslibColdAtoms.ZeroMotion.duplicate_patches :
  have G := fun t x => (x.1 ^ 2 - 1, x.2 - t);
  ∀ (t : ℝ), {x | G t x = 0}.ncard = 2
```
