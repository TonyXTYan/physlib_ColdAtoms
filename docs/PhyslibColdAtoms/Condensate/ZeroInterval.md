# A simple zero throughout a time interval

Module `PhyslibColdAtoms.Condensate.ZeroInterval`, source [`PhyslibColdAtoms/Condensate/ZeroInterval.lean`](../../../PhyslibColdAtoms/Condensate/ZeroInterval.lean).

## Overview

A square moving through a two-dimensional field may contain a unique simple
zero at each time. To bound how far that zero can travel, compare the
corrected fields at a fixed spatial point and control the spatial derivative
on a common convex cell. If the corrected field changes by at most V per
unit time and the correction iteration contracts at rate q, the path travels
at most V / (1 - q) per unit time. This estimate includes the endpoints.
The cell need not map to itself under the iteration.

All conclusions are conditional on the enclosures over the full time set.
The values of a path outside that set are arbitrary. Separate enclosures
can be joined by locating a common zero in their shared time slice.

## Key results

* `interval_path` constructs a unique continuous path in the squares, with
  constant orientation and a bound on its displacement between any two times.
* `moving_path` proves continuity with only moving squares and continuity
  at fixed offsets. `sharp_speed` attains the speed bound.
* `time_variation` derives the temporal input from a bound on a partial
  derivative on an interval.
* `Trajectory.join` tests agreement at a join by containment of a tighter
  position estimate in the other square. `Trajectory.glue` joins the
  paths with their speed and orientation guarantees.

### `PhyslibColdAtoms.ZeroMotion.Trajectory`

What is certified on the time set `I`. The sign of the fixed correction
matrix fixes the orientation of the spatial derivative along the path.

```lean
structure PhyslibColdAtoms.ZeroMotion.Trajectory
  (F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (c : ℝ → PhyslibColdAtoms.ZeroMotion.Plane)
  (B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (r : ℝ)
  (I : Set ℝ) (z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane) : Prop
```

Definition:

```lean
structure Trajectory (F : ℝ → Plane → Plane) (c : ℝ → Plane) (B : Plane →L[ℝ] Plane)
    (r : ℝ) (I : Set ℝ) (z : ℝ → Plane) : Prop where
  continuous : ContinuousOn z I
  inside : ∀ t ∈ I, z t ∈ closedBall (c t) r
  zero : ∀ t ∈ I, F t (z t) = 0
  unique : ∀ t ∈ I, ∀ x ∈ closedBall (c t) r, F t x = 0 → x = z t
  orientation : ∀ t ∈ I, 0 < jacobian B * jacobian (fderiv ℝ (F t) (z t))
```

### `PhyslibColdAtoms.ZeroMotion.time_variation`

A bound for the partial time derivative after applying the fixed
correction also controls finite differences at a fixed point. One-sided
derivatives within the interval suffice at the ends.

```lean
theorem PhyslibColdAtoms.ZeroMotion.time_variation {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {V : ℝ}
  {S : Set PhyslibColdAtoms.ZeroMotion.Plane}
  {D : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  (conv : Convex ℝ I) (der : ∀ t ∈ I, ∀ x ∈ S, HasDerivWithinAt (fun s => B (F s x)) (D t x) I t)
  (bound : ∀ t ∈ I, ∀ x ∈ S, ‖D t x‖ ≤ V) (s : ℝ) :
  s ∈ I → ∀ t ∈ I, ∀ x ∈ S, ‖B (F s x - F t x)‖ ≤ V * dist s t
```

Hypotheses:

- `conv : Convex ℝ I`
- `der : ∀ t ∈ I, ∀ x ∈ S, HasDerivWithinAt (fun s => B (F s x)) (D t x) I t`
- `bound : ∀ t ∈ I, ∀ x ∈ S, ‖D t x‖ ≤ V`
- `s ∈ I`
- `t ∈ I`
- `x ∈ S`

### `PhyslibColdAtoms.ZeroMotion.zero_displacement`

On a common convex cell, compare two zeros without assuming that
either lies inside the other's moving square.

```lean
theorem PhyslibColdAtoms.ZeroMotion.zero_displacement
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {q V : ℝ}
  {S : Set PhyslibColdAtoms.ZeroMotion.Plane} {s t : ℝ} {x y : PhyslibColdAtoms.ZeroMotion.Plane}
  (conv : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) (fx : F s x = 0) (fy : F t y = 0)
  (diff : ∀ u ∈ S, DifferentiableAt ℝ (F s) u)
  (defect :
    ∀ u ∈ S,
      ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F s) u‖ ≤ q)
  (hq : q < 1) (time : ‖B (F s y - F t y)‖ ≤ V * dist s t) : dist x y ≤ V / (1 - q) * dist s t
```

Hypotheses:

- `conv : Convex ℝ S`
- `hx : x ∈ S`
- `hy : y ∈ S`
- `fx : F s x = 0`
- `fy : F t y = 0`
- `diff : ∀ u ∈ S, DifferentiableAt ℝ (F s) u`
- `defect : ∀ u ∈ S, ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F s) u‖ ≤ q`
- `hq : q < 1`
- `time : ‖B (F s y - F t y)‖ ≤ V * dist s t`

### `PhyslibColdAtoms.ZeroMotion.interval_path`

Uniform enclosures throughout the time set and bounds across a common
cell suffice for a trajectory with a speed bound. No smoothness or speed
estimate for the trial centres themselves is required.

```lean
theorem PhyslibColdAtoms.ZeroMotion.interval_path {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r q V : ℝ}
  {S : Set PhyslibColdAtoms.ZeroMotion.Plane}
  (encl : ∀ t ∈ I, PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q) (conv : Convex ℝ S)
  (cover : ∀ t ∈ I, Metric.closedBall (c t) r ⊆ S)
  (diff : ∀ t ∈ I, ∀ x ∈ S, DifferentiableAt ℝ (F t) x)
  (defect :
    ∀ t ∈ I,
      ∀ x ∈ S,
        ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F t) x‖ ≤ q)
  (hv : 0 ≤ V) (time : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ S, ‖B (F s x - F t x)‖ ≤ V * dist s t) :
  ∃ z,
    PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z ∧
      ∀ s ∈ I, ∀ t ∈ I, dist (z s) (z t) ≤ V / (1 - q) * dist s t
```

Hypotheses:

- `encl : ∀ t ∈ I, PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q`
- `conv : Convex ℝ S`
- `cover : ∀ t ∈ I, Metric.closedBall (c t) r ⊆ S`
- `diff : ∀ t ∈ I, ∀ x ∈ S, DifferentiableAt ℝ (F t) x`
- `defect : ∀ t ∈ I, ∀ x ∈ S, ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - B ∘SL fderiv ℝ (F t) x‖ ≤ q`
- `hv : 0 ≤ V`
- `time : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ S, ‖B (F s x - F t x)‖ ≤ V * dist s t`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.eqOn`

The path is unique on its time set, even among arbitrary choices
of one zero in each square.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.eqOn {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z)
  {w : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} (hw : ∀ t ∈ I, w t ∈ Metric.closedBall (c t) r)
  (zero : ∀ t ∈ I, F t (w t) = 0) : Set.EqOn w z I
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z`
- `hw : ∀ t ∈ I, w t ∈ Metric.closedBall (c t) r`
- `zero : ∀ t ∈ I, F t (w t) = 0`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.join`

A tighter residual estimate in the first square can fit inside the
second even when the first square itself does not.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.join {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z) {J : Set ℝ}
  {w d : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {C : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {ρ t : ℝ}
  (b : PhyslibColdAtoms.ZeroMotion.Trajectory F d C ρ J w) (ht : t ∈ I) (ht' : t ∈ J)
  (e : PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q)
  (fits : dist (c t) (d t) + ‖B (F t (c t))‖ / (1 - q) ≤ ρ) : z t = w t
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z`
- `b : PhyslibColdAtoms.ZeroMotion.Trajectory F d C ρ J w`
- `ht : t ∈ I`
- `ht' : t ∈ J`
- `e : PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q`
- `fits : dist (c t) (d t) + ‖B (F t (c t))‖ / (1 - q) ≤ ρ`

### `PhyslibColdAtoms.ZeroMotion.moving_path`

With moving squares alone, one can still prove continuity. At each
fixed offset inside the square, only continuity in time of the field seen
from the centre is needed. The centres must also move continuously.

```lean
theorem PhyslibColdAtoms.ZeroMotion.moving_path {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (encl : ∀ t ∈ I, PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q) (hc : ContinuousOn c I)
  (seen : ∀ u ∈ Metric.closedBall 0 r, ContinuousOn (fun t => F t (c t + u)) I) :
  ∃ z, PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z
```

Hypotheses:

- `encl : ∀ t ∈ I, PhyslibColdAtoms.ZeroMotion.Enclosure (F t) B (c t) r q`
- `hc : ContinuousOn c I`
- `seen : ∀ u ∈ Metric.closedBall 0 r, ContinuousOn (fun t => F t (c t + u)) I`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.same_sign`

Two certified points on the same path have spatial determinants
of the same sign.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.same_sign {I : Set ℝ}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
  0 <
    PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (F s) (z s)) *
      PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (F t) (z t))
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r I z`
- `hs : s ∈ I`
- `ht : t ∈ I`

### `PhyslibColdAtoms.ZeroMotion.sharp_speed`

A translating affine field attains the speed bound for every allowed
rate. Its corrected time derivative has norm one.

```lean
theorem PhyslibColdAtoms.ZeroMotion.sharp_speed {q : ℝ} (hq : 0 ≤ q) (h : q < 1) :
  have B := ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane;
  have G := fun t x => (1 - q) • x - (t, 0);
  have p := fun t => (t / (1 - q), 0);
  (∀ (t : ℝ), PhyslibColdAtoms.ZeroMotion.Enclosure (G t) B (p t) 1 q) ∧
    (∀ (s t : ℝ) (x : PhyslibColdAtoms.ZeroMotion.Plane), ‖B (G s x - G t x)‖ = dist s t) ∧
      (∀ (t : ℝ), G t (p t) = 0) ∧ ∀ (s t : ℝ), dist (p s) (p t) = 1 / (1 - q) * dist s t
```

Hypotheses:

- `hq : 0 ≤ q`
- `h : q < 1`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.glue`

Join two trajectories with a common endpoint. Their enclosures and
correction matrices may differ. The orientation on the first interval
persists on the second and the larger of the speed bounds suffices.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.glue
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r V a b d W : ℝ}
  {w e : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {C : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {ρ : ℝ}
  (left : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r (Set.Icc a b) z)
  (right : PhyslibColdAtoms.ZeroMotion.Trajectory F e C ρ (Set.Icc b d) w) (ab : a ≤ b) (bd : b ≤ d)
  (meet : z b = w b) (first : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (z s) (z t) ≤ V * dist s t)
  (second : ∀ s ∈ Set.Icc b d, ∀ t ∈ Set.Icc b d, dist (w s) (w t) ≤ W * dist s t) :
  ∃ p,
    Set.EqOn p z (Set.Icc a b) ∧
      Set.EqOn p w (Set.Icc b d) ∧
        ContinuousOn p (Set.Icc a d) ∧
          (∀ t ∈ Set.Icc a d,
              F t (p t) = 0 ∧
                0 <
                  PhyslibColdAtoms.ZeroMotion.jacobian B *
                    PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (F t) (p t))) ∧
            ∀ s ∈ Set.Icc a d, ∀ t ∈ Set.Icc a d, dist (p s) (p t) ≤ max V W * dist s t
```

Hypotheses:

- `left : PhyslibColdAtoms.ZeroMotion.Trajectory F c B r (Set.Icc a b) z`
- `right : PhyslibColdAtoms.ZeroMotion.Trajectory F e C ρ (Set.Icc b d) w`
- `ab : a ≤ b`
- `bd : b ≤ d`
- `meet : z b = w b`
- `first : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (z s) (z t) ≤ V * dist s t`
- `second : ∀ s ∈ Set.Icc b d, ∀ t ∈ Set.Icc b d, dist (w s) (w t) ≤ W * dist s t`
