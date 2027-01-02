# Tracking a zero by corrections to a measured field

Module `PhyslibColdAtoms.Simulation.NoisyTracking`, source [`PhyslibColdAtoms/Simulation/NoisyTracking.lean`](../../../PhyslibColdAtoms/Simulation/NoisyTracking.lean).

## Overview

A square contains a unique simple zero when a fixed linear correction
contracts the true field iteration and there is room for the first step.
Here even that first step is measured. Reserve two error allowances at the
centre, one for certifying the true first step and one for keeping the
measured iteration inside the square. The measurement errors may be
correlated and the interpolant may be discontinuous across cell boundaries.

The bound after `k` corrections tends to the amplified field uncertainty.
The true zero has a speed bound throughout the time set. No smoothness of
the initial guesses as a function of time is required.

## Key results

* `Patch.trajectory` certifies the continuously moving zero and its sign.
* `Patch.locate_error` bounds the position returned by the measured iteration.
* `Parameters.converges` and `Parameters.attainable` describe the accuracy
  attainable by increasing the number of corrections.

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters`

Common bounds for a family of moving squares. `variation` bounds the
change of the preconditioned field per unit time at fixed position.

```lean
structure PhyslibColdAtoms.Simulation.NoisyTracking.Parameters : Type
```

Definition:

```lean
structure Parameters where
  limits : Limits
  radius : ℝ
  rate : ℝ
  gain : ℝ
  variation : ℝ
  radius_nonneg : 0 ≤ radius
  rate_nonneg : 0 ≤ rate
  strict : rate < 1
  gain_nonneg : 0 ≤ gain
  variation_nonneg : 0 ≤ variation
  room : 2 * (gain * limits.allowance) ≤ (1 - rate) * radius
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.perturbation`

Error in one application of the correction.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.perturbation
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : ℝ
```

Definition:

```lean
def perturbation : ℝ := p.gain * p.limits.allowance
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.uncertainty`

Limiting error bound for the iteration.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.uncertainty
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : ℝ
```

Definition:

```lean
def uncertainty : ℝ := p.perturbation / (1-p.rate)
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.speed`

Speed bound for the true zero.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.speed
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : ℝ
```

Definition:

```lean
def speed : ℝ := p.variation / (1-p.rate)
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.error`

The reserve in the centre test improves even the initial position
bound from `radius` to `radius - uncertainty`.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.error
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) : ℝ
```

Definition:

```lean
def error (k : ℕ) : ℝ := p.uncertainty + p.rate^k * (p.radius - 2*p.uncertainty)
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.perturbation_nonneg`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.perturbation_nonneg
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : 0 ≤ p.perturbation
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.denominator`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.denominator
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : 0 < 1 - p.rate
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.uncertainty_nonneg`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.uncertainty_nonneg
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : 0 ≤ p.uncertainty
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.speed_nonneg`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.speed_nonneg
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : 0 ≤ p.speed
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.reserve`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.reserve
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : 2 * p.uncertainty ≤ p.radius
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.lower`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.lower
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) : p.uncertainty ≤ p.error k
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.error_nonneg`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.error_nonneg
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) : 0 ≤ p.error k
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.initial`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.initial
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : p.error 0 = p.radius - p.uncertainty
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.next`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.next
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) :
  p.error (k + 1) = p.rate * p.error k + p.perturbation
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.decreasing`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.decreasing
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) : Antitone p.error
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.converges`

Convergence of the error envelope. No convergence of noisy iterates
is assumed or needed.

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.converges
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) :
  Filter.Tendsto p.error Filter.atTop (nhds p.uncertainty)
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.attainable`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Parameters.attainable
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (tol : ℝ) :
  (∃ k, p.error k < tol) ↔ p.uncertainty < tol
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch`

A candidate square for one persistent zero. Derivative and time
bounds refer to the true field. `slack` tests only the interpolated field
at the supplied centre. The convex region can be local to this zero.

```lean
structure PhyslibColdAtoms.Simulation.NoisyTracking.Patch
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters)
  (f : PhyslibColdAtoms.Simulation.FieldSampling.Field)
  (g : PhyslibColdAtoms.Simulation.FieldSampling.Grid) (I : Set ℝ) : Type
```

Definition:

```lean
structure Patch (p : Parameters) (f : Field) (g : Grid) (I : Set ℝ) where
  centre : ℝ → Plane
  B : Plane →L[ℝ] Plane
  region : Set Plane
  convex : Convex ℝ region
  cover : ∀ t ∈ I, closedBall (centre t) p.radius ⊆ region
  invertible : jacobian B ≠ 0
  norm : ‖B‖ ≤ p.gain
  diff : ∀ t ∈ I, ∀ x ∈ region, DifferentiableAt ℝ (f t) x
  defect : ∀ t ∈ I, ∀ x ∈ region,
    ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ (f t) x)‖ ≤ p.rate
  time : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ region, ‖B (f s x - f t x)‖ ≤ p.variation * dist s t
  readings : ∀ t ∈ I, ∀ x ∈ closedBall (centre t) p.radius, g.Covers p.limits f t x
  slack : ∀ t ∈ I, ‖B (g.field t (centre t))‖ + 2*p.perturbation ≤ (1-p.rate)*p.radius
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.discrepancy`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.discrepancy
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (ht : t ∈ I)
  (hx : x ∈ Metric.closedBall (a.centre t) p.radius) :
  dist (a.B (g.field t x)) (a.B (f t x)) ≤ p.perturbation
```

Hypotheses:

- `ht : t ∈ I`
- `hx : x ∈ Metric.closedBall (a.centre t) p.radius`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.residual`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.residual
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) :
  ‖a.B (f t (a.centre t))‖ + p.perturbation ≤ (1 - p.rate) * p.radius
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.enclosure`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.enclosure
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) :
  PhyslibColdAtoms.ZeroMotion.Enclosure (f t) a.B (a.centre t) p.radius p.rate
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.path`

Used to state correctness. The algorithm has no access to this path.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Patch.path
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) :
  ℝ → PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def path : ℝ → Plane := Classical.choose a.exists_path
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.trajectory`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.trajectory
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) :
  PhyslibColdAtoms.ZeroMotion.Trajectory f a.centre a.B p.radius I a.path
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.motion`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.motion
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (s : ℝ) :
  s ∈ I → ∀ t ∈ I, dist (a.path s) (a.path t) ≤ p.speed * dist s t
```

Hypotheses:

- `s ∈ I`
- `t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.sign`

The orientation of the correction matrix gives the true sign.

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.sign
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) :
  0 < PhyslibColdAtoms.ZeroMotion.jacobian a.B ↔
    0 < PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (f t) (a.path t))
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.step_error`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.step_error
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (ht : t ∈ I)
  (hx : x ∈ Metric.closedBall (a.centre t) p.radius) :
  dist (PhyslibColdAtoms.ZeroMotion.improve (g.field t) a.B x)
      (PhyslibColdAtoms.ZeroMotion.improve (f t) a.B x) ≤
    p.perturbation
```

Hypotheses:

- `ht : t ∈ I`
- `hx : x ∈ Metric.closedBall (a.centre t) p.radius`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.stays`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.stays
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) :
  Set.MapsTo (PhyslibColdAtoms.ZeroMotion.improve (g.field t) a.B)
    (Metric.closedBall (a.centre t) p.radius) (Metric.closedBall (a.centre t) p.radius)
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.locate`

Perform exactly `k` corrections, each from the same measured field.

```lean
def PhyslibColdAtoms.Simulation.NoisyTracking.Patch.locate
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (k : ℕ) (t : ℝ) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def locate (k : ℕ) (t : ℝ) : Plane :=
  (improve (g.field t) a.B)^[k] (a.centre t)
```

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.inside`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.inside
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) (k : ℕ) :
  a.locate k t ∈ Metric.closedBall (a.centre t) p.radius
```

Hypotheses:

- `ht : t ∈ I`

### `PhyslibColdAtoms.Simulation.NoisyTracking.Patch.locate_error`

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.Patch.locate_error
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ}
  (a : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {t : ℝ} (ht : t ∈ I) (k : ℕ) :
  dist (a.locate k t) (a.path t) ≤ p.error k
```

Hypotheses:

- `ht : t ∈ I`

### A moving zero with biased readings

### `PhyslibColdAtoms.Simulation.NoisyTracking.persistent_bias`

The uncertainty term can persist forever. Take a zero moving at
unit speed and translate every reading by one unit. Interpolate from
eight distinct corners at each evaluation. After the first correction
the position error is exactly one, however many further steps are taken.

```lean
theorem PhyslibColdAtoms.Simulation.NoisyTracking.persistent_bias :
  ∃ p g a,
    p.speed = 1 ∧
      p.uncertainty = 1 ∧ ∀ (t : ℝ) (k : ℕ), dist (a.locate (k + 1) t) (a.path t) = p.error (k + 1)
```
