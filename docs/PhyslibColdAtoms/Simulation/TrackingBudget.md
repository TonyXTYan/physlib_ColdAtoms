# Choosing the number of observations for a track

Module `PhyslibColdAtoms.Simulation.TrackingBudget`, source [`PhyslibColdAtoms/Simulation/TrackingBudget.lean`](../../../PhyslibColdAtoms/Simulation/TrackingBudget.lean).

## Overview

A collection of moving squares supplies one estimate per particle. Each
picture can list the estimates in a different order. If same-sign rivals
are sufficiently far apart at the start of each gap, both matching rules
recover the correct endpoint. Between these endpoints use a straight line.
The position error is at most the localisation bound plus half the speed
bound times the length of the gap, in the maximum norm.

For fixed correction count and horizon, two strict inequalities determine
the number of uniform intervals needed for this certificate. Failure of
the test alone says nothing about whether tracking actually fails.

## Key results

* `recover` gives recovery on any schedule meeting the tests at each gap.
* `chord_error` controls all intermediate times, including the endpoints.
* `count_iff` characterises the least uniform count passing both tests.
* `possible_iff` determines whether any finite counts pass the tests.

### `PhyslibColdAtoms.Simulation.TrackingBudget.picture`

A picture uses only corrected estimates and the orientation of each
correction matrix. The permutation maps identities to local indices.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.picture.{u_1, u_2}
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ} {T : Type u_1} {ι : Type u_2}
  (a : ι → PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (k : ℕ) (time : T → ↑I)
  (slot : T → Equiv.Perm ι) (t : T) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι PhyslibColdAtoms.ZeroMotion.Plane Prop
```

Definition:

```lean
def picture (t : T) : Frame ι Plane Prop where
  pos i := (a ((slot t).symm i)).locate k (time t)
  label i := 0 < jacobian (a ((slot t).symm i)).B
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.series`

Displacement and localisation follow from the field hypotheses.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.series.{u_1, u_2}
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ} {T : Type u_1} {ι : Type u_2}
  (a : ι → PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (k : ℕ) (time : T → ↑I)
  (slot : T → Equiv.Perm ι) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι PhyslibColdAtoms.ZeroMotion.Plane Prop
    p.speed (p.error k)
```

Definition:

```lean
def series : Series T ι Plane Prop p.speed (p.error k) where
  time t := time t
  frame := picture a k time slot
  truth t i := (a ((slot t).symm i)).path (time t)
  slot := slot
  speed := p.speed_nonneg
  label := by intros; simp [picture]
  error := by
    intro s i
    rw [dist_comm]
    exact (a ((slot s).symm i)).locate_error (time s).property k
  motion := by
    intro s t h i
    have b := (a i).motion _ (time s).property _ (time t).property
    rw [dist_comm (time s : ℝ), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] at b
    simpa only [Equiv.symm_apply_apply] using b
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.Spaced`

A lower bound on observed same-sign spacing at the start of a gap.
Only the identity being followed needs the test.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.Spaced.{u_1, u_2}
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ} {T : Type u_1} {ι : Type u_2}
  (a : ι → PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (k : ℕ) (time : T → ↑I)
  (slot : T → Equiv.Perm ι) (i : ι) (ρ : ℝ) (s : T) : Prop
```

Definition:

```lean
def Spaced (i : ι) (ρ : ℝ) (s : T) : Prop :=
  let obs := picture a k time slot s
  ∀ j, j ≠ slot s i → obs.label j = obs.label (slot s i) →
    ρ ≤ dist (obs.pos (slot s i)) (obs.pos j)
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.recover`

Both reciprocal nearest neighbours and the unique candidate rule
recover the same endpoint, even for schedules chosen from past readings.

```lean
theorem PhyslibColdAtoms.Simulation.TrackingBudget.recover.{u_1, u_2}
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ} {T : Type u_1} {ι : Type u_2}
  (a : ι → PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) (k : ℕ) (time : T → ↑I)
  (slot : T → Equiv.Perm ι) {s : T} {ts : List T} (i : ι) {ρ d : ℝ}
  (margin : 2 * (p.speed * d + 2 * p.error k) < ρ)
  (schedule :
    List.IsChain
      (fun u v =>
        ↑(time u) ≤ ↑(time v) ∧
          ↑(time v) - ↑(time u) ≤ d ∧
            PhyslibColdAtoms.Simulation.TrackingBudget.Spaced a k time slot i ρ u)
      (s :: ts))
  (sole : Bool) (j : ι) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Track
      (PhyslibColdAtoms.Simulation.TrackingBudget.series a k time slot) sole s ((slot s) i) ts j ↔
    j = (slot (ts.getLastD s)) i
```

Hypotheses:

- `margin : 2 * (p.speed * d + 2 * p.error k) < ρ`
- `schedule : List.IsChain (fun u v => ↑(time u) ≤ ↑(time v) ∧ ↑(time v) - ↑(time u) ≤ d ∧ PhyslibColdAtoms.Simulation.TrackingBudget.Spaced a k time slot i ρ u) (s :: ts)`

### `PhyslibColdAtoms.Simulation.TrackingBudget.chord`

Linear interpolation between the two returned positions.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.chord (x y : PhyslibColdAtoms.ZeroMotion.Plane) (u : ℝ) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def chord (x y : Plane) (u : ℝ) := (1-u) • x + u • y
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.chord_error`

Once the two entries have been matched, no field readings are needed
inside the gap. The bound uses only a speed estimate for the true path.

```lean
theorem PhyslibColdAtoms.Simulation.TrackingBudget.chord_error
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters}
  {f : PhyslibColdAtoms.Simulation.FieldSampling.Field}
  {g : PhyslibColdAtoms.Simulation.FieldSampling.Grid} {I : Set ℝ} (k : ℕ)
  (b : PhyslibColdAtoms.Simulation.NoisyTracking.Patch p f g I) {s t u : ℝ} (hs : s ∈ I)
  (ht : t ∈ I) (order : s ≤ t) (hu : u ∈ Set.Icc 0 1) (inside : (1 - u) * s + u * t ∈ I) :
  dist (PhyslibColdAtoms.Simulation.TrackingBudget.chord (b.locate k s) (b.locate k t) u)
      (b.path ((1 - u) * s + u * t)) ≤
    p.error k + p.speed * (t - s) / 2
```

Hypotheses:

- `hs : s ∈ I`
- `ht : t ∈ I`
- `order : s ≤ t`
- `hu : u ∈ Set.Icc 0 1`
- `inside : (1 - u) * s + u * t ∈ I`

### `PhyslibColdAtoms.Simulation.TrackingBudget.Pass`

Strict spacing and position tests for `n` uniform intervals of
total duration `H`. There are `n+1` pictures including the first.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.Pass
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) (H ρ tol : ℝ) (n : ℕ) : Prop
```

Definition:

```lean
def Pass (p : Parameters) (k : ℕ) (H ρ tol : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 2*(p.speed*(H/n) + 2*p.error k) < ρ ∧ p.error k + p.speed*(H/n)/2 < tol
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.count`

Round up strictly, including when the larger ratio is an integer.

```lean
def PhyslibColdAtoms.Simulation.TrackingBudget.count
  (p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters) (k : ℕ) (H ρ tol : ℝ) : ℕ
```

Definition:

```lean
def count (p : Parameters) (k : ℕ) (H ρ tol : ℝ) : ℕ :=
  ⌊max (2*p.speed*H/(ρ-4*p.error k)) (p.speed*H/(2*(tol-p.error k)))⌋₊ + 1
```

### `PhyslibColdAtoms.Simulation.TrackingBudget.count_iff`

```lean
theorem PhyslibColdAtoms.Simulation.TrackingBudget.count_iff
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters} (k : ℕ) {H ρ tol : ℝ} {n : ℕ}
  (hH : 0 ≤ H) :
  PhyslibColdAtoms.Simulation.TrackingBudget.Pass p k H ρ tol n ↔
    4 * p.error k < ρ ∧
      p.error k < tol ∧ PhyslibColdAtoms.Simulation.TrackingBudget.count p k H ρ tol ≤ n
```

Hypotheses:

- `hH : 0 ≤ H`

### `PhyslibColdAtoms.Simulation.TrackingBudget.possible_iff`

Characterise existence of finite correction and frame counts for the
certificate. The accuracy floor can rule out every such pair.

```lean
theorem PhyslibColdAtoms.Simulation.TrackingBudget.possible_iff
  {p : PhyslibColdAtoms.Simulation.NoisyTracking.Parameters} {H ρ tol : ℝ} (hH : 0 ≤ H) :
  (∃ k n, PhyslibColdAtoms.Simulation.TrackingBudget.Pass p k H ρ tol n) ↔
    4 * p.uncertainty < ρ ∧ p.uncertainty < tol
```

Hypotheses:

- `hH : 0 ≤ H`
