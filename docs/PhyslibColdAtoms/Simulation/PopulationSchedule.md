# When does adding observations preserve a track?

Module `PhyslibColdAtoms.Simulation.PopulationSchedule`, source [`PhyslibColdAtoms/Simulation/PopulationSchedule.lean`](../../../PhyslibColdAtoms/Simulation/PopulationSchedule.lean).

## Overview

A detector sees each particle once per picture but can list them in any
order. Suppose the particles keep their labels, move by at most the speed
bound `v` times the elapsed time, and are localised to within `ε`.
A sampling interval of length `d` then needs a search radius
`r = v * d + 2 * ε`. At each observation we may choose the next interval
using the measured distances to other particles of the same label.
Distances greater than `2 * r` suffice to recover that step.

An extra observation can spoil a match. To protect **every** subdivision
of the interval, it suffices that the observed distances at the start
exceed `2 * (v * d + 3 * ε)`. The extra `2 * ε` in the required distance
allows for the two errors in that initial distance. The true separation
can then decrease at twice the speed bound and still protect every step.
Only the particle being followed needs this separation from its rivals.

## Key results

* `track_iff` identifies the endpoint on a schedule with a spacing check
  at the start of each gap.
* `subdivision_iff` uses one stronger check for the entire interval.
* `same_endpoint` compares schedules with different intermediate times
  and different matching rules.
* `tie_after_insertion` shows what can go wrong at equality.

### `PhyslibColdAtoms.Simulation.PopulationSchedule.Series`

Pictures indexed by `T`. The unknown permutation `slot t` takes the
persistent identity to its entry in picture `t`. The true positions use
the same local indices as the measured frame.

```lean
structure PhyslibColdAtoms.Simulation.PopulationSchedule.Series.{u_1, u_2, u_3, u_4} (T : Type u_1)
  (ι : Type u_2) (X : Type u_3) (S : Type u_4) [PseudoMetricSpace X] (v ε : ℝ) :
  Type (max (max (max u_1 u_2) u_3) u_4)
```

Definition:

```lean
structure Series (T ι X S : Type*) [PseudoMetricSpace X] (v ε : ℝ) where
  time : T → ℝ
  frame : T → Frame ι X S
  truth : T → ι → X
  slot : T → Equiv.Perm ι
  speed : 0 ≤ v
  label : ∀ s t p, (frame s).label (slot s p) = (frame t).label (slot t p)
  error : ∀ s i, dist (truth s i) ((frame s).pos i) ≤ ε
  motion : ∀ s t, time s ≤ time t → ∀ p,
    dist (truth s (slot s p)) (truth t (slot t p)) ≤ v * (time t - time s)
```

### `PhyslibColdAtoms.Simulation.PopulationSchedule.reach`

Each gap has its own search radius.

```lean
def PhyslibColdAtoms.Simulation.PopulationSchedule.reach.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  (a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε) (s t : T) : ℝ
```

Definition:

```lean
def reach (s t : T) : ℝ := v * (a.time t - a.time s) + 2 * ε
```

### `PhyslibColdAtoms.Simulation.PopulationSchedule.Safe`

A step can use either the measured or the true initial spacing.

```lean
def PhyslibColdAtoms.Simulation.PopulationSchedule.Safe.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  (a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε) (p : ι) (s t : T) : Prop
```

Definition:

```lean
def Safe (s t : T) : Prop :=
  a.time s ≤ a.time t ∧
  (SeparatedAt (a.frame s).pos (a.frame s).label (reach a s t) (a.slot s p) ∨
   SeparatedAt (a.truth s) (a.frame s).label (reach a s t) (a.slot s p))
```

### `PhyslibColdAtoms.Simulation.PopulationSchedule.Track`

Follow the sole candidate in both directions if `sole` is true and
the reciprocal nearest neighbour otherwise. A missing step breaks the track.
Only the measured frames, search radii and local indices enter the rule.

```lean
def PhyslibColdAtoms.Simulation.PopulationSchedule.Track.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  (a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε) (sole : Bool) (s : T)
  (i : ι) : List T → ι → Prop
```

Definition:

```lean
def Track (sole : Bool) (s : T) (i : ι) : List T → ι → Prop
  | [], j => j = i
  | t :: ts, j => ∃ k,
    (if sole then Isolated else Mutual) (a.frame s) (a.frame t) (reach a s t) i k ∧
      Track sole t k ts j
```

### `PhyslibColdAtoms.Simulation.PopulationSchedule.step`

The two spacing tests imply recovery in the actual frame indices.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.step.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s t : T}
  (h : PhyslibColdAtoms.Simulation.PopulationSchedule.Safe a p s t) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt (a.frame s) (a.frame t)
    (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t) ((a.slot s) p) ((a.slot t) p)
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationSchedule.Safe a p s t`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.track_iff`

Each gap can be chosen separately. When the start of every step passes
its own spacing check, precisely one endpoint can be reached by either rule.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.track_iff.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s : T}
  {ts : List T}
  (safe : List.IsChain (PhyslibColdAtoms.Simulation.PopulationSchedule.Safe a p) (s :: ts))
  (sole : Bool) (j : ι) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Track a sole s ((a.slot s) p) ts j ↔
    j = (a.slot (ts.getLastD s)) p
```

Hypotheses:

- `safe : List.IsChain (PhyslibColdAtoms.Simulation.PopulationSchedule.Safe a p) (s :: ts)`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.initial_spacing`

Removing the two localisation errors in the first picture leaves
enough true separation for the whole interval.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.initial_spacing.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s t : T}
  (h :
    PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label
      (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t + ε) ((a.slot s) p)) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.truth s) (a.frame s).label
    (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t) ((a.slot s) p)
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t + ε) ((a.slot s) p)`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.advance`

Two particles can close the distance by at most twice the speed bound
times the elapsed time. Their margin thus covers the remaining interval.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.advance.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s t u : T}
  (hsu : a.time s ≤ a.time u)
  (h :
    PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.truth s) (a.frame s).label
      (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t) ((a.slot s) p)) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.truth u) (a.frame u).label
    (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a u t) ((a.slot u) p)
```

Hypotheses:

- `hsu : a.time s ≤ a.time u`
- `h : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.truth s) (a.frame s).label (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s t) ((a.slot s) p)`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.subdivision_iff`

Check just the measured spacing at the start, with an extra `2 * ε`
in the spacing margin. Any ordered subdivision recovers the same identity.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.subdivision_iff.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s : T}
  {ts : List T} (ordered : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: ts))
  (h :
    PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label
      (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s (ts.getLastD s) + ε) ((a.slot s) p))
  (sole : Bool) (j : ι) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Track a sole s ((a.slot s) p) ts j ↔
    j = (a.slot (ts.getLastD s)) p
```

Hypotheses:

- `ordered : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: ts)`
- `h : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s (ts.getLastD s) + ε) ((a.slot s) p)`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.same_endpoint`

With a common last picture, intermediate times and matching rules
can both differ. Neither schedule needs to be a sublist of the other.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.same_endpoint.{u_1, u_2, u_3, u_4} {T : Type u_1}
  {ι : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] {v ε : ℝ}
  {a : PhyslibColdAtoms.Simulation.PopulationSchedule.Series T ι X S v ε} {p : ι} {s : T}
  {ts us : List T} (first : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: ts))
  (second : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: us))
  (last : ts.getLastD s = us.getLastD s)
  (h :
    PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label
      (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s (ts.getLastD s) + ε) ((a.slot s) p))
  (r₁ r₂ : Bool) (j : ι) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Track a r₁ s ((a.slot s) p) ts j ↔
    PhyslibColdAtoms.Simulation.PopulationSchedule.Track a r₂ s ((a.slot s) p) us j
```

Hypotheses:

- `first : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: ts)`
- `second : List.IsChain (fun x y => a.time x ≤ a.time y) (s :: us)`
- `last : ts.getLastD s = us.getLastD s`
- `h : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt (a.frame s).pos (a.frame s).label (PhyslibColdAtoms.Simulation.PopulationSchedule.reach a s (ts.getLastD s) + ε) ((a.slot s) p)`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.stationary`

Two stationary particles at `1` and `d - 1`. At the first observation
the errors move them apart, then towards one another. At the last observation
both are measured one unit to the left.

```lean
def PhyslibColdAtoms.Simulation.PopulationSchedule.stationary (d : ℝ) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Series (Fin 3) Bool ℝ Unit 0 1
```

Definition:

```lean
def stationary (d : ℝ) : Series (Fin 3) Bool ℝ Unit 0 1 where
  time t := t.val
  frame t := ⟨fun i =>
    if i then (if t = 0 then d else d - 2) else (if t = 1 then 2 else 0), fun _ => ()⟩
  truth _ i := if i then d - 1 else 1
  slot _ := Equiv.refl _
  speed := le_rfl
  label _ _ _ := rfl
  error := by
    intro t i
    cases i <;> simp only [Real.dist_eq, Bool.false_eq_true, ite_false, ite_true] <;>
      split <;> norm_num [abs_le]
  motion := by
    intro s t h p
    simp
```

### `PhyslibColdAtoms.Simulation.PopulationSchedule.stationary_track`

Both rules recover the first particle with or without the middle
picture when the initial measured spacing is greater than six.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.stationary_track {d : ℝ} (hd : 6 < d) (sole : Bool) :
  PhyslibColdAtoms.Simulation.PopulationSchedule.Track
      (PhyslibColdAtoms.Simulation.PopulationSchedule.stationary d) sole 0 false [1, 2] false ∧
    PhyslibColdAtoms.Simulation.PopulationSchedule.Track
      (PhyslibColdAtoms.Simulation.PopulationSchedule.stationary d) sole 0 false [2] false
```

Hypotheses:

- `hd : 6 < d`

### `PhyslibColdAtoms.Simulation.PopulationSchedule.tie_after_insertion`

At exactly six times the error, a direct match succeeds. Adding the
middle picture places the first detection at `2`, equidistant from both
final detections at `0` and `4`. Neither rule reaches any endpoint.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationSchedule.tie_after_insertion (sole : Bool) :
  have b := PhyslibColdAtoms.Simulation.PopulationSchedule.stationary 6;
  dist ((b.frame 0).pos false) ((b.frame 0).pos true) =
      2 * (PhyslibColdAtoms.Simulation.PopulationSchedule.reach b 0 2 + 1) ∧
    PhyslibColdAtoms.Simulation.PopulationSchedule.Track b sole 0 false [2] false ∧
      ∀ (j : Bool), ¬PhyslibColdAtoms.Simulation.PopulationSchedule.Track b sole 0 false [1, 2] j
```
