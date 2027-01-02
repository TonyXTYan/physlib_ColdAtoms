# Vortex winding through a spacetime cell

Module `PhyslibColdAtoms.Simulation.VortexCell`, source [`PhyslibColdAtoms/Simulation/VortexCell.lean`](../../../PhyslibColdAtoms/Simulation/VortexCell.lean).

## Overview

Sample a planar condensate at the four corners of a square at two successive times.
At each of the eight vertices supply a phase in turns (the phase in radians divided by
`2π`). This presupposes nonzero samples. Follow the shortest phase change along each edge,
excluding antipodal endpoints because their two shortest arcs are equally long.

A complete turn around a face counts as a signed crossing in this discrete model.
Orient the six faces outwards. An entrance has winding `-1`, an exit `+1`. A positive
vortex staying inside the square enters through the earlier time and exits through the
later one. A negative vortex reverses those signs.

Each edge is traversed once each way, so the six windings sum to zero.
This identity concerns the samples alone. It cannot distinguish
different ways of joining multiple crossings, recover turns missed between samples, or
establish that a physical vortex was created or destroyed.

## Key results

* `step_lt_iff` : a step is strictly smaller than half a turn in magnitude exactly when
  its endpoints are not antipodal.
* `winding_eq`, `winding_bounds` : the four principal increments give an integer in
  `{-1, 0, 1}` on a face with no antipodal edge.
* `outward_sum` : the six outward windings sum to zero.
* `balance`, `single_crossing` : equally many faces carry each sign. Exactly one entrance
  implies exactly one exit, and conversely.
* `stationary_crossing`, `six_crossings` : a regular cell can have just two or even all six
  of its faces carrying a winding.

### `PhyslibColdAtoms.Simulation.VortexCell.step`

Principal increment from phase `a` to phase `b`, in turns. The tie convention gives
`-1/2` at an antipodal pair, which is excluded in a regular cell.

```lean
def PhyslibColdAtoms.Simulation.VortexCell.step (a b : ℝ) : ℝ
```

Definition:

```lean
noncomputable def step (a b : ℝ) : ℝ := (b - a) - round (b - a)
```

### `PhyslibColdAtoms.Simulation.VortexCell.step_mem`

Wrapping selects a difference in the interval from minus half a turn inclusive
to plus half a turn exclusive.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.step_mem (a b : ℝ) :
  -(1 / 2) ≤ PhyslibColdAtoms.Simulation.VortexCell.step a b ∧
    PhyslibColdAtoms.Simulation.VortexCell.step a b < 1 / 2
```

### `PhyslibColdAtoms.Simulation.VortexCell.step_lt_iff`

A step of magnitude half a turn occurs exactly at antipodal endpoints.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.step_lt_iff (a b : ℝ) :
  |PhyslibColdAtoms.Simulation.VortexCell.step a b| < 1 / 2 ↔ ∀ (n : ℤ), b - a ≠ ↑n + 1 / 2
```

### `PhyslibColdAtoms.Simulation.VortexCell.step_add_int`

Whole turns added to individual samples do not affect an edge.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.step_add_int (a b : ℝ) (j k : ℤ) :
  PhyslibColdAtoms.Simulation.VortexCell.step (a + ↑j) (b + ↑k) =
    PhyslibColdAtoms.Simulation.VortexCell.step a b
```

### `PhyslibColdAtoms.Simulation.VortexCell.reverse_round`

Reversing an edge negates its integer branch correction away from a half-turn tie.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.reverse_round {a b : ℝ}
  (h : |PhyslibColdAtoms.Simulation.VortexCell.step a b| < 1 / 2) : round (a - b) = -round (b - a)
```

Hypotheses:

- `h : |PhyslibColdAtoms.Simulation.VortexCell.step a b| < 1 / 2`

### `PhyslibColdAtoms.Simulation.VortexCell.Regular`

A face is regular when none of its four phase changes is a half turn.

```lean
def PhyslibColdAtoms.Simulation.VortexCell.Regular (p : Fin 4 → ℝ) : Prop
```

Definition:

```lean
def Regular (p : Fin 4 → ℝ) : Prop :=
  |step (p 0) (p 1)| < 1 / 2 ∧ |step (p 1) (p 2)| < 1 / 2 ∧
  |step (p 2) (p 3)| < 1 / 2 ∧ |step (p 3) (p 0)| < 1 / 2
```

### `PhyslibColdAtoms.Simulation.VortexCell.winding`

Signed number of turns round a face, computed from the integer branch corrections.

```lean
def PhyslibColdAtoms.Simulation.VortexCell.winding (p : Fin 4 → ℝ) : ℤ
```

Definition:

```lean
noncomputable def winding (p : Fin 4 → ℝ) : ℤ :=
  -(round (p 1 - p 0) + round (p 2 - p 1) + round (p 3 - p 2) + round (p 0 - p 3))
```

### `PhyslibColdAtoms.Simulation.VortexCell.winding_eq`

The raw differences telescope. Summing the principal increments leaves the winding.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.winding_eq (p : Fin 4 → ℝ) :
  ↑(PhyslibColdAtoms.Simulation.VortexCell.winding p) =
    PhyslibColdAtoms.Simulation.VortexCell.step (p 0) (p 1) +
          PhyslibColdAtoms.Simulation.VortexCell.step (p 1) (p 2) +
        PhyslibColdAtoms.Simulation.VortexCell.step (p 2) (p 3) +
      PhyslibColdAtoms.Simulation.VortexCell.step (p 3) (p 0)
```

### `PhyslibColdAtoms.Simulation.VortexCell.winding_add_int`

Changing each phase by an integer number of turns preserves the winding.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.winding_add_int (p : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
  (PhyslibColdAtoms.Simulation.VortexCell.winding fun i => p i + ↑(k i)) =
    PhyslibColdAtoms.Simulation.VortexCell.winding p
```

### `PhyslibColdAtoms.Simulation.VortexCell.winding_bounds`

Four changes strictly smaller than half a turn give at most one turn in either direction.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.winding_bounds {p : Fin 4 → ℝ}
  (h : PhyslibColdAtoms.Simulation.VortexCell.Regular p) :
  -1 ≤ PhyslibColdAtoms.Simulation.VortexCell.winding p ∧
    PhyslibColdAtoms.Simulation.VortexCell.winding p ≤ 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexCell.Regular p`

### `PhyslibColdAtoms.Simulation.VortexCell.face`

Vertices are numbered `x + 2y + 4t` with coordinates zero or one. Each row walks a
face by the right-hand rule about its outward normal, in order `-x,+x,-y,+y,-t,+t`.

```lean
def PhyslibColdAtoms.Simulation.VortexCell.face : Fin 6 → Fin 4 → Fin 8
```

Definition:

```lean
def face : Fin 6 → Fin 4 → Fin 8 := ![
  ![0, 4, 6, 2], ![1, 3, 7, 5], ![0, 1, 5, 4],
  ![2, 6, 7, 3], ![0, 2, 3, 1], ![4, 5, 7, 6]]
```

### `PhyslibColdAtoms.Simulation.VortexCell.outward`

The six outward windings of the sampled phase.

```lean
def PhyslibColdAtoms.Simulation.VortexCell.outward (θ : Fin 8 → ℝ) (i : Fin 6) : ℤ
```

Definition:

```lean
noncomputable def outward (θ : Fin 8 → ℝ) (i : Fin 6) : ℤ := winding (θ ∘ face i)
```

### `PhyslibColdAtoms.Simulation.VortexCell.outward_sum`

The signed sum through a closed spacetime cell vanishes. Each branch correction
appears twice with opposite signs because the faces share their edges.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.outward_sum {θ : Fin 8 → ℝ}
  (h :
    ∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)) :
  ∑ i, PhyslibColdAtoms.Simulation.VortexCell.outward θ i = 0
```

Hypotheses:

- `h : ∀ (i : Fin 6), PhyslibColdAtoms.Simulation.VortexCell.Regular (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)`

### `PhyslibColdAtoms.Simulation.VortexCell.balance`

Every incoming crossing has a balancing outgoing crossing in the count.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.balance {θ : Fin 8 → ℝ}
  (h :
    ∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)) :
  {i | PhyslibColdAtoms.Simulation.VortexCell.outward θ i = -1}.card =
    {i | PhyslibColdAtoms.Simulation.VortexCell.outward θ i = 1}.card
```

Hypotheses:

- `h : ∀ (i : Fin 6), PhyslibColdAtoms.Simulation.VortexCell.Regular (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)`

### `PhyslibColdAtoms.Simulation.VortexCell.single_crossing`

A unique incoming crossing forces a unique outgoing crossing, and conversely.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.single_crossing {θ : Fin 8 → ℝ}
  (h :
    ∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)) :
  (∃! i, PhyslibColdAtoms.Simulation.VortexCell.outward θ i = -1) ↔
    ∃! i, PhyslibColdAtoms.Simulation.VortexCell.outward θ i = 1
```

Hypotheses:

- `h : ∀ (i : Fin 6), PhyslibColdAtoms.Simulation.VortexCell.Regular (θ ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)`

### `PhyslibColdAtoms.Simulation.VortexCell.stationary_crossing`

A stationary unit crossing. The phases make a quarter turn along each edge of the
spatial square and stay fixed in time. This regular cell has one entrance and one exit.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.stationary_crossing :
  have p := ![0, 1 / 4, -1 / 4, 1 / 2, 0, 1 / 4, -1 / 4, 1 / 2];
  (∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (p ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)) ∧
    PhyslibColdAtoms.Simulation.VortexCell.outward p = ![0, 0, 0, 0, -1, 1]
```

### `PhyslibColdAtoms.Simulation.VortexCell.six_crossings`

A regular cell with all six faces crossed. The three entrances and three exits
are balanced, but the signs do not specify which entrance goes with which exit.

```lean
theorem PhyslibColdAtoms.Simulation.VortexCell.six_crossings :
  have p := ![0, 0, 1 / 5, 3 / 5, 3 / 5, 2 / 5, 1 / 5, 4 / 5];
  (∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (p ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)) ∧
    PhyslibColdAtoms.Simulation.VortexCell.outward p = ![-1, -1, 1, -1, 1, 1]
```
